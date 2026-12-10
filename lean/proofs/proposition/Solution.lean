import Target

private noncomputable def edgeSum (l : List ℝ) : ℝ :=
  (List.zipWith max l l.tail).sum

private theorem edgeSum_cons (a b : ℝ) (r : List ℝ) :
    edgeSum (a :: b :: r) = max a b + edgeSum (b :: r) := by
  simp [edgeSum]

private theorem merge_zero (a b : ℝ) (r : List ℝ) :
    swapMerge (a :: b :: r) 0 = max a b :: r := by
  simp [swapMerge]

private theorem merge_succ (a : ℝ) (l : List ℝ) (i : ℕ) :
    swapMerge (a :: l) (i + 1) = a :: swapMerge l i := by
  simp [swapMerge, List.take_succ_cons, List.drop_succ_cons]

private theorem merge_len (l : List ℝ) (i : ℕ) (hi : i + 1 < l.length) :
    (swapMerge l i).length = l.length - 1 := by
  simp [swapMerge, Nat.min_eq_left (show i ≤ l.length by omega)]
  omega

private theorem merge_max (l : List ℝ) (i : ℕ) (hi : i + 1 < l.length) :
    (swapMerge l i).foldr max 0 = l.foldr max 0 := by
  induction i generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp_all [merge_zero, max_assoc]
  | succ i ih =>
    rcases l with _ | ⟨a, l⟩
    · simp at hi
    · rw [merge_succ, List.foldr_cons, ih l (by simpa using hi), List.foldr_cons]

private theorem merge_nonneg {l : List ℝ} {i : ℕ} (hi : i + 1 < l.length)
    (hl : ∀ x ∈ l, 0 ≤ x) : ∀ x ∈ swapMerge l i, 0 ≤ x := by
  intro x hx
  simp only [swapMerge, List.mem_append, List.mem_singleton] at hx
  rcases hx with (hx | rfl) | hx
  · exact hl _ (List.mem_of_mem_take hx)
  · have hi' : i < l.length := by omega
    exact le_trans (hl _ (by
      simpa only [List.getD_eq_getElem l (0 : ℝ) hi'] using (List.getElem_mem hi'))) (le_max_left _ _)
  · exact hl _ (List.mem_of_mem_drop hx)

private theorem abs_add_twice_max (a b : ℝ) : |a - b| + a + b = 2 * max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem merge_diffs (l : List ℝ) (i : ℕ) (hi : i + 1 < l.length) :
    swapCost l i + (edgeSum (swapMerge l i) - edgeSum l) -
      ((swapMerge l i).sum - l.sum) = swapSlack l i := by
  induction i generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp at hi
    · simp at hi
    · cases r with
      | nil =>
        simpa [swapMerge, swapCost, swapSlack, edgeSum] using
          (show |a - b| + (0 - (max a b + 0)) -
              ((max a b + 0) - (a + (b + 0))) = 0 by
            linarith [abs_add_twice_max a b])
      | cons c r =>
        rw [merge_zero, edgeSum_cons, edgeSum_cons, edgeSum_cons]
        simp [swapSlack, swapCost]
        linarith [abs_add_twice_max a b]
  | succ i ih =>
    rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp at hi
    · simp at hi
    · have ht : i + 1 < (b :: r).length := by simpa using hi
      have hrec := ih (b :: r) ht
      rw [merge_succ]
      cases i with
      | zero =>
        rcases r with _ | ⟨c, s⟩
        · simp at ht
        · rw [merge_zero] at hrec ⊢
          rw [edgeSum_cons, edgeSum_cons]
          simp [swapSlack, swapCost] at hrec ⊢
          linarith
      | succ i =>
        rw [merge_succ] at hrec ⊢
        rw [edgeSum_cons, edgeSum_cons]
        have hright : i + 1 + 1 + 2 < (a :: b :: r).length ↔ i + 1 + 2 < (b :: r).length := by
          simp only [List.length_cons]
          omega
        simp only [swapSlack, swapCost, List.getD_cons_succ, List.sum_cons] at hrec ⊢
        simp only [hright, Nat.succ_sub_one, show 0 < i + 1 by omega,
          show 0 < i + 1 + 1 by omega, ite_true] at hrec ⊢
        simp only [List.getD_cons_succ] at hrec ⊢
        linarith

private theorem one_step (l : List ℝ) (i : ℕ) (hi : i + 1 < l.length) :
    swapCost l i + swapPotential (swapMerge l i) - swapPotential l = swapSlack l i := by
  unfold swapPotential
  rw [merge_max l i hi]
  have h := merge_diffs l i hi
  unfold edgeSum at h
  linarith

private theorem slack_nonneg (l : List ℝ) (i : ℕ) : 0 ≤ swapSlack l i := by
  unfold swapSlack
  apply add_nonneg
  · split
    · exact sub_nonneg.mpr (max_le_max le_rfl (le_max_left _ _))
    · rfl
  · split
    · exact sub_nonneg.mpr (max_le_max (le_max_right _ _) le_rfl)
    · rfl

private theorem greedy_slack (l : List ℝ) (i : ℕ) (hi : i + 1 < l.length)
    (hmin : ∀ j, j + 1 < l.length →
      max (l.getD i 0) (l.getD (i + 1) 0) ≤ max (l.getD j 0) (l.getD (j + 1) 0)) :
    swapSlack l i = 0 := by
  unfold swapSlack
  have hl (hip : 0 < i) :
      max (l.getD (i - 1) 0) (max (l.getD i 0) (l.getD (i + 1) 0)) =
        max (l.getD (i - 1) 0) (l.getD i 0) := by
    have h := hmin (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at h
    exact le_antisymm (max_le (le_max_left _ _) h) (max_le_max le_rfl (le_max_left _ _))
  have hr (hip : i + 2 < l.length) :
      max (max (l.getD i 0) (l.getD (i + 1) 0)) (l.getD (i + 2) 0) =
        max (l.getD (i + 1) 0) (l.getD (i + 2) 0) := by
    have h := hmin (i + 1) hip
    exact le_antisymm (max_le h (le_max_right _ _)) (max_le_max (le_max_right _ _) le_rfl)
  have hleft :
      (if 0 < i then max (l.getD (i - 1) 0) (max (l.getD i 0) (l.getD (i + 1) 0)) -
        max (l.getD (i - 1) 0) (l.getD i 0) else 0) = 0 := by
    split
    · rename_i h
      rw [hl h, sub_self]
    · rfl
  have hright :
      (if i + 2 < l.length then max (max (l.getD i 0) (l.getD (i + 1) 0))
        (l.getD (i + 2) 0) - max (l.getD (i + 1) 0) (l.getD (i + 2) 0) else 0) = 0 := by
    split
    · rename_i h
      rw [hr h, sub_self]
    · rfl
  dsimp only
  rw [hleft, hright, add_zero]

private theorem potential_single (a : ℝ) (ha : 0 ≤ a) :
    swapPotential [a] = 0 := by
  simp [swapPotential, max_eq_left ha]

private theorem history_slack (l : List ℝ) (H : List ℕ) (hh : IsSwapHistory l H)
    (hl : ∀ x ∈ l, 0 ≤ x) :
    swapHistCost l H - swapPotential l = (swapSlacks l H).sum ∧
      ∀ d ∈ swapSlacks l H, 0 ≤ d := by
  induction H generalizing l with
  | nil =>
    have hh' : l.length = 1 := hh
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hh'
    simp [swapHistCost, swapSlacks, potential_single a (hl a (by simp))]
  | cons i H ih =>
    obtain ⟨hi, hH⟩ := hh
    have ht := ih (swapMerge l i) hH (merge_nonneg hi hl)
    constructor
    · simp only [swapHistCost, swapSlacks, List.sum_cons]
      linarith [one_step l i hi, ht.1]
    · intro d hd
      simp only [swapSlacks, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact slack_nonneg _ _
      · exact ht.2 _ hd

private theorem greedy_history_exists (l : List ℝ) (hne : l ≠ []) :
    ∃ H, IsGreedySwapHistory l H := by
  generalize hh : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases hn : n = 1
    · exact ⟨[], by simp [IsGreedySwapHistory, hh, hn]⟩
    · have hp : 0 < n := by simpa [← hh] using List.length_pos_of_ne_nil hne
      let inds := Finset.range (n - 1)
      have hi : inds.Nonempty := ⟨0, by simp [inds]; omega⟩
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image inds
        (fun j => max (l.getD j 0) (l.getD (j + 1) 0)) hi
      have hvalid : i + 1 < l.length := by
        have := Finset.mem_range.mp hi
        omega
      have hlen := merge_len l i hvalid
      have hnlt : (swapMerge l i).length < n := by omega
      have hne' : swapMerge l i ≠ [] := by
        intro hnil
        simp [hnil] at hlen
        omega
      obtain ⟨H, hH⟩ := ih _ hnlt _ hne' rfl
      refine ⟨i :: H, hvalid, ?_, hH⟩
      intro j hj
      exact hmin j (Finset.mem_range.mpr (by omega))

private theorem greedy_history_cost (l : List ℝ) (H : List ℕ) (hh : IsGreedySwapHistory l H)
    (hl : ∀ x ∈ l, 0 ≤ x) :
    IsSwapHistory l H ∧ swapHistCost l H = swapPotential l := by
  induction H generalizing l with
  | nil =>
    have hh' : l.length = 1 := hh
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hh'
    simp [IsSwapHistory, swapHistCost, potential_single a (hl a (by simp))]
  | cons i H ih =>
    obtain ⟨hi, hmin, hH⟩ := hh
    have ht := ih (swapMerge l i) hH (merge_nonneg hi hl)
    refine ⟨⟨hi, ht.1⟩, ?_⟩
    simp only [swapHistCost, ht.2]
    linarith [one_step l i hi, greedy_slack l i hi hmin]

private theorem nonneg_sum_zero_iff (l : List ℝ) (hl : ∀ d ∈ l, 0 ≤ d) :
    l.sum = 0 ↔ ∀ d ∈ l, d = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht (b) (hb : b ∈ l) : 0 ≤ b := hl b (by simp [hb])
    have hs := List.sum_nonneg ht
    rw [List.sum_cons, List.forall_mem_cons, ← ih ht]
    constructor
    · intro h
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ha', hl'⟩
      simp [ha', hl']

theorem wishpool_solution : wishpool_target_prop := by
  intro l hne hl
  obtain ⟨H, hH⟩ := greedy_history_exists l hne
  have hgreedy := greedy_history_cost l H hH hl
  refine ⟨⟨⟨H, hgreedy.1, hgreedy.2⟩, ?_⟩, ⟨H, hH⟩,
    fun G hG => (greedy_history_cost l G hG hl).2, ?_⟩
  · rintro cost ⟨G, hG, rfl⟩
    have hs := history_slack l G hG hl
    have hn := List.sum_nonneg hs.2
    linarith
  · intro G hG
    have hs := history_slack l G hG hl
    refine ⟨hs.1, hs.2, ?_⟩
    constructor
    · intro hc d hd
      have hsum : (swapSlacks l G).sum = 0 := by linarith [hs.1]
      exact (nonneg_sum_zero_iff _ hs.2).mp hsum d hd
    · intro hz
      have hsum := (nonneg_sum_zero_iff _ hs.2).mpr hz
      linarith [hs.1]
