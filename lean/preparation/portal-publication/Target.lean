import Mathlib

/-! Kamin et al. (2023) Eq. (41): earliest swapping minimizes dephasing.
Ready times are a list `x = [x_1, ..., x_n]` of reals; indices are 0-based
here, so the source merge at `i ∈ {1,...,n-1}` is our merge at `i-1`. -/

/-- Source: `T_i x = (x_1,…,x_{i-1}, max(x_i,x_{i+1}), x_{i+2},…,x_n)` (0-based `i`). -/
noncomputable def swapMerge (l : List ℝ) (i : ℕ) : List ℝ :=
  l.take i ++ [max (l.getD i 0) (l.getD (i + 1) 0)] ++ l.drop (i + 2)

/-- Source: merge cost `c_i(x) = |x_i - x_{i+1}|` (0-based `i`). -/
noncomputable def swapCost (l : List ℝ) (i : ℕ) : ℝ :=
  |l.getD i 0 - l.getD (i + 1) 0|

/-- A complete history: a list of valid merges (each `i + 1 < length`) after
which a singleton remains (so `n - 1` merges). -/
def IsSwapHistory : List ℝ → List ℕ → Prop
  | l, [] => l.length = 1
  | l, i :: is => i + 1 < l.length ∧ IsSwapHistory (swapMerge l i) is

/-- Source: `C_H(x)`, the sum of the merge costs along the history. -/
noncomputable def swapHistCost : List ℝ → List ℕ → ℝ
  | _, [] => 0
  | l, i :: is => swapCost l i + swapHistCost (swapMerge l i) is

/-- Source: a greedy history chooses, at each stage, a valid pair minimizing
`max(x_i, x_{i+1})`, ties arbitrary. -/
def IsGreedySwapHistory : List ℝ → List ℕ → Prop
  | l, [] => l.length = 1
  | l, i :: is =>
      i + 1 < l.length ∧
      (∀ j, j + 1 < l.length →
        max (l.getD i 0) (l.getD (i + 1) 0) ≤ max (l.getD j 0) (l.getD (j + 1) 0)) ∧
      IsGreedySwapHistory (swapMerge l i) is

/-- Source Eq. (potential): `P(x) = M(x) + ∑_{j=1}^{n-1} max(x_j,x_{j+1}) - ∑_j x_j`,
with `M(x) = max_j x_j` (for nonempty nonnegative lists, `foldr max 0` is the maximum). -/
noncomputable def swapPotential (l : List ℝ) : ℝ :=
  l.foldr max 0 + (List.zipWith max l l.tail).sum - l.sum

/-- Source Eq. (slack) `δ_i(x)`, with `a = x_i`, `b = x_{i+1}`, `m = max(a,b)`;
left term present iff a left neighbour exists, right term iff a right neighbour exists. -/
noncomputable def swapSlack (l : List ℝ) (i : ℕ) : ℝ :=
  let a := l.getD i 0
  let b := l.getD (i + 1) 0
  let m := max a b
  (if 0 < i then max (l.getD (i - 1) 0) m - max (l.getD (i - 1) 0) a else 0) +
  (if i + 2 < l.length then max m (l.getD (i + 2) 0) - max b (l.getD (i + 2) 0) else 0)

/-- The list of merge slacks `δ_{i_s}(x^{(s)})`, `s = 0, …, n-2`, along a history. -/
noncomputable def swapSlacks : List ℝ → List ℕ → List ℝ
  | _, [] => []
  | l, i :: is => swapSlack l i :: swapSlacks (swapMerge l i) is

def wishpool_target_prop : Prop :=
  ∀ x : List ℝ, x ≠ [] → (∀ t ∈ x, 0 ≤ t) →
    -- D*(x) = min_H C_H(x) equals P(x)
    IsLeast {c : ℝ | ∃ H, IsSwapHistory x H ∧ swapHistCost x H = c} (swapPotential x) ∧
    -- complete greedy histories exist and every one attains P(x), whatever the ties
    (∃ H, IsGreedySwapHistory x H) ∧
    (∀ H, IsGreedySwapHistory x H → swapHistCost x H = swapPotential x) ∧
    -- exact slack identity, nonnegativity, and characterization of optimal histories
    (∀ H, IsSwapHistory x H →
      swapHistCost x H - swapPotential x = (swapSlacks x H).sum ∧
      (∀ d ∈ swapSlacks x H, 0 ≤ d) ∧
      (swapHistCost x H = swapPotential x ↔ ∀ d ∈ swapSlacks x H, d = 0))
