# Earliest swapping minimizes total dephasing, with an exact slack identity

## Original statement

Let $x=(x_1,\dots,x_n)$, $n\ge1$, be nonnegative real ready times. A merge at $i\in\{1,\dots,n-1\}$ costs $c_i(x)=|x_i-x_{i+1}|$ and replaces $x_i,x_{i+1}$ by $\max(x_i,x_{i+1})$, giving $T_ix$. A complete history $H$ is a sequence of $n-1$ merges $i_0,\dots,i_{n-2}$ with $x^{(0)}=x$, $x^{(s+1)}=T_{i_s}x^{(s)}$, and cost $C_H(x)=\sum_s c_{i_s}(x^{(s)})$; $D^\star(x)=\min_H C_H(x)$ (zero for $n=1$). A greedy history merges at each stage an adjacent pair minimizing $\max(x_i,x_{i+1})$, with ties broken arbitrarily. Put $M(x)=\max_j x_j$ and $P(x)=M(x)+\sum_{j=1}^{n-1}\max(x_j,x_{j+1})-\sum_{j=1}^n x_j$. The merge slack is $\delta_i(x)=[\max(x_{i-1},m)-\max(x_{i-1},x_i)]+[\max(m,x_{i+2})-\max(x_{i+1},x_{i+2})]$ with $m=\max(x_i,x_{i+1})$, where the first bracket is omitted if $i=1$ and the second if $i+1=n$. Claim: for every $n\ge1$ and $x\in\mathbb R_{\ge0}^n$, (i) $D^\star(x)=P(x)$, i.e. the minimum exists and equals $P(x)$; (ii) complete greedy histories exist and each has $C_H(x)=P(x)$, whatever the tie choices; (iii) for every complete history $H$, $C_H(x)-P(x)=\sum_{s=0}^{n-2}\delta_{i_s}(x^{(s)})$ with every term $\ge0$, so $H$ is optimal iff all its merge slacks vanish.

## Source or original work

Mathesis: kamin-shchukin-schmidt-van-loock-2023-swap-earliest-dephasing, version 1.
Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23904475-earliest-swapping-for-every-chain-length-kamin-et-al-2023-section-iv-d-1-eq/blob/c20f50414e4edab26b0338636f09c3bc2e0a2a18/versions/v1/manuscript/earliest-swapping-note-2026-11-02/note.tex
Statement location: quote_1: bytes 3372..3521 sha256 1d30504d322dd099d34c07dbe439353e4c208339e5d16cb93cead2b9c6376831; quote_2: bytes 4026..4115 sha256 46abe1bba55ceeb94272f78b25cb0d926f1a0ba87d9857dc98dd3ab0f89de458; quote_3: bytes 2201..2315 sha256 09340198a1d3f30d84afde76c504ac32f1a2a78b45ab0e03f1fa6b5b1eed3ef9; quote_4: bytes 3037..3099 sha256 cb87467ac4f09f382e8d4e11b31b272695ebfde12c62a5523400ae09d2d96b0c
Mathesis target: mathesis-papers/10.5281-zenodo.23904475-earliest-swapping-for-every-chain-length-kamin-et-al-2023-section-iv-d-1-eq/direct-b45253ab8a00075e8a80d8f5
Source SHA-256: 1a9f44df0f8aba778d00943cb88ca150104354bd302b5fc306e72e772a950c79
Target SHA-256: 03092dc6dd58ffa5ada6427597f9f6491c58b8b7d6f6e2702538463fe5fe857b
Public package SHA-256: 373d3121e1352aa177ee9212e7719ec366ec576b43ceb416f96c4dc4823bad86

## Definitions and assumptions

definitions: Ready times $x=(x_1,\dots,x_n)$, $n\ge1$, nonnegative reals. A merge at $i\in\{1,\dots,n-1\}$ costs $c_i(x)=|x_i-x_{i+1}|$ and produces $T_ix=(x_1,\dots,x_{i-1},\max(x_i,x_{i+1}),x_{i+2},\dots,x_n)$. A complete history $H$ is a sequence of $n-1$ valid merges $i_0,\dots,i_{n-2}$ with $x^{(0)}=x$, $x^{(s+1)}=T_{i_s}x^{(s)}$; $C_H(x)=\sum_s c_{i_s}(x^{(s)})$. $D^\star(x)=\min_H C_H(x)$ (zero on a singleton). A greedy history chooses at each stage a pair minimizing $\max(x_i,x_{i+1})$, ties arbitrary. $M(x)=\max_jx_j$, $P(x)=M(x)+\sum_{j=1}^{n-1}\max(x_j,x_{j+1})-\sum_jx_j$. Merge slack $\delta_i(x)$ with $a=x_i,b=x_{i+1},m=\max(a,b)$: $[\max(x_{i-1},m)-\max(x_{i-1},a)]$ if $i>1$ (else 0) plus $[\max(m,x_{i+2})-\max(b,x_{i+2})]$ if $i+1<n$ (else 0).

domains: $n\in\mathbb N$, $n\ge1$; $x\in\mathbb R_{\ge0}^n$; histories are finite sequences of merge indices.

quantifiers: For every $n\ge1$ and every $x\in\mathbb R_{\ge0}^n$: (i) $D^\star(x)=P(x)$; (ii) every complete greedy history $H$ has $C_H(x)=P(x)$; (iii) for every complete history $H$, $C_H(x)-P(x)=\sum_s\delta_{i_s}(x^{(s)})$ with each $\delta\ge0$, and $H$ is optimal iff all its slacks vanish.

assumptions: $n\ge1$ and all ready times nonnegative reals. Nothing else.

boundaries: $n=1$: the only history is empty, cost $0=P(x)$, no slacks. Merges at the ends ($i=1$ or $i=n-1$) drop the missing-neighbour term of $\delta$. Ties in the greedy choice are allowed (weak inequalities). Zero ready times are allowed.

nonvacuity: Any nonempty nonnegative vector works, e.g. the source example $x=(1,2,4,3)$ where $P(x)=4$ and the non-greedy history merging the last pair first also costs 4, illustrating that greediness is sufficient but not necessary.

prerequisites: Only the one-step identity $c_i(x)+P(T_ix)-P(x)=\delta_i(x)$, the observation that greedy steps have zero slack, and telescoping; $2\max(u,v)=u+v+|u-v|$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

# Lean4Human Proof Workspace

**English** · [简体中文](#简体中文)

Use this template to host one mathematical proposition `P`. The target registry starts empty. A maintainer registers the source, its exact location and the Lean statement. Contributors can then submit a proof of either `P` or `¬ P`. To see which versions of the Books template and the Mathesis layer are installed, run `./tbook template status` from the repository root.

Browse the Lean4Human problem catalog. [English catalog](https://lean4human.org/en/problems) · [简体中文题库](https://lean4human.org/zh/problems)

## Set up a workspace

The template already contains the proof workflows and pinned Lean environment. If you used **Use this template** to create a repository, bind the empty registry and both tool configuration files to its repository name before registering a target. Then check the installed layout from the repository root. [Instance setup](PROJECT.md#merge-rules-for-proof-prs) · [How to register a proposition](lean/PROPOSITION.md)

```sh
bash docs/layer-mathesis/mathesis check --layout-only
```

The layout check reads `lean/targets.json`. With an empty registry, it reports `workspace-installed` and `research_ready: false`. Proof submissions open once the maintainer registers the target and marks it ready. The proposition is undecided while there is no verified solution, including after a failed build. A verified proof of the proposition gives `proved`. A verified proof of its negation gives `disproved`.

A proof can opt into the official trureturing library. The proof workflow resolves the version requested in the solution. [Choose an upstream version](lean/PROOF_SUBMISSION.md#use-a-theorem-from-trureturing)

## Try the examples

- Copy the Mathesis LaTeX manuscript to your writing directory and supply your authors, statement and references. [Sample manuscript](docs/layer-mathesis/manuscript/note.tex)
- With Lean installed, run `lake exe cache get && lake build Solution` inside `lean/demo/` to compile a proof of the binomial square identity for all integers. The demo is a standalone practice exercise. [Demo statement](lean/demo/Target.lean) · [Worked proof](lean/demo/Solution.lean)

## Submit a proof

1. Find the ready target ID and source location in `lean/targets.json`. Read the exact proposition in `lean/targets/<id>/Target.lean`.
2. To prepare a local editor workspace, run `bash docs/layer-mathesis/mathesis harness paper-prepare . <id>` from the repository root, using the registered ID.
3. Import `Target` in `lean/proofs/<id>/Solution.lean`. To prove the proposition, declare `wishpool_solution : wishpool_target_prop`. To disprove it, declare `wishpool_disproof : ¬ wishpool_target_prop`. If you have a counterexample, use it to derive the negation in Lean. Place any helper modules under `lean/proofs/<id>/Modules/`.
4. Enable Actions in your fork and push the branch containing your solution and helpers. In your fork’s Actions tab, open the **Paper target contribution** run for the commit you pushed and check the **Fork proof precheck** job. Once it passes for your latest commit, open a pull request against `main`. If you opened one early, close it and open a new PR from the same branch. You can also reopen the original PR to keep its discussion. Read **Mathesis paper proof** on the current PR commit. Open the linked run to see the original proof receipt. In a Lean4Human topic, the portal records whether Lean verified the proposition or its negation.

For a worked submission and the repository's branch and PR conventions, see the [proof submission guide](lean/PROOF_SUBMISSION.md) and [contributing guide](PROJECT.md#contributing). Contributors confirm CC BY 4.0 for original proof contributions in the PR body. [Content contribution terms](PROJECT.md#content-contribution-terms)

In a Lean4Human topic repository, the first verified proof or disproof merged into protected `main` settles the proposition. Lean4Human permanently records the author's GitHub identity in its ledger using the account's immutable numeric ID, and the author becomes the topic maintainer. After that merge, only the first author or users with write, maintain, or admin access to the topic repository may submit CI-verified updates. Lean4Human automatically closes PRs targeting `main` from other authors. [Attribution and merge rules](https://github.com/the-omega-institute/lean4human/issues/133)

Learn how Lean4Human verifies and credits proofs, and see who contributed the first accepted solutions. [Lean4Human Story](https://lean4human.org/en/story) · [Community Honors Leaderboard](https://lean4human.org/en/leaderboard)

Link the GitHub account you use to submit proofs to see your first accepted solutions and later verified PRs under **My verified solutions**. [Account](https://lean4human.org/en/account)

To correct credit for a proof or disproof, select **Report an attribution error on GitHub (public)** on its problem page.

In the A008365 example, the maintainer registered Detlefs's conjecture and a contributor used 17 as a counterexample. The solution-only PR received a `disproved` receipt. GitHub blocked a separate PR that also changed the target. [Registered proposition](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/2) · [Verified disproof](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/4) · [Rejected target change](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/5)

## 简体中文

[English](#lean4human-proof-workspace) · **简体中文**

这个模板为每个下游项目接收一个命题 `P`。模板自带空的目标登记表。创建项目后，维护者提交命题原文、出处和 Lean 陈述，贡献者可以用 Lean 证明 `P` 或 `¬ P`。克隆后，在仓库根目录用 `./tbook template status` 查看书库和 Mathesis 两层的安装状态。

可在 Lean4Human 题库浏览命题。[简体中文题库](https://lean4human.org/zh/problems) · [English catalog](https://lean4human.org/en/problems)

### 初始化与本地检查

模板已包含证明工作流和固定版本的 Lean 环境。手动从模板建仓后，先将空的命题登记表和两份工具配置绑定到新仓，再从仓库根目录检查布局。[实例初始化](PROJECT.md#命题-pr-的合并规则) · [命题准备指南](lean/PROPOSITION.md)

```sh
bash docs/layer-mathesis/mathesis check --layout-only
```

布局检查读取 `lean/targets.json`。登记表为空时，安装报告为 `workspace-installed`、`research_ready: false`。维护者登记并开放唯一命题后才接受证明。登记后，解答可以暂空，结论为待定。Lean 验证原命题后记为成立（`proved`），验证同一命题的否定后记为不成立（`disproved`）。编译失败时仍为待定。

解答可以按需启用 trureturing 官方库。证明工作流在验证本次提交时解析解答指定的版本。[选择上游版本](lean/PROOF_SUBMISSION.md#使用-trureturing-定理)

### 本地样稿与 Lean demo

- `docs/layer-mathesis/manuscript/note.tex` 是 Mathesis 的 LaTeX 样稿。复制到自己的写作目录，填写实际作者、陈述和参考文献。
- `lean/demo/` 是初始化安装的独立 Lean 练习。已安装 Lean 的贡献者可以在该目录运行 `lake exe cache get && lake build Solution`，编译对任意整数成立的完全平方公式。这个练习的命题与解答只用于演示。[命题](lean/demo/Target.lean) · [解答](lean/demo/Solution.lean)

### 提交证明

1. 从 `lean/targets.json` 找到已开放的命题 ID 与原文定位，并阅读 `lean/targets/<id>/Target.lean`。
2. 可在仓库根目录运行 `bash docs/layer-mathesis/mathesis harness paper-prepare . <id>` 生成供编辑器使用的 Lake 工作区。将 `<id>` 换成登记表中的 ID。
3. 在 `lean/proofs/<id>/Solution.lean` 导入 `Target`，选择一个方向。证明原命题时声明 `wishpool_solution : wishpool_target_prop`，否证时声明 `wishpool_disproof : ¬ wishpool_target_prop`。给出反例时，用它推出原命题的否定。需要辅助模块时放在 `lean/proofs/<id>/Modules/`。
4. 在自己的 fork 启用 Actions，推送只包含解答及辅助模块的分支。在 fork 的 Actions 页面打开本次提交的 **Paper target contribution** 运行，确认最新提交的 **Fork proof precheck** 通过后，向题仓的 `main` 发起 PR。如果已经提前开了 PR，关闭后从同一分支新开一个即可。想保留讨论，也可以重新打开原 PR。查看当前提交的 **Mathesis paper proof** 检查结果。打开对应运行可查看原始回执。在 Lean4Human 题仓中，门户记录 Lean 验证的是原命题还是其否定。

具体示例见 [Mathesis 解答提交指南](lean/PROOF_SUBMISSION.md)。提交人在 PR 正文确认对原创证明贡献采用 CC BY 4.0。[内容共创协议](PROJECT.md#内容共创协议) · [贡献与协作规范](CONTRIBUTING.md)

在 Lean4Human 题仓中，首个通过验证并合入受保护 `main` 分支的证明或否证确定命题的结论。Lean4Human 用作者 GitHub 账号不可变的数字 ID 将其身份永久记入账本，作者成为题仓维护者。此后，只有首证作者或拥有该题仓 `write`、`maintain` 或 `admin` 权限的用户可以提交经 CI 验证的更新。Lean4Human 会自动关闭其他作者发往 `main` 的 PR。[署名与合并规则](https://github.com/the-omega-institute/lean4human/issues/133)

了解 Lean4Human 如何核验证明和记录署名，也可以查看首证贡献者。[Lean4Human 的故事](https://lean4human.org/zh/story) · [社区荣誉榜](https://lean4human.org/zh/leaderboard)

绑定提交证明时使用的 GitHub 账户，即可在「我的已验证解答」中查看获接纳的首解和后续通过验证的 PR。[用户中心](https://lean4human.org/zh/account)

如需更正证明或否证的署名，请在对应题页选择「向 GitHub 公开反馈署名错误」。

A008365 示例先固定 Detlefs 猜想，再用 17 构造反例。只提交解答的 PR 得到了 `disproved` 回执；另一条 PR 同时改动了目标文件，GitHub 阻止了合并。[登记命题](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/2) · [提交否证](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/4) · [拒绝改题](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/5)
