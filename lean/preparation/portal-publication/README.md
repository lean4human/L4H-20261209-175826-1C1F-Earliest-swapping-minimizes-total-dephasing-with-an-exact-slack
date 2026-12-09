# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Earliest swapping minimizes total dephasing, with an exact slack identity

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
