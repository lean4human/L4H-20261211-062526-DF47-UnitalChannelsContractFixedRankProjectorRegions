# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fixed-rank ROC contraction under unital quantum channels

## Original statement

    Let $d$ be a positive integer and let $\rho_N$ and $\rho_P$ be density matrices on $\mathbb C^d$, representing the negative and positive states. For each integer $0\le k\le d$, define the rank-$k$ receiver operating characteristic region by
    $$
    R_k(\rho_N,\rho_P)=
    \left\{\bigl(\operatorname{tr}(P\rho_N),\operatorname{tr}(P\rho_P)\bigr)
    \ \middle|\ P\in M_d(\mathbb C),\ P=P^*=P^2,\ \operatorname{rank}P=k\right\}.
    $$
    The two coordinates are the false-positive rate and the true-positive rate, respectively.
    
    Bodor and Koniorczyk conjecture that every completely positive, trace-preserving, unital complex-linear map $\Phi\colon M_d(\mathbb C)\to M_d(\mathbb C)$ satisfies
    $$
    R_k\bigl(\Phi(\rho_N),\Phi(\rho_P)\bigr)\subseteq R_k(\rho_N,\rho_P)
    \qquad\text{for every }0\le k\le d.
    $$
    In other words, for every rank-$k$ orthogonal projector $Q$ on the output, there is a rank-$k$ orthogonal projector $P$ on the input that realizes both rates of $Q$ exactly.

## Source or original work

    András Bodor and Mátyás Koniorczyk, Receiver operation characteristics of quantum state discrimination, March 2016 preprint. Page sixteen of the preprint, in the paragraph after the proof of Proposition Three at the end of the subsection on the quantum Bhattacharyya coefficient.

## Definitions and assumptions

    Each state is a Hermitian positive semidefinite matrix of trace one. Use the same finite-dimensional measurement space and the same projector rank on both sides of the inclusion. Unitality means $\Phi(I_d)=I_d$. Trace preservation holds for all matrices, and complete positivity means $\operatorname{id}_{M_m(\mathbb C)}\otimes\Phi$ preserves positive semidefiniteness for every positive integer $m$.
