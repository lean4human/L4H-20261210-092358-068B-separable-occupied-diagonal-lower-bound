# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A uniform occupied-diagonal lower bound for sum-indecomposable separable permutations

## Original statement

    For a positive integer $n$ and $e\in\mathbb Z$, let $M_n(e)$ count the permutations $\sigma$ of $[n]=\{1,\ldots,n\}$ that avoid both classical patterns $2413$ and $3142$, are indecomposable as a direct sum, and have at least one position $j$ with $j-\sigma(j)=e$. For each fixed $e$, count a permutation once even if several positions realize $e$.
    
    Put $b=\sqrt{2}-1$, $\rho=b^2$, $a=1-b$, and
    $$
    O(e)=\frac{2}{a}\sum_{n=1}^{\infty}\rho^n M_n(e).
    $$
    Determine whether there is a single real $c_*>0$ such that for every $e\in\mathbb Z$,
    $$
    O(e)\ge\frac{c_*}{\sqrt{2+|e|}\,\log(2+|e|)}.
    $$

## Source or original work

    Robert Dougherty-Bliss, Alejandro B. Galván, Michaela Polley, and David Shuster, Enumerating separable derangements, arXiv:2608.27583v1 (2026). Page 2 and Definition 2 give pattern avoidance and direct-sum decomposition. Definitions 5–6 and equations (2)–(4), pp. 4–7, give the occupied-diagonal counting convention and recurrences. TrureTuring’s problem dossier and issue #15063 state the normalized uniform lower-bound question motivated by this paper.

## Definitions and assumptions

    A proper direct cut of $\sigma$ is an integer $m$ with $0<m<n$ such that $\sigma(i)<\sigma(j)$ for all $1\le i\le m<j\le n$. Direct-sum indecomposability means that no such cut exists. Only positive lengths contribute, and the singleton contributes exactly at $e=0$. The logarithm is natural.
