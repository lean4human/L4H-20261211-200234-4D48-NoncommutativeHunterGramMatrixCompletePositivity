# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Complete positivity of the noncommutative Hunter Gram matrices

## Original statement

    Let $W_{n,d}$ be the set of words of length $d$ in the letters $x_1,\ldots,x_n$. Let $\alpha$ be abelianization, which sends each word to the commutative monomial with the same letter multiplicities. Write $m_i(w)$ for the number of occurrences of $x_i$ in $w$, and let $u^*$ be the reversal of $u$. For $u,v\in W_{n,d}$, define the real matrix $G_{n,d}$ by
    
    $$
    (G_{n,d})_{u,v}
    =\frac{1}{\left|\alpha^{-1}\!\left(\alpha(u^*v)\right)\right|}
    =\frac{\prod_{i=1}^{n}\bigl(m_i(u)+m_i(v)\bigr)!}{(2d)!}.
    $$
    
    The conjecture asserts that for every pair of positive integers $n,d$, the matrix $G_{n,d}$ is completely positive. That is, there exist a finite number of rows $r$ and a real matrix $S\in\mathbb{R}^{r\times n^d}$ with columns indexed by $W_{n,d}$ and every entry nonnegative, such that $G_{n,d}=S^{\mathsf T}S$.

## Source or original work

    Stephan Ramon Garcia and Jurij Volčič, A noncommutative generalization of Hunter’s positivity theorem, 2025. Conjecture Four dot Six in Section Four on page twelve.

## Definitions and assumptions

    The alphabet size $n$ and the word length $d$ are positive integers. The entries of the factor $S$ are real.
