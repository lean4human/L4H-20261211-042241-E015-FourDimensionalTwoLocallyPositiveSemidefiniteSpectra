# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Spectral realization of four-dimensional two-locally positive semidefinite matrices

## Original statement

    Let $\lambda=(\lambda_1,\lambda_2,\lambda_3,\lambda_4)\in\mathbb R^4$ satisfy
    $$
    S_1(\lambda)=\sum_{i=1}^{4}\lambda_i\ge 0,\qquad
    S_2(\lambda)=\sum_{1\le i<j\le 4}\lambda_i\lambda_j\ge 0.
    $$
    Must there exist a complex Hermitian matrix $X\in\mathbb C^{4\times4}$ whose eigenvalues, counted with multiplicity, are $\lambda_1,\lambda_2,\lambda_3,\lambda_4$, and whose every two-by-two principal submatrix is positive semidefinite?

## Source or original work

    Johnston, Moein, Pereira and Plosker, Absolutely k-Incoherent Quantum States and Spectral Inequalities for Factor Width of a Matrix (2022), arXiv:2205.05110v2. The authors explicitly pose this smallest open case in the final paragraph of Section 3 on page 7, following Theorem 2 and preceding Section 3.1. They report numerical evidence for sufficiency and leave the proof open.

## Definitions and assumptions

    The spectrum ranges over all real quadruples, including negative, repeated and zero entries, with both inequality boundaries included. The two inequalities use the first and second elementary symmetric polynomials. Hermitian means $X=X^*$, where the star denotes conjugate transpose. By the spectral theorem, the prescribed spectrum is equivalent to $X=U\operatorname{diag}(\lambda)U^*$ for some unitary matrix $U\in\mathbb C^{4\times4}$ with $U^*U=UU^*=I_4$.
    
    The local positivity condition means that, for every pair of distinct indices $i,j\in\{1,2,3,4\}$ and every $a,b\in\mathbb C$,
    $$
    \begin{pmatrix}\overline a&\overline b\end{pmatrix}
    \begin{pmatrix}X_{ii}&X_{ij}\\X_{ji}&X_{jj}\end{pmatrix}
    \begin{pmatrix}a\\b\end{pmatrix}\ge 0.
    $$
    This quadratic form is real because $X$ is Hermitian.
