# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Small-squeezing genuine multi-entropy at higher replica orders

## Original statement

    Let $W(a)$ have diagonal entries $a$ and off-diagonal entries $e^-(a,N)$ given by Equation (3.1).
    
    $$
    e^-(a,N)=\frac{(a^2-1)(N-2)-\sqrt{a^2-1}\sqrt{(a^2-1)N^2+4(N-1)}}{2a(N-1)}.
    $$
    
    Use the real Gaussian density kernel from Equation (2.22).
    
    $$
    \rho_a(x,y)=\det\bigl(W(a)/\pi\bigr)^{1/2}\exp\!\left(-\frac{x^{\mathsf T}W(a)x+y^{\mathsf T}W(a)y}{2}\right).
    $$
    
    The tripartite partition function $Z_n^{(3)}$ integrates the product of one kernel per replica on $(\mathbb{Z}/n\mathbb{Z})^2$ over all unprimed coordinates. In the kernel for replica $(i,j)$ the primed coordinates of $A,B,C$ come from replicas $(i+1,j),(i,j+1),(i,j)$, respectively. Each bipartite partition function $Z_n^{(2)}$ uses a single cyclic shift on the first block and the identity on the second. In both cases $Z_1^{(q)}=1$ and $S_n^{(q)}=\log Z_n^{(q)}/\bigl((1-n)n^{q-2}\bigr)$. Define the genuine multi-entropy by Equation (2.10).
    
    $$
    G_n(a;m)=S_n^{(3)}(A:B:C)-\frac12\left[S_n^{(2)}(AB:C)+S_n^{(2)}(BC:A)+S_n^{(2)}(CA:B)\right].
    $$
    
    Determine the leading small-squeezing term for every integer $n\ge4$ and $m\ge1$, as suggested by the paragraph following Equation (3.10). In the explicit formulation of this question, prove the right-hand limit
    
    $$
    \lim_{a\to1^+}\frac{G_n(a;m)}{(a-1)^2}
    =-\frac{nm(m+2)}{8(n-1)(m+1)^2}.
    $$
    
    The nonzero limit gives the coefficient of the leading quadratic term.

## Source or original work

    Hugo A. Camargo and Mitsuhiro Nishida, Genuine Multi-Entropy of Fully Symmetric Gaussian States, arXiv 2609.30754v1, 25 September 2026. The small-squeezing bullet in Section 3.2, printed page 10, gives Equation (3.10) and identifies the difficulty of obtaining a corresponding expression at higher replica orders.

## Definitions and assumptions

    Fix natural numbers $n\ge 4$ and $m\ge 1$. Consider the fully symmetric pure bosonic Gaussian state from Section 3.1 with $(N_A,N_B,N_C)=(m,1,1)$ and $N=m+2$. The real squeezing parameter $a$, the inverse of the local purity, approaches one through $a>1$.
