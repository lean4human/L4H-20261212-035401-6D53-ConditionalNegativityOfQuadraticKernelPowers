# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Conditional negative definiteness of entrywise powers of quadratic kernel matrices

## Original statement

    Let $n$ be a positive integer, let $\lambda_1,\ldots,\lambda_n$ be positive real numbers, and let $t$ and $r$ be real numbers with $-2\le t\le 0$ and $0\le r\le 1$. Define
    $$
    A=\bigl[(\lambda_i^2+t\lambda_i\lambda_j+\lambda_j^2)^r\bigr]_{i,j=1}^n.
    $$
    Is $A$ conditionally negative definite for every such choice? In other words, does
    $$
    \sum_{i=1}^n\sum_{j=1}^n c_i A_{ij}c_j\le 0
    $$
    hold for every $c=(c_1,\ldots,c_n)\in\mathbb{R}^n$ with $\sum_{i=1}^n c_i=0$?

## Source or original work

    Rajendra Bhatia and Tanvi Jain, Mean matrices and conditional negativity, Electronic Journal of Linear Algebra, volume 29, pages 206 to 222, March 2016 journal PDF. Section Two, subsection Nine, the question after Equation Two dot Sixteen, printed page 218 and PDF page 13.

## Definitions and assumptions

    Repeated inputs are allowed. The base of each entry is nonnegative since it equals $(\lambda_i-\lambda_j)^2+(t+2)\lambda_i\lambda_j$. At exponent zero, the entrywise power is the all-ones matrix, with $0^0=1$.
