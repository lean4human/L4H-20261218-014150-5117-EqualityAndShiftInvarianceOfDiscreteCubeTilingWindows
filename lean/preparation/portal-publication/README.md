# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Equality and shift invariance of windows in discrete cube tilings

## Original statement

    For every such tiling, both claims hold.
    
    1. For any two shifts $z,z'\in\mathbb Z^d$, the sets $W_T(z)$ and $W_T(z')$ are equal if and only if for every pair $y,w\in\Delta_d$,
       $$\bigl(r_T(z+\mathbf 1-y)=r_T(z+\mathbf 1-w)\bigr)
       \quad\Longleftrightarrow\quad
       \bigl(r_T(z'+\mathbf 1-y)=r_T(z'+\mathbf 1-w)\bigr).$$
       Each remainder equality records whether $F_y$ and $F_w$ lie in the same block at that shift.
    
    2. The set $W_T(z)$ is constant over all shifts if and only if $T=t+H$ for some $t\in\mathbb Z^d$ and additive subgroup $H\le\mathbb Z^d$ of index $2^d$. The subgroup $H$ consists exactly of the shifts $h$ with $r_T(x+h)=r_T(x)$ for all $x$. It also consists exactly of the shifts $h$ with $x+h\in T$ if and only if $x\in T$ for all $x$. It contains each $2^d e_i$ and therefore has full rank.
    
    In a coset tiling, equality of two remainders is equivalent to the difference of their arguments lying in $H$. In the first claim this difference is $w-y$ at either shift. For example, in dimension one the odd origins $T=1+2\mathbb Z$ omit zero and hence fail the subgroup condition, yet the windows are constant.

## Source or original work

    Jarosław Grytczuk, Andrzej P. Kisielewicz and Krzysztof Przesławski. Cube Tilings, Partition Counters, and the Calkin–Wilf and Kepler Trees. arXiv 2611.12239v1, 9 November 2026. Section 10, Question 10.1, second sentence.

## Definitions and assumptions

    Let $d$ be a nonnegative integer, $K_d=\{0,1\}^d$ and $\Delta_d=K_d-K_d=\{-1,0,1\}^d$. Let $T\subseteq\mathbb Z^d$ be an origin set such that the translates $K_d+t$ for $t\in T$ partition $\mathbb Z^d$. For each point $x$, the remainder $r_T(x)$ is the unique $b\in K_d$ with $x-b\in T$. The origin of the tile containing $x$ is $x-r_T(x)$.
    
    For $y\in\Delta_d$, set $F_y=K_d\cap(K_d-y)$. For $a\in\mathbb Z^d$, let $\Pi_a^T=\{F_y\mid y\in\Delta_d,\ a-y\in T\}$. At shift $z\in\mathbb Z^d$, the window partition is the unindexed set $W_T(z)=\{\Pi_a^T\mid a\in K_d+z\}$. Write $\mathbf 1$ for the all-ones vector and $e_i$ for the coordinate unit vectors.
