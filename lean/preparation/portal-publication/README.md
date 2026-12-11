# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Row equivalence to quasi-Toeplitz matrices

## Original statement

    For every positive integer $n$ and every matrix $A\in\mathbb{C}^{n\times n}$, there exists a quasi-Toeplitz matrix $Q\in\mathbb{C}^{n\times n}$ that is row equivalent to $A$. In matrix form, there is an invertible $P\in\mathbb{C}^{n\times n}$ with $A=PQ$.

## Source or original work

    Ignacio García-Marco, Irene Márquez-Corbella, and Daniel Seco, On the minimum number of Toeplitz factors of a matrix (2025), page sixteen, Section Five dot Two, Conjecture Five dot Two and the definition of quasi-Toeplitz matrices immediately preceding it.

## Definitions and assumptions

    A matrix $T\in\mathbb{C}^{n\times n}$ is Toeplitz if $T_{i,j}=T_{i+1,j+1}$ for all $1\le i,j<n$. A matrix $Q\in\mathbb{C}^{n\times n}$ is quasi-Toeplitz if there are such a matrix $T$ and a set of retained row indices $S\subseteq\{1,\dots,n\}$ such that, for every $1\le i,j\le n$,
    $$
    Q_{i,j}=\begin{cases}
    T_{i,j},& i\in S,\\
    0,& i\notin S.
    \end{cases}
    $$
    The set $S$ may be empty or contain all rows.
