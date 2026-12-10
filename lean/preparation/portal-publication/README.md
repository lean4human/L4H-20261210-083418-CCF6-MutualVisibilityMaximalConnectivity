# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Maximal connectivity of full mutual-visibility reconfiguration graphs

## Original statement

    Is the full mutual-visibility reconfiguration graph maximally connected for every finite nonempty connected simple undirected graph $G$? Equivalently, does the equality
    
    $$\kappa(\mathcal{R}_{\mathcal{M}}(G))=\delta(\mathcal{R}_{\mathcal{M}}(G))$$
    
    hold for every such $G$?

## Source or original work

    Julián A. Fresán-Figueroa, Ilán A. Goldfeder and Aldo Lozano-Piña, Reconfiguration graphs of mutual-visibility sets, arXiv:2610.24324v1 (16 October 2026). DOI 10.48550/arXiv.2610.24324. §3.3, paragraph immediately after the proof of Theorem 3.6, printed p. 6 (PDF p. 6). Repeated in §7, last paragraph, printed p. 21 (PDF p. 21). Definitions are in §2, p. 2.

## Definitions and assumptions

    Let $G$ be a finite nonempty connected simple undirected graph. A subset $S\subseteq V(G)$ is a mutual-visibility set if, for every pair of distinct vertices $u,v\in S$, there exists a shortest $u$–$v$ path $P$ in $G$ with $V(P)\cap S=\{u,v\}$.
    
    The mutual-visibility reconfiguration graph $\mathcal{R}_{\mathcal{M}}(G)$ has as vertices all mutual-visibility sets, including the empty set. Distinct configurations $S,T$ are adjacent if $|S\triangle T|=1$, or if there are vertices $x,y$ with $S\setminus T=\{x\}$, $T\setminus S=\{y\}$ and $xy\in E(G)$. These moves are token addition/removal and token sliding, respectively.
    
    For a finite nonempty graph $H$, $\kappa(H)$ is the least number of vertices whose deletion leaves at most one vertex or a disconnected induced graph, and $\delta(H)$ is its minimum degree.
