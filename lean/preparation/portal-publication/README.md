# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum number of directed four-cycles in an ornament (Question 1.9, L = 4)

## Original statement

    Fix $L=4$. For each integer $s\ge 1$, let $p\overrightarrow{C_4}$ denote the disjoint union of $p$ directed four-cycles. Call $p$ feasible if this union is an ornament attachable to some finite difference distance magic oriented base at exactly $s$ distinct base vertices by the unshifted weighted sum.
    
    Prove that the least feasible count is $p=s$. On each given base of order $n$ with its specified difference distance magic labeling, prove that the union is attachable at exactly $s$ distinct base vertices precisely when $p\ge s$ and $n\ge s$.

## Source or original work

    Question 1.9 of arXiv:2611.10196v1, page 4, restricted to $L=4$ and all $s\ge 1$. Definitions 1.1–1.2 and 1.4–1.5 specify the labels, weights and attachment.

## Definitions and assumptions

    The base $G$ is a finite oriented graph of order $n$ with a specified difference distance magic (DDM) labeling $g$ bijective onto $\{1,\ldots,n\}$. Its arcs have no loops and at most one direction between two vertices. The weight at a vertex is the sum of incoming neighbors’ labels minus the sum of outgoing neighbors’ labels. A DDM labeling uses consecutive labels beginning at one and gives all vertices the same weight, which is zero. The base may have any connectivity, including being edgeless.
    
    The labeling $h$ of all cycle vertices is a single bijection onto $\{n+1,\ldots,n+4p\}$. For a cycle vertex $x$, its internal weight $w(x)$ is its predecessor’s label minus its successor’s label. Every nonzero magnitude is a base label. For $a>0$, weight $+a$ adds an arc from $x$ to the base vertex labeled $a$, and weight $-a$ adds an arc in the reverse direction. Weight zero adds no cross arc.
    
    The sum retains both sets of internal arcs and both labelings. The resulting graph is oriented and the combined labeling is DDM. Exactly $s$ distinct vertices of the base are incident to cross arcs. Their labels are determined by the nonzero weight magnitudes of the chosen cycle labeling.
