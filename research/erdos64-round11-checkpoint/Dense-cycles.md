# How a large family of shortest cycles yields one dyadic length

Write \(g\) for the girth, \(n=\lfloor g/2\rfloor\), and \(b=\lfloor n/2\rfloor\). The combinatorial lemma takes a finite set \(E\) of records, each carrying a left and a right binary word. A box at depths \((i,j)\) fixes the first \(i\) left bits and \(j\) right bits. Assume any box with \(i,j<n\) and \(i+j=n\) contains at most one record. Assume also
\[
 |E|>2^{n-d},\qquad n\ge 200d+600.
\]
In the graph application a record specifies a shortest cycle through a common edge. Its words describe the two branches taken from that edge. The complementary-depth separation follows from uniqueness of short paths. Extending prefixes to complementary depths shows that a box with \(i,j\le b\) has at most \(2^{n-i-j}\) records.

## Counting missing combinations

A record fails a test at \((i,j)\) if its box lacks one of the four possible pairs of next bits. Relabel the two bits locally so a missing pair is \(11\). Assign the following directional weights, including zeros at the missing pair.

| Bits | Left weight | Right weight |
|---|---:|---:|
| 00 | 6/5 | 6/5 |
| 01 | 2 | 4/5 |
| 10 | 4/5 | 2 |
| 11 | 0 | 0 |

In full boxes both weights are one. For each fixed right bit the left weights sum to two, and conversely. At any observed failing outcome the product is at least \((6/5)^2\).

Consider tests \((i+x,j+m-1-x)\) for \(0\le x<m\), with \(i+m,j+m\le b\). Fix the first \(b\) right bits. Summing products of left weights in ascending left depth preserves the capacity bound at each split, since child capacities halve and the two weights sum to two. Summing all initial boxes gives total at most \(2^n\). Reverse the test order for the right weights to obtain the same bound. If \(D_e\) tests fail on record \(e\), the arithmetic-geometric mean inequality gives
\[
 \sum_e (6/5)^{D_e}\le 2^n.
\]
For \(q=6/5\), Bernoulli's inequality yields \(tq^{4d}\le 4dq^{4d}+5q^t\) for every natural \(t\). Since \(q^4>2\) and \(2^n<q^{4d}|E|\), the total number of failures is at most \((4d+5)|E|\) on each anti-diagonal.

## Scheduling the length

Choose a power of two \(P\) in \([6n,12n)\). Take \(k=2\) if \(5P<36n\), \(k=3\) if \(36n\le5P<51n\), and \(k=4\) otherwise. Divide
\[
 T=k(g-1)-P/2=2kp+s,\qquad 0\le s<2k.
\]
The three ranges give \(\lfloor n/10\rfloor\le p+2\) and \(5p\le2n\). Put \(m=\lfloor n/8\rfloor\), \(i=p-\lfloor m/2\rfloor\), \(j=p+\lfloor m/2\rfloor+1-m\), and \(a=\lfloor n/32\rfloor\). Then \(a\le i,j\), \(i+m\le b\), and \(j+2+m\le b\).

For one shift \(0\le x<m\), use row depth \(i+x\) everywhere and column depth \(j+m-1-x+t_c\) in column \(c\). Taking \(t_c=\min(2,\max(0,s-2c))\) for \(0\le c<k\) gives \(\sum_c t_c=s\), so all \(2k\) depths sum to \(T\). Only three anti-diagonals are tested. Since \(6(4d+5)<m\), some shift keeps a set \(S\) of more than half the records passing every test.

## Finding the required rows and columns

Let \(N=2^a\) and \(L=2^{d+2}\). Fix the bits from depth \(a\) up to depth \(b-1\) on each side. The retained pairs of length-\(a\) prefixes form a bipartite support graph with \(N\) vertices on each side. Some pair of fixed suffixes gives more than \(2N^2/L\) edges. Otherwise the \(2^{2(b-a)}\) suffix choices, each with at most \(2^{n-2b}\) records per edge, give \(L|S|\le 2^{n+1}\), contradicting \(2|S|>2^{n-d}\).

The bound on \(n\) gives \(a>5d+17\), hence \(N>128L^5\). More than \(N/L\) right vertices have degree at least \(N/L\). Each has at least \((\lfloor N/L\rfloor-3)^4\ge (N/(2L))^4\) ordered quadruples of distinct neighbours. If every quadruple had at most three common neighbours, then \((N/L)(N/(2L))^4\le3N^4\), forcing \(N\le48L^5\). Thus a complete four-by-four subgraph exists.

Use \(k\) rows and columns. Each entry has a retained witness. Its full box supplies any prescribed next bits while preserving the required prefixes. Along an alternating cycle of \(2k\) entries, prescribe opposite bits at each joined pair. Distinct depth-\(a\) prefixes keep the tree paths disjoint. In the graph lift a pair branching at depth \(u\) contributes \(2(n-1-u)\) tree edges. Each crossing between the trees contributes \(g-2n+1\) edges, one for even girth and two for odd girth. The \(2k\) paths and \(2k\) crossings thus have total length \(2k(g-1)-2T=P\).

For \(c=\lceil\log_2 n\rceil\), the input inequality holds with \(d=3c+14\) when \(n\ge11800\), and with \(d=2r+4c+18\) when \(n\ge34000\) and \(800r\le n\). These are sufficient bounds. The graph argument must supply the corresponding records and separation.
