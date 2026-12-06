# A countable simple graph with no unfriendly colouring

The theorem constructs a countable simple undirected graph for which every two-colouring has a vertex with strictly more neighbours of its own colour than of the other colour. The comparison is between cardinalities, including at vertices of infinite degree.

[Palomar Registry entry PALOMAR-2026-12-05-000063](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000063)

## The classical problem and the theorem

Does every countable undirected graph admit a partition into two classes such that each vertex has at least as many neighbours in the other class as in its own? Equality is allowed, and the comparison is between cardinalities even at vertices of infinite degree. Aharoni, Milner and Prikry record the conjecture of Cowan and Emerson for general graphs. Aurichi and Real explicitly pose the remaining countable case in the introduction to their 2024 paper. [Aharoni, Milner and Prikry, *Unfriendly partitions of a graph* (1990)](https://doi.org/10.1016/0095-8956%2890%2990092-E) · [Aurichi and Real, *Remarks on the countable case of the Unfriendly Partition Problem* (2024)](https://arxiv.org/abs/2412.14151)

The submitted theorem `UnfriendlyPartition.counterexample` is the logical negation of that countable assertion. Its witness is a countable vertex type with a simple graph (symmetric adjacency and no loops). An arbitrary function from the vertices to `Bool` gives the two classes. For every such function there is a vertex at which the set of opposite-colour neighbours has strictly smaller cardinality than the set of same-colour neighbours. In particular, at a vertex of countably infinite degree the unfriendly condition requires infinitely many opposite-colour neighbours. The quantifier ranges over all colourings, with no definability restriction. [Formal statement](Challenge.lean)

## Proof idea

Picture the graph as a triangular array with infinitely many rows and columns, both numbered $0,1,2,\ldots$. On the diagonal, column $i$ has a test that gives a **yes** or **no** answer once the graph is coloured. Row $i$ extends to the right from that test, with one finite cell in every column $k>i$.

```text
           Column 0       Column 1       Column 2       Column 3
Row 0       test 0    ←   cell (0,1) ←   cell (0,2) ←   cell (0,3) ← ···
Row 1                     test 1     ←   cell (1,2) ←   cell (1,3) ← ···
Row 2                                    test 2     ←   cell (2,3) ← ···
Row 3                                                   test 3     ← ···
  ⋮                                                                   ⋱
```

Each test controls all the cells **above it in its column**. The arrows show how a colour can pass **left along a row** toward that row’s test. All edges of the graph are undirected.

Under any unfriendly two-colouring, the construction forces a single rule:

> Column $i$ answers **yes** if and only if every column after $i$ answers **no**.

Row $i$ has a finite set of vertices called *terminals*. Each terminal is adjacent to vertices in its own test and to vertices in every cell of the row. **The terminals are the only vertices of infinite degree.** Each cell has two equally large groups of voters controlled by its column. At a **no**, the groups agree and force the cell to copy the next cell whenever that cell’s outputs agree. At a **yes**, the groups take opposite colours and their votes cancel, allowing a sufficient majority among the row terminals to determine the cell’s outputs. These connections force the rule above using only the unfriendly condition that every vertex must have at least as many neighbours of the opposite colour as of its own.

No sequence of answers obeys this rule. If column $i$ answers yes, every later column answers no, including $i+1$. But then every column after $i+1$ answers no, so $i+1$ must answer yes. The only remaining possibility is that all columns answer no. In that case every column after $0$ answers no, so column $0$ must answer yes.

Thus the graph has no unfriendly two-colouring.

## How the construction fits the earlier results

Aharoni, Milner and Prikry proved that an unfriendly partition exists for every countable graph with only finitely many vertices of infinite degree. Here there is a distinct infinite-degree terminal in every row. The finite pieces enforce a rule on a sequence of Boolean answers: column *i* answers yes exactly when every column after *i* answers no. A yes forces all later answers to be no, which makes the very next answer yes. If all answers are no, the first answer must be yes. The role of the graph construction is to force that impossible rule using the ordinary undirected neighbour inequality. [Aharoni, Milner and Prikry (1990)](https://doi.org/10.1016/0095-8956%2890%2990092-E) · [Graph construction](DirectTest/Graph.lean) · [Contradiction](DirectTest/Final.lean)

Three positive results further constrain any countable counterexample.

- Henning Bruhn, Reinhard Diestel, Agelos Georgakopoulos and Philipp Sprüssel proved that every rayless graph admits an unfriendly partition. Thus the graph constructed here must contain a ray, a one-way infinite simple path. [*Every rayless graph has an unfriendly partition*](https://arxiv.org/abs/0901.4858)
- Eli Berger proved, in particular, that every countable graph containing no subdivision of a countably infinite clique admits an unfriendly partition. His theorem therefore forces a more specific structure in this example: it contains infinitely many branch vertices with a path for every pair, whose interiors are mutually disjoint and avoid the branch vertices. [*Unfriendly partitions for graphs not containing a subdivision of an infinite clique*](https://doi.org/10.1007/s00493-015-3261-1)
- Rafał Kalinowski, Monika Pilśniak and Marcin Stawiski proved that line graphs of any cardinality admit a majority colouring even when each vertex has its own list of two permitted colours. Giving every vertex the same two colours yields an unfriendly partition. Consequently the witness here cannot be a line graph. [*Unfriendly Partition Conjecture Holds for Line Graphs*](https://doi.org/10.1007/s00493-024-00131-1)

Milner and Shelah had already disproved the assertion for arbitrary cardinalities. Their Theorem 2 constructs, for every infinite cardinal λ, a graph of size (2^λ)^(+ω), the supremum of the finite cardinal successors of 2^λ, with no unfriendly partition. All its vertices have infinite degree. Passing to a countable induced subgraph changes the neighbour sets on both sides of the inequality, so their theorem gives no countable witness. The witness here is built directly from countably many finite pieces and the row terminals. [Milner and Shelah, *Graphs with no unfriendly partitions* (1990), Theorem 2](https://shelah.logic.at/files/129081/graphs-with-no-unfriendly-partitions.pdf)

## Origin and limits of the search

The metadata records this project's explicit construction as an original proof. On 5 December 2026 we searched web-indexed journal articles, arXiv records and university repositories using the phrases “countable graph no unfriendly partition”, “unfriendly partition conjecture countable graph”, and the alternative terminology “majority 2-colouring”. We checked the classical papers above, the recent account by Aurichi and Real, and nearby formulations. For example, a counterexample for directed graphs can count only outgoing neighbours, and a Borel counterexample can exclude only colourings satisfying a regularity condition. Neither conclusion implies the theorem stated here. [*Majority choosability of countable graphs*](https://doi.org/10.1016/j.ejc.2023.103829) · [Katan, *Exploring the Unfriendly Partition Conjecture* (2024)](https://ruj.uj.edu.pl/entities/publication/f812235b-5bc0-4179-a219-51393850098d) · [*Unfriendly partitions of locally finite Borel graphs* (2026)](https://arxiv.org/abs/2609.11919)

We found no earlier proof for countable simple undirected graphs with unrestricted two-colourings. This is a report of the search, and priority remains open to correction. Unpublished work, recent material awaiting indexing, or an equivalent result under different terminology may have escaped it.

## Reproduce the verification

Install Git and elan, open a terminal in this directory, and run:

    lake build DirectTest
    lake env lean CheckDirectTest.lean

The first build needs access to the pinned dependencies. The toolchain file selects Lean 4.36.0 and the manifest records the dependency commits. The check prints the expanded existence theorem and its axiom dependencies. Expect exactly Classical.choice, Quot.sound and propext (order can vary).

## Read the proof

In DirectTest/Graph.lean the vertex type and the edge rules specify the graph. DirectTest/Unfriendly.lean defines the local unfriendly inequality. DirectTest/Final.lean proves that, under an unfriendly colouring, each column answers yes exactly when every later column answers no. If a column answers yes, its successor must therefore answer both no and yes. If none answers yes, column zero must answer yes.

The public result is DirectTest.exists_countable_graph_no_unfriendly_colouring. CheckDirectTest.lean restates it using only simple graph adjacency, Boolean colouring, countability and cardinal comparison.

## Author and licence

Jun Le Goh, using OpenAI Codex. This project is licensed under the [Apache License, Version 2.0](LICENSE).
