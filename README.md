# A countable simple graph with no unfriendly colouring

The theorem constructs a countable simple undirected graph for which every two-colouring has a vertex with strictly more neighbours of its own colour than of the other colour. The comparison is between cardinalities, including at vertices of infinite degree.

## Reproduce the verification

Install Git and elan, open a terminal in this directory, and run:

    lake build DirectTest
    lake env lean CheckDirectTest.lean

The first build needs access to the pinned dependencies. The toolchain file selects Lean 4.36.0 and the manifest records the dependency commits. The check prints the expanded existence theorem and its axiom dependencies. Expect exactly Classical.choice, Quot.sound and propext (order can vary).

## Read the proof

In DirectTest/Graph.lean the vertex type and the edge rules specify the graph. DirectTest/Unfriendly.lean defines the local unfriendly inequality. DirectTest/Final.lean proves that, under an unfriendly colouring, each column answers yes exactly when every later column answers no. If a column answers yes, its successor must therefore answer both no and yes. If none answers yes, column zero must answer yes.

The public result is DirectTest.exists_countable_graph_no_unfriendly_colouring. CheckDirectTest.lean restates it using only simple graph adjacency, Boolean colouring, countability and cardinal comparison.

## Author and licence

Jun Le Goh. This project is licensed under the [Apache License, Version 2.0](LICENSE).

## Provenance

The construction and Lean formalization were developed in an interactive collaboration with OpenAI Codex. The project pins Lean and mathlib to release v4.36.0.


## Palomar preparation

Challenge.lean states the result using only mathlib imports. Solution.lean proves the same declaration from DirectTest. Build these independent modules with `lake build Challenge Solution`. The challenge contains the deliberate statement placeholder used by Comparator. The solution uses the completed proof.

Registry verification uses comparator.json and the pinned public commit.

Registry instructions: https://palomar-registry.org/how-to-submit
