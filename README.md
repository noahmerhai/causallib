# causallib

Formalizing causal inference structures in Lean 4.

## Structure

`CausalLib/DirectedGraph.lean` defines general finite directed graphs and their
bounded reachability queries and proofs. Self-loops are forbidden, but longer
directed cycles are allowed. This module depends only on Mathlib.

`CausalLib/DAG.lean` imports that foundation. `CausalLib.DAG` extends
`DirectedGraph`, inheriting `adj` and `no_self_loop` and adding an acyclicity
proof. `G.toDirectedGraph` exposes a DAG's underlying directed graph.

`CausalLib/ADMG.lean` defines finite acyclic directed mixed graphs. `ADMG`
extends `DAG`, exposing its directed part through `G.toDAG`, and adds symmetric,
loop-free Boolean `bidirected` adjacency. Bows are allowed: a pair may carry
both a directed and a bidirected edge. Only directed cycles are prohibited.

Import the library with:

```lean
import CausalLib
```

## Constructing a DAG

```lean
open CausalLib

def chain : DAG (Fin 3) where
  adj a b := decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2))
  no_self_loop := by decide
  acyclic := by decide
```

The existing queries remain available in `CausalLib.DAG`:

- `hasEdge`, `inNeighbors`, `outNeighbors`, `neighbors`, `inDegree`, `outDegree`
- `parents`, `children`, `roots`, `leaves` (also `sources`, `sinks`)
- `reachableN`, `reachable`, `canReach`, `ancestors`, `descendants`
- `isAncestor`, `isDescendant`

Reachability follows one or more directed edges. `canReach_self` expresses
acyclicity using the public reachability query.

The neighborhood, degree, source/sink, and reachability queries are implemented
in `CausalLib.DirectedGraph`; the corresponding DAG queries and general
reachability lemmas forward to that implementation. DAG constructors retain
the flat syntax shown above.

## Simple-path d-separation

- `IsPath` requires an adjacency chain in either direction and `List.Nodup`.
- `isCollider`, `segmentBlocked`, and `pathBlocked` implement blocking at
  interior vertices. A collider opens when it or a descendant is conditioned on.
- `dSep`, `dConnected`, and `dSepSet` quantify over simple paths.
- Endpoints do not block paths. The singleton path makes every vertex
  d-connected to itself, including when it is in the conditioning set.
- Symmetry, decomposition, weak union, contraction, and intersection are proved
  directly over simple paths in `dSep_full_graphoid`. Weak union uses
  `active_path_lemma`, which splices a simple prefix with a directed descendant
  path while handling overlaps. `contraction_path` and `intersection_path`
  construct shorter simple prefixes.
- All proofs are complete, with no `sorry` dependencies.

## ADMG marked simple paths

```lean
open CausalLib

def mixed : ADMG (Fin 3) where
  adj a b := decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2))
  no_self_loop := by decide
  acyclic := by decide
  bidirected a b := decide ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))
  bid_no_loop := by decide
  bid_symm := by decide

example : mixed.IsPath [0, 1, 2] [.dirFwd, .bidir] := by decide
example : mixed.pathBlocked ∅ [0, 1, 2] [.dirFwd, .bidir] = true := by decide
example : mixed.pathBlocked ∅ [0, 1, 2] [.dirFwd, .dirFwd] = false := by decide
```

`ADMG.Mark` records the chosen edge at each step: `dirFwd`, `dirBack`, or
`bidir`, relative to traversal. `Mark.valid`, `Mark.flip`, `Mark.intoLeft`, and
`Mark.intoRight` validate edges and expose their orientation. `reverseMarks`
reverses the list and flips each mark.

`IsPath G vertices marks` combines aligned edge validation (`ValidSteps`)
with `vertices.Nodup`. Empty and singleton paths have no marks; mismatched
lists and repeated vertices are rejected. Both `dSep` and `dConnected`
quantify over vertices **and** marks, so the two paths in the bow example
above have different collider status. This mixed-graph separation is also
called m-separation; the API retains the requested `dSep` naming.

`directed`/`hasEdge`, `hasBidirectedEdge`, `adjacent`, `parents`, `children`,
`spouses`, `ancestors`, and `descendants` provide graph queries. Ancestors,
descendants, and collider activation follow directed edges only. As in DAGs,
endpoints never block a path, and singleton paths connect a vertex to itself.

`ADMG.dSepSet_symm`, `dSepSet_decomp`, `dSepSet_weak_union`,
`dSepSet_contraction`, and `dSepSet_intersection` prove all five graphoid
axioms without disjointness assumptions. They are collected in
`dSep_semigraphoid` and `dSep_full_graphoid`. The proofs operate directly on
marked simple paths: reverse/flip for symmetry, shorten prefixes for
contraction and intersection, and splice a directed descendant path for weak
union. Overlaps are resolved by shortening the continuation while preserving
simplicity and marks.

`DAG.toADMG` embeds a DAG with no bidirected edges. The theorems
`DAG.toADMG_dSep_iff`, `DAG.toADMG_dSepSet_iff`, and
`DAG.toADMG_dConnected_iff` establish agreement with the original DAG API.

## Backdoor criterion

`CausalLib/Backdoor.lean` adds `IsBackdoorPath`, `backdoorSep`,
`backdoorSepSet`, `backdoorCriterion`, and `backdoorCriterionSet` in both
the `DAG` and `ADMG` namespaces. They are included by `import CausalLib`.

`G.backdoorCriterion x y Z` requires distinct treatment and outcome vertices,
neither endpoint in `Z`, no directed descendant of `x` in `Z`, and blocking
of every simple path from `x` to `y` whose first edge points into `x`.
This is the graphical [backdoor criterion](https://ftp.cs.ucla.edu/pub/stat_ser/r355.pdf);
the probability theorem described below connects this criterion to adjustment.
The set version requires pairwise disjoint treatment, outcome, and adjustment
sets, excludes descendants of every treatment, and checks backdoor blocking
for every treatment–outcome pair. It uses paths in the original graph.

In ADMGs, the first chosen mark must be `dirBack` or `bidir`.
Blocking uses the existing marked-path rules, so bows retain their separate
causal and bidirected paths. `ADMG.not_backdoorSep_of_bidirected` proves that
a direct bidirected edge between the endpoints prevents backdoor blocking
for every adjustment set.
`ADMG.not_backdoorCriterion_of_bidirected` rules out the criterion directly.
For treatments with no incoming arrowheads, `ADMG.backdoorSep_of_no_arrowheads`
establishes backdoor blocking from the absence of parents and spouses.

`DAG.toADMG_backdoorCriterion_iff` and
`DAG.toADMG_backdoorCriterionSet_iff` prove that embedding a DAG preserves
the criterion; corresponding theorems cover backdoor blocking.
`backdoorCriterionSet_singleton` relates the set and vertex APIs.
Adjustment sets containing a treatment descendant are ruled out by
`not_backdoorCriterion_of_descendant` in either namespace.

## Finite backdoor adjustment

`CausalLib/GraphSurgery.lean` supplies `cutIncoming` and `cutOutgoing` for
DAGs and ADMGs. Incoming surgery removes incident bidirected edges; outgoing
surgery retains them. Edge deletion preserves acyclicity and cannot create
directed reachability. `ADMG.dSep_cutOutgoing_of_backdoorSep` proves that
backdoor blocking implies separation in the outgoing-deleted graph.

`CausalLib/FiniteProbability.lean` defines normalized nonnegative finite
probability tables, event probabilities, conditioning, and division-free
conditional independence. `FiniteDistribution.ofPMF` converts a Mathlib `PMF`.
`FiniteDistribution.adjustment` proves the standardization identity from
consistency, conditional exchangeability, and overlap, including null
covariate strata.

`CausalLib/CausalModel.lean` defines finite `SingleWorldModel`s on ADMGs, with
possibly different state spaces at different vertices. The explicit causal
assumptions are consistency, invariance of non-descendants under intervention,
and a graphical Markov property for each single-world intervention. The
random treatment vertex retains its natural value in `randomWorld`; the
actual `intervened` assignment forces it to the supplied value. This follows
the random-vertex interpretation of
[single-world intervention graphs](https://www.stats.ox.ac.uk/~evans/uai13/Richardson.pdf).
These assumptions are model fields; deriving them from independent-error
structural equations is not yet implemented. The adjustment formula itself
is proved, not assumed as a model field.

`SingleWorldModel.backdoor_adjustment` proves

```text
P(Y = b | do(X := a)) = sum_z P(Y = b | X = a, Z = z) P(Z = z)
```

from `G.backdoorCriterion x y Z` and `M.Overlap x a Z`.
`SingleWorldModel.exchangeability_of_backdoor` is the graphical-to-probabilistic
bridge used in that proof; `DAG.backdoor_adjustment` specializes it to DAGs.
The result currently covers a single treatment and outcome vertex, with an
arbitrary finite covariate set. The sum ranges over all joint assignments to
that set, and the right-hand side uses only the observational distribution.

Overlap requires nonzero mass for treatment `a` on each covariate stratum
with nonzero observational mass. It does not require global positivity.
Conditioning is represented by division and returns zero on a null event;
the theorem never cancels a zero conditioning probability. Regression tests
include a concrete causal model, confounded standardization (3/4 observational
conditioning versus 1/2 after adjustment), and a counterexample showing why
overlap cannot be omitted. General do-calculus, ID, and a constructor from
recursive structural equations remain future work.

## Build

With Lean installed, run:

```bash
lake build
lake env lean CausalLibTest/DAG.lean
lake env lean CausalLibTest/ADMG.lean
lake env lean CausalLibTest/Backdoor.lean
lake env lean CausalLibTest/Adjustment.lean
```

The Lean version and Mathlib dependency are pinned by `lean-toolchain` and
`lake-manifest.json`.

The regression checks cover cycle detection, DAG construction and queries,
overlapping reroutes, and simple-prefix shortening. They also audit the graphoid
proofs to require direct simple-path helpers and approved separation declarations. The ADMG
suite additionally covers chains, forks, mixed and bidirected colliders,
directed-descendant activation, bows, reversal, malformed paths, repeated
vertices, empty endpoint sets, and the DAG embedding. Its dependency audit
requires the direct simple-path helpers and rejects project axioms, unfinished
proofs, and reuse of DAG separation theorems.
