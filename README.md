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

`CausalLib/StructuralEquations.lean` defines recursive equations on a full DAG,
with dependent state spaces and an explicit rank decreasing along parent edges.
`solve` computes the unique solution after replacing any selected equations by
constants. Uniqueness, consistency for simultaneous interventions, agreement on
parent-closed sets, and non-descendant invariance are proved from the equations.

`CausalLib/CausalModel.lean` defines `CausalModel V L State Ω`. The full vertex
type `V ⊕ L` includes the observed vertices and explicitly hidden vertices. The model
contains the structural equations and an exogenous law on the finite space `Ω`.
`observed`, `intervene`, and `intervened` are computed from those equations.
Interventions replace only observed equations and leave latent equations intact.
The noise law is unrestricted: independence is not implicit in this definition.

`M.Compatible D` requires the structural equations to have the full DAG `D`
and assumes the intervention Markov condition on that DAG. In each singleton
intervention world, d-separation in `D.cutOutgoing {x}` implies conditional
independence of the corresponding random variables, including hidden variables.
Consistency and non-descendant invariance are derived from structural equations
when constructing `M.semantics`.

`CausalLib/InterventionSemantics.lean` holds the supporting `InterventionSemantics`
structure and the original adjustment proof. Its `randomWorld` retains the
natural treatment value for the exchangeability argument; the actual intervention
forces treatment. This follows the random-vertex interpretation of
[single-world intervention graphs](https://www.stats.ox.ac.uk/~evans/uai13/Richardson.pdf).
The public structural model is named `CausalModel`.

`CausalLib/Adjustment.lean` defines `FiniteDistribution.adjustmentFunctional`
directly on an observed joint distribution and proves `CausalModel.backdoor_adjustment`:

```text
P(Y = b | do(X := a)) = sum_z P(Y = b | X = a, Z = z) P(Z = z)
```

from `M.Compatible D`, the backdoor criterion on `D`, and `M.Overlap x a Z`.
The criterion uses the observed endpoints `Sum.inl x` and `Sum.inl y` and the
observed adjustment set `Z.map Function.Embedding.inl` inside the full DAG.
`CausalModel.exchangeability_of_backdoor` transfers the resulting conditional
independence to the observed assignments.
The result currently covers a single treatment and outcome vertex, with an
arbitrary finite covariate set. The sum ranges over all joint assignments to
that set, and the right-hand side uses only the observational distribution.

Overlap requires nonzero mass for treatment `a` on each covariate stratum
with nonzero observational mass. It does not require global positivity.
Conditioning is represented by division and returns zero on a null event;
the theorem never cancels a zero conditioning probability. Regression tests
include a concrete causal model, confounded standardization (3/4 observational
conditioning versus 1/2 after adjustment), and a counterexample showing why
overlap cannot be omitted.

## Observational model classes and identification

`FiniteDistribution.map`, `prob_map`, `cond_map`, and `map_map` provide pushforward
distributions and probability transport. `M.observationalDist` is a distribution
on observed assignments, and `M.interventionDist I` is the corresponding
distribution after a simultaneous intervention. Neither distribution exposes `Ω`.

`CausalLib/Identification.lean` defines `ObservationalModelClass D p` and
`IdentifiableAt D p x a y`. Identification means that every pair of compatible
models with full DAG `D` producing `p` agrees on the outcome probabilities
after `do(x := a)`. The models may have different noise-space types and equations.
`backdoor_identifiable` proves this result under the graphical criterion and
overlap in `p`. `CausalModel.doProb_eq_of_observationalDist_eq` gives the direct
pairwise formulation. `CausalModel.outcomeDist_eq_of_observationalDist_eq` identifies
the entire queried outcome distribution. Overlap is necessary; identification is
stated at supported observational distributions rather than asserting
identification at every law.

Regression tests build a structural chain, prove its compatibility, compute its
observational and intervention probabilities, and compare models on `Bool` and
`Bool × Unit` noise spaces. A hidden mediator is counted in directed reachability.
Two compatible models with a hidden common cause in the same full DAG have the
same observations but different intervention distributions,
formally refuting identification for that example.
A dependency audit rejects project axioms and unfinished
proofs and requires the structural and graphical bridges.

## Front-door adjustment and do-calculus

`CausalLib/Frontdoor.lean` proves the single-mediator front-door formula. The
full-DAG certificate gives backdoor blocking for treatment to mediator and for
mediator to outcome given treatment. It also certifies that the mediator
intercepts every directed treatment–outcome path. Edge deletion preserves the
separation needed to exchange observation of the mediator for an intervention
under the fixed treatment. `FrontdoorOverlap` supplies support for the observed
conditionals.

For treatment `x`, mediator `m`, and outcome `y`, the functional is

```text
P(Y = b | do(X = a)) =
  sum_c P(M = c | X = a) sum_t P(Y = b | M = c, X = t) P(X = t)
```

`CausalLib/DoCalculus.lean` proves observation insertion and deletion and
action–observation exchange from `StructuralEquations.SplitMarkov`, a
joint-assignment Markov condition on the full mutilated DAG. It proves action
insertion and deletion in the intervention-indicator formulation from
`StructuralEquations.RegimeMarkov`. That rule checks separation from an
independently randomized switch and requires conditioning support in both
regimes. `DAG.actionDeletionGraph` gives the usual incoming-edge deletion
criterion. `StructuralEquations.rule3_graph_iff` proves equivalence with the
switch graph test, and `do_rule3_actionDeletion` applies Rule 3 directly with
the incoming-edge deletion criterion.

## Executable identification

`DAG.identify order treatments outcomes` implements Tian–Pearl ID for sets of
observed treatments and outcomes in full-DAG causal Bayesian networks. It takes
a topological order of the observed vertices and computes ancestors and
c-components directly through hidden vertices. It returns an `IDExpr` in the
observed joint law or an `IDError` describing the failure.
`IDExpr.eval` evaluates the expression in a finite distribution.
`IDExpr.evalWeights` also supports executable exact rational evaluation.
Evaluation returns `none` on a zero denominator.

The executable ID procedure has regression coverage for front-door
identification, a hidden mediator, joint outcomes, and a confounded bow.
`CausalModel.kernelMass_observedAncestors` proves ancestral pruning from the
structural equations. `CausalModel.identify_sound` proves that every returned
estimand evaluates to the joint intervention probability for models with
independent local equation noises and a strictly positive observed law.
`componentLaws_of_independentNoise` derives both the component product and
the topological prefix extraction formula. The graph-level statement
`DAG.jointEffectIdentifiable_of_identify` quantifies over observed state spaces
and models sharing an observed law. For valid inputs,
`identify_succeeds_iff_no_obstruction` characterizes success by the absence
of a pair of nested c-components. The smaller component belongs to the query's
observed ancestor set. Inside the larger component, every vertex is an
ancestor of some vertex of the smaller one. The larger component intersects
the treatment set. ID succeeds whenever no
hidden vertex parents an observed vertex. The bow regression constructs two
independent-noise models with the same strictly positive observed law and
different effects. General graph-level completeness still requires constructing
such witnesses for every failed query. `IdentifiableAt` concerns a fixed distribution and state family.
For example, the bow graph rejects the graph-level query even though models
whose outcome state is `Unit` all agree at every observed distribution.
The algorithm follows
[Huang and Valtorta, UAI 2006](https://www.cse.sc.edu/~mgv/papers/HuangValtortaUAI06.pdf).

## Build

With Lean installed, run:

```bash
lake build
lake env lean CausalLibTest/DAG.lean
lake env lean CausalLibTest/ADMG.lean
lake env lean CausalLibTest/Backdoor.lean
lake env lean CausalLibTest/Adjustment.lean
lake env lean CausalLibTest/Identification.lean
lake env lean CausalLibTest/LatentModels.lean
lake env lean CausalLibTest/ID.lean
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
