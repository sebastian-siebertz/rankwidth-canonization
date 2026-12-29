# Canonization parameterized by rank-width

**Lean 4 verification of output correctness and high-level operation counts for the main manuscript, 29 December 2026.**

The main theorem [`Rankwidth.high_level_canonization`](Rankwidth/HighLevel.lean)
gives the canonical graph, one labelling and generators for the full
labelling coset together with a calculation using at most
$2^{189072000 k^2}(n+1)^{52}$ high-level units. Here $k$ is the least
positive feasible width. The constants are deliberately loose.
See [What one operation means](#what-one-operation-means) for the model.
The cost of implementing the primitives is outside this result.

The theorem [`Rankwidth.canonization`](Rankwidth/Main.lean) proves
**correctness of the output** of the hierarchy construction. It assumes
the invariant prediction guarantee in [FarRule](Rankwidth/FarRule.lean) and injections into
the natural numbers for colors and marked colors. It does not assume
invariant root tables or a supplied hierarchy.

For any graph on $n$ vertices the theorem gives a numbered graph that is
equal for two inputs exactly when they are isomorphic. It also gives an
isomorphism to this numbered graph and at most $n^2$ generators of the
automorphism group. Composing with the generated group gives exactly
the labellings to that graph.

The stronger theorem [`Rankwidth.counted_canonization`](Rankwidth/CallBound.lean)
also provides a calculation with at most
$2^{30785 k^2+8}(n+1)^9$ counted steps, where $k$ is the least positive
feasible width. The count includes the calls on marked graphs. Each
step can involve many operations on tables, numbers and cuts.

[**`Rankwidth.table_canonization`**](Rankwidth/TableBound.lean) adds a budget
for the table operations within suitable pieces. It uses the prediction
rule on the sample size and pairwise separation counts. The budget
is $2^{7302785 k^2+8}(n+1)^{10}$. Both constants in the exponents are
loose upper bounds.

**The claimed $2^{O(k^2)}n^{O(1)}$ running time remains unproved in Lean.**
The definitions use classical choice and include noncomputable specifications.
We use the padded probe search and the enlarged trial family described
in the main manuscript. Fixing another encoding or another order on
descriptions can change the numbered representative.

## How to read the verification

Start with the constructors in [Schedule](Rankwidth/Schedule.lean).
A branch first solves the insides of all minimal distinguishing sides
and then the central contraction. A leaf has a terminal orientation and
a [TerminalTree](Rankwidth/TerminalTree.lean). A suitable leaf of that
tree has a [SuitableTree](Rankwidth/SuitableTree.lean). The latter uses
one partition shared by all test orders. The schedule records existence.
It does not specify how to find a cheapest or canonical schedule.

For the other end of the argument, [Indices](Rankwidth/Indices.lean)
defines a table. Its entries are indexed by ordered tuples of distinct
exterior row values that form bases. [Endpoints](Rankwidth/Endpoints.lean)
defines the root-table input and reduces it to the candidate families
in [Pipeline](Rankwidth/Pipeline.lean). The exhaustive example in
[Canon](Rankwidth/Canon.lean) examines all numberings. It is not used
to establish a time bound.

### External inputs and proof boundaries

- [Tree](Rankwidth/Tree.lean) specifies a width certificate. [Width](Rankwidth/Width.lean) constructs a witness
  at some width and proves that the least positive feasible width is
  invariant. [WidthStart](Rankwidth/WidthStart.lean) gives a decision procedure at a proposed width.
- [`FarLemma`](Rankwidth/TerminalPlan.lean) is the numerical prediction
  guarantee used from [Hexagon 2612.07401v1, Lemma 6.3](https://hexagonmath.org/pdf/2612.07401v1#page=20).
  It is specialized to a nonempty uniform list of cuts of rank at most
  $k$, with repetitions allowed and threshold $1/256$.
  [Correction](Rankwidth/Correction.lean) specifies the classes, vectors,
  exceptional centers and agreement on far pairs.
  [RootSchedule](Rankwidth/RootSchedule.lean) lifts the original-vertex
  hypothesis to distributions on contracted atoms. The existence
  hypothesis suffices for existence of a schedule. For correctness of
  the output, [FarRule](Rankwidth/FarRule.lean) also requires the correction matrix to commute
  with relabelling and permutations of the cut list. This uses the
  invariance in the same lemma. Class numbers and the choice of ball
  centers need not be invariant. The rule is a total function. Away from
  valid instances one can choose zero. The statement of the Lean theorem
  takes the rule as an explicit input.
- The hierarchy uses the mathematical predicates defining tangles.
  [Separation](Rankwidth/Separation.lean) also proves how supplied valid
  witness lists give the minimal distinguishing sides. The counting,
  optimization and enumeration routines from the manuscript's appendix
  have not been integrated into an efficient implementation.
- All these assumptions are visible in theorem statements or definitions.
  No external result has been installed as a new Lean axiom.

### Many-child search

The main construction in this part is [`Children.many`](Rankwidth/ManyTable.lean).
For a partition of a nonempty piece, it takes tables on the nonempty
children, an encoding of the colors and a bound $b$ on all cut ranks
between unions of children inside the piece. It gives a parent table.
The theorem `Children.many_map` proves that corresponding inputs give
matching entries for corresponding parent bases.

[Decorate](Rankwidth/Decorate.lean) bounds the number of relabelled copies by the number of
indices. [Children](Rankwidth/Children.lean) and [ChildrenMap](Rankwidth/ChildrenMap.lean) build the local options from
tables and show they are available and correspond. [Rebuild](Rankwidth/Rebuild.lean) uses
consecutive intervals for the sorted copies and proves uniqueness
even with repeated copies. [ManySearch](Rankwidth/ManySearch.lean) connects the scan to that
numbered assembly. [OnPiece](Rankwidth/OnPiece.lean) and [OnPieceMap](Rankwidth/OnPieceMap.lean) remove unused colors
and use the actual cardinality and cut rank as table dimensions.
[UnionInputs](Rankwidth/UnionInputs.lean) proves the required rank hypotheses for the covering
and metric splits. [SplitJoin](Rankwidth/SplitJoin.lean) builds their parent tables given
the tables of the parts.

[The winning description](Rankwidth/InvariantOffer.lean) is independent
of both the temporary types and the order in which the children are
scanned. The theorem assumes that the supplied local sets of copies
are available and correspond under the isomorphism. The sets may
depend on the role and on the masked record of each vertex.
[Assignments](Rankwidth/Assignments.lean) proves that a complete scan uses each nonzero role
exactly once. [Compressed](Rankwidth/Compressed.lean) and [ScanMinimum](Rankwidth/ScanMinimum.lean) show that the scan gives
the same minimum as enumerating the actual vertices. [SelectOffer](Rankwidth/SelectOffer.lean)
proves existence and gives a deterministic rule to resolve ties.

We use the padded search of Section 3.1. We allow
exactly $6d$ slots, padding by repetition when $d>0$. After maximizing
$d$ we maximize the **sum of the ranks** of the stored rectangles.
For a fixed initial minor, [ProbeScore](Rankwidth/ProbeScore.lean) constructs a simultaneous
optimum by extending the seeds. [ReadBox](Rankwidth/ReadBox.lean) and [VisibleScore](Rankwidth/VisibleScore.lean) show
that slot repetitions preserve ranks. [LayoutMinor](Rankwidth/LayoutMinor.lean) and [Offers](Rankwidth/Offers.lean)
pass between the common table and actual probes in both directions.
[BestOffer](Rankwidth/BestOffer.lean) proves that every assignment realizing a winning table
decodes correctly. [Stored](Rankwidth/Stored.lean) reconstructs a cross-child bit from that
table and two records. [PortJoin](Rankwidth/PortJoin.lean) applies this decoder to child entries.
[OfferCount](Rankwidth/OfferCount.lean) bounds the number of descriptions including type guesses
by $2^{81b^2}$, even if the table bits are guessed separately.

The proof tries all role numberings and uses one fixed total order
on descriptions to break ties before comparing the sorted copies.
The record of blank positions suffices for decoding, so the child
code can omit the role number. The seed extensions show that all
ranks can be attained together. The score uses the ranks on all slots,
including any padding. The formal total order uses a finite equivalence
in [ManyTable](Rankwidth/ManyTable.lean). Efficiently implementing a fixed ordering is outside the operation count.

### Evaluating suitable sets

The theorem [`Bank.solve_map`](Rankwidth/SuitableRun.lean) starts with
matching tables on the individual atoms of a suitable set and proves
that the resulting tables match. Its input includes the width tree
on the first graph, the hypotheses on its atoms and an order bound
of $35k$. The evaluator itself uses no terminal orientation or width
certificate. It is defined by a recursion with a depth parameter larger
than the number of atoms in the set. This is a mathematical specification.
A bank is a function supplying tables. The transport result shows which
entries of the bank need to agree. The sharing proof below shows that each child
table need only be computed once at a given parent.

- [Fuse](Rankwidth/Fuse.lean) and [Alternatives](Rankwidth/Alternatives.lean) join two tables, skip empty sides and minimize
  independently at each basis. [Banks](Rankwidth/Banks.lean), [TestsRun](Rankwidth/TestsRun.lean) and [TraceStep](Rankwidth/TraceStep.lean) follow
  a trace from a smaller piece into a partition tree.
- [RepairRun](Rankwidth/RepairRun.lean), [SweepRun](Rankwidth/SweepRun.lean), [ListOrders](Rankwidth/ListOrders.lean) and [Series](Rankwidth/Series.lean) evaluate the common
  refinement. A first list numbers the tests. Sorting the other lists
  by those numbers uses at most one sweep per listed order.
- [MarkerWords](Rankwidth/MarkerWords.lean), [MarkerList](Rankwidth/MarkerList.lean) and [MarkerOrders](Rankwidth/MarkerOrders.lean) verify test costs in basis
  coordinates, coverage and transport. The lists may repeat tests.
  The code search below computes this family without checking every subset.
- [SingletonSweep](Rankwidth/SingletonSweep.lean) handles small sets. It applies the singleton sweep
  directly and repairs the sides after the first cut. [GroupJoin](Rankwidth/GroupJoin.lean) and
  [SuitableJoin](Rankwidth/SuitableJoin.lean) handle the covering case.

### Terminal choices and the full hierarchy

[SampleMap](Rankwidth/SampleMap.lean), [ResidualMap](Rankwidth/ResidualMap.lean) and [TerminalMap](Rankwidth/TerminalMap.lean) transport the data used
at a terminal call. [Trials](Rankwidth/Trials.lean), [TrialsMap](Rankwidth/TrialsMap.lean) and [TrialsLive](Rankwidth/TrialsLive.lean) specify admissible
alternatives, prove invariance of the family, and show that a trial
exists whenever it is needed. The family allows any singleton or
distance ball whose pieces pass the tests, and residual splits given
by at most $2k$ rows that pass the join and suitability tests. This
can include splits beyond those needed for the existence proof.
[TrialRun](Rankwidth/TrialRun.lean) and [TrialMinimum](Rankwidth/TrialMinimum.lean) evaluate them. [TerminalRun](Rankwidth/TerminalRun.lean) proves
that matching tables on the active atoms suffice.

[TangleMap](Rankwidth/TangleMap.lean) proves that the first order of disagreement and the terminal
orientation are forced. [Rebase](Rankwidth/Rebase.lean) and [GroundMap](Rankwidth/GroundMap.lean) move tables across a
contraction. [Evaluation](Rankwidth/Evaluation.lean) gives an evaluation of each schedule and
[CallMap](Rankwidth/CallMap.lean) and [HierarchyMap](Rankwidth/HierarchyMap.lean) prove that **any two** such evaluations
match under an input isomorphism. The proof compares the inner calls
before using their outputs in the central call. [InitialTables](Rankwidth/InitialTables.lean) handles
singletons and graphs with at most one vertex. [RootEvaluation](Rankwidth/RootEvaluation.lean) builds
the invariant tables required by [Endpoints](Rankwidth/Endpoints.lean). [Main](Rankwidth/Main.lean) instantiates this
construction twice, once for ordinary colors and once for marked colors.

### Bounding terminal trials

[RowChoices](Rankwidth/RowChoices.lean) and [SampleBounds](Rankwidth/SampleBounds.lean) prove that we may use one vertex per
distinct correction row. For an empty cut sample the correction is
zero. For nonempty samples the prediction guarantee gives the row bound.
The proof of `Trial.join_of_rows` certifies the cut bound on all unions
of the colors at once. [Shortlist](Rankwidth/Shortlist.lean), [TrialCount](Rankwidth/TrialCount.lean) and [TrialExponent](Rankwidth/TrialExponent.lean) bound
the number of candidate trials. [ReducedMinimum](Rankwidth/ReducedMinimum.lean) proves that the terminal
minimum is unchanged by the reduction. For $n$ original vertices the
bound before filtering is $2^{30785 k^2}(n+1)^2$. It counts candidates,
without charging the cost of finding them or checking their validity.

### Cut queries and tangles

[Trim](Rankwidth/Trim.lean) chooses actual pivot rows and columns. [CutCode](Rankwidth/CutCode.lean) and [CutRead](Rankwidth/CutRead.lean)
prove that keys with the same internal rectangle and exterior rows
are interchangeable under every completion of the partial cut.
[CutBatch](Rankwidth/CutBatch.lean), [CutGroup](Rankwidth/CutGroup.lean), [CutMerge](Rankwidth/CutMerge.lean), [CutColor](Rankwidth/CutColor.lean) and [CutDP](Rankwidth/CutDP.lean) prove a
bottom-up recurrence for a single cut. [AtomTree](Rankwidth/AtomTree.lean) supplies a branch
tree of width at most $4k$ on the current atoms for any instance.

[JointBatch](Rankwidth/JointBatch.lean), [JointGroup](Rankwidth/JointGroup.lean), [JointMerge](Rankwidth/JointMerge.lean), [JointColor](Rankwidth/JointColor.lean) and [JointDP](Rankwidth/JointDP.lean)
extend the recurrence to simultaneous cuts. In `CutDP.Joint.query`,
each atom has a coefficient for each membership pattern. The answer
at a specified vector of orders sums the products of the coefficients
over all tuples of cuts having those orders. The coefficients can be
in any commutative semiring. Giving forbidden patterns coefficient zero
and allowed patterns one gives ordinary counting over the natural
numbers. For $s$ cuts and order limit $b$ there are at most
$2^{5(b+4k)^2 s}$ occupied keys per node and at most
$2^{10(b+4k)^2 s}$ pairs at a join. These are counts of states and pairs.
The proof does not give a bit cost for operations on coefficients.

[ShortWitness](Rankwidth/ShortWitness.lean) and [WitnessLists](Rankwidth/WitnessLists.lean) construct the binary question tree.
[TangleContract](Rankwidth/TangleContract.lean) proves injectivity under restriction for a cheapest
distinguishing cut. [TangleNumber](Rankwidth/TangleNumber.lean) proves the existence of the complete
catalogue and bounds its size. For $h$ atoms and order $p$ there
are at most $\max(1,h-2)$ tangles. Each needs at most $4^p$ witnesses,
each of size at most $p$. Here the Lean parameter $j$ denotes $p-1$.

### Finding the catalogue

[Derivations](Rankwidth/Derivations.lean) proves that a cheapest derivation covering a fixed target
has disjoint children whose union is their parent. [SideClosure](Rankwidth/SideClosure.lean)
and [TangleDual](Rankwidth/TangleDual.lean) turn this into the tangle extension criterion and the
width test. [SeparatorSlots](Rankwidth/SeparatorSlots.lean), [SlotTable](Rankwidth/SlotTable.lean), [SlotSteps](Rankwidth/SlotSteps.lean) and [SlotDecisions](Rankwidth/SlotDecisions.lean)
prove the correctness of the table of minimum separators and the
bound on effective updates. The bound is $2^{55k^2}$ when the number
of atoms is at most $3^{4k+1}$ and $j\le k+1$ with $k$ positive.

[TangleTests](Rankwidth/TangleTests.lean), [TangleOracle](Rankwidth/TangleOracle.lean), [ReadWitness](Rankwidth/ReadWitness.lean) and [TangleSearch](Rankwidth/TangleSearch.lean) prove
that a bounded set of tests distinguishes all tangles, that every
prefix can be checked by the closure calculation, and that accepted
records give short witness lists.

[PatternCount](Rankwidth/PatternCount.lean) proves the exact count and bit bound under arbitrary local
pattern restrictions. [Titanic](Rankwidth/Titanic.lean) and [TripleQuery](Rankwidth/TripleQuery.lean) use three simultaneous
cuts to test for a cheaper cover. We allow overlapping sets in this
test. [Placement](Rankwidth/Placement.lean), [LiftTangle](Rankwidth/LiftTangle.lean), [RecoverTangle](Rankwidth/RecoverTangle.lean), [LiftWitness](Rankwidth/LiftWitness.lean) and [ShortenLists](Rankwidth/ShortenLists.lean)
handle contractions and the transfer of the lists. [MarkerTree](Rankwidth/MarkerTree.lean),
[TreeTransfer](Rankwidth/TreeTransfer.lean) and [TreeSplice](Rankwidth/TreeSplice.lean) prove the width equivalence by an
induction on rooted trees. [Catalog](Rankwidth/Catalog.lean) and [TanglePlan](Rankwidth/TanglePlan.lean) combine the
two smaller catalogues and prove linear bounds on the number of calls.
Finally [InstanceQueries](Rankwidth/InstanceQueries.lean) applies the recursion to every instance
and identifies the exact minimal sides used by the hierarchy.

### Minimum cuts and the first tree

[Marginals](Rankwidth/Marginals.lean) and [LevelSum](Rankwidth/LevelSum.lean) prove the greedy inequality and the identity
for coordinate levels. [ProjectedStep](Rankwidth/ProjectedStep.lean) and [Minimize](Rankwidth/Minimize.lean) bound the number
of rounds of integer submodular minimization by $hD+1$, with $D=4hB^2$
for $h$ elements and values in $[-B,B]$. We keep the empty set and
the level sets. These suffice even when several coordinates agree.
[Pinned](Rankwidth/Pinned.lean) fixes the prescribed elements, and [SlotSearch](Rankwidth/SlotSearch.lean) uses the
complement of a least side to test for a greatest permitted update.
[WidthStart](Rankwidth/WidthStart.lean) tests a proposed width by adding one vertex at a time
and bounds the total number of calls to the splitting procedure by
$n\max(1,2n-5)$.

### Weighted counts, optimization and listing

[WeightQuery](Rankwidth/WeightQuery.lean) records total mass in the exponent of each monomial.
[OptimalQuery](Rankwidth/OptimalQuery.lean) uses min-plus coefficients to test for a solution below
a given cost threshold, including equality. [OrientedQuery](Rankwidth/OrientedQuery.lean) converts
orientation constraints to local tests. Witness tuples can overlap,
so we only use their disjunction for feasibility. [Listing](Rankwidth/Listing.lean) and
[CutListing](Rankwidth/CutListing.lean) split the membership bits of the solutions themselves.
With $m$ bits and $s$ answers the search uses at most $1+2ms$
feasibility calls in total, with at most $3m+2$ between answers.
This also bounds the initial and final waits. [WeightBits](Rankwidth/WeightBits.lean) proves an
upper bound of $2^{19k}(|X|+1)$ bits per intermediate vote weight.

[FairQuery](Rankwidth/FairQuery.lean) and [DistanceQuery](Rankwidth/DistanceQuery.lean) recover the sample size and the separation
counts from one unrestricted query and one query per ordered pair of
atoms. [DistanceRule](Rankwidth/DistanceRule.lean) gives the formulation of the outside prediction
rule that takes these counts. Its evaluation theorem recovers both
the balls and the coloring used in a trial. The output theorem itself
can use the weaker list interface.

### Counting the recursive work

The proof in [Identical](Rankwidth/Identical.lean) identifies agreement under the identity with
equality of tables. [Shared](Rankwidth/Shared.lean) substitutes a cache for the recursive bank.
There is just one calculation per distinct child, even if the same
child occurs in many different test orders.

[TrialJobs](Rankwidth/TrialJobs.lean) lists the pieces used by each trial. [JobSum](Rankwidth/JobSum.lean) and [TerminalSum](Rankwidth/TerminalSum.lean)
sum the costs of shared calculations over these pieces and the reduced
trial family. [Meter](Rankwidth/Meter.lean) counts a hierarchy node once and uses the completed
inner tables in the central call. [RootCost](Rankwidth/RootCost.lean) applies this calculation to
the unique graph in the root family. [TestSum](Rankwidth/TestSum.lean) charges a pair of marked
graph calculations for every image tested, even when the procedure can
stop early. [LabelSum](Rankwidth/LabelSum.lean) adds the queries for the stabilizer chain. [CallBound](Rankwidth/CallBound.lean)
combines this count with the output theorem.

Specifically, the count charges one unit per root output, hierarchy
node, trial family minimum, trial, and node of a shared suitable-set
calculation. A terminal call that directly uses a suitable piece
has no trial family. Each call to the extension test is charged
through its two root calculations. The count excludes local operations
within the charged nodes and the cost of finding the schedules.

### Work within a call

[QueryWork](Rankwidth/QueryWork.lean) counts one unit per tree node, raw row and ordered pair
of raw rows in a direct scan for grouping equal states. We suppress
empty branches. [QueryBits](Rankwidth/QueryBits.lean) proves a bound on the sum of all the
counts at each intermediate node, by setting the indeterminates to
one. [QueryDegree](Rankwidth/QueryDegree.lean) bounds the possible exponents in each entry.
[QueryBound](Rankwidth/QueryBound.lean) combines these estimates for a restricted fair-cut query
when the total mass is at most $5n$. There are at most $5n+1$ mass
positions per entry, coefficients are at most $2^n$, and the count
of scan operations is at most $(2n+1)2^{502k^2+2}$.

[LeastSearch](Rankwidth/LeastSearch.lean) applies integer minimization to the order given by a
marker code. [RealCode](Rankwidth/RealCode.lean) and [RealizeCode](Rankwidth/RealizeCode.lean) check that a symmetric
marker matrix, full cross rank and the existence of individual
exterior representatives suffice. Full rank forces these separately
chosen representatives to be distinct. [BuildMarkers](Rankwidth/BuildMarkers.lean) shows that one
minimization for each of the $2^{2q^2+q}$ codes per basis recovers
the family and the ordered list, including repetitions.

[Circuits](Rankwidth/Circuits.lean) defines a calculation on tables with a budget. A binary
combination or a join of a family of children costs one unit. Taking
a minimum costs one unit plus one per alternative, in addition to
computing the alternatives. Reading a supplied table and handling
an empty piece are free. The store rule charges once for each table
it supplies. [TestSharing](Rankwidth/TestSharing.lean) proves that the charges over the distinct
cells add up according to their sizes. [RepairCost](Rankwidth/RepairCost.lean), [SweepCost](Rankwidth/SweepCost.lean) and
[SeriesCost](Rankwidth/SeriesCost.lean) bound the computations on traces, including later
sweeps of an already settled part. [OrderBudget](Rankwidth/OrderBudget.lean) counts the orders
and tests. [StageCost](Rankwidth/StageCost.lean) and [SharedCircuit](Rankwidth/SharedCircuit.lean) prove that every shared
piece calculation has such a table calculation with a rank limit of
$550k$ on the combinations, joins and minima.

[LocalBound](Rankwidth/LocalBound.lean) bounds the budget per shared node. [Detailed](Rankwidth/Detailed.lean) includes
these calculations in the certificates used by [JobSum](Rankwidth/JobSum.lean) and
[TerminalSum](Rankwidth/TerminalSum.lean). Finally [TableBound](Rankwidth/TableBound.lean) combines the local budget with
the total call count. This gives an upper bound on the allocated
units for the suitable pieces in all calls, including the marked
ones. The counts for search and cut queries are separate.

## What one operation means

The proof of [the main bound](Rankwidth/HighLevel.lean) is an existence
proof of a calculation in a specified cost model. It starts with the
input graph and uses a distance prediction rule and the two color
encodings as parameters. Its conclusion refers to the same output
as the correctness proof. It makes no assumption that a cheap schedule
or a table of answers is supplied. Charges include unused slots, so
the total is an upper bound. A calculation can stop a search early.

1. **Finding the width and the recursion.** [Survey](Rankwidth/Survey.lean) sums the decision
   runs for widths $1$ through $k$, including the first success. A node
   of a `Titanic.Plan` counts as one unit. This is a split and the
   local work of combining the two catalogues, or the complete local
   computation on a small ground set. Both recursive calls are charged.
   At a hierarchy node there is a plan for each order, a filtering pass
   per order and a separator query for each ordered pair of witness
   slots. [BranchTest](Rankwidth/BranchTest.lean) proves that the catalogue size detects disagreement
   and that its lists answer orientation queries. [Descent](Rankwidth/Descent.lean) counts the
   contraction or dispatch, all interior calls and the central call.

2. **Optimal cuts.** [OptimalWalk](Rankwidth/OptimalWalk.lean) counts one optimization, one query
   for each prefix visited in the binary search tree, and one visit
   per answer. A query tests whether a global optimum extends the
   prescribed prefix. The search walks the membership bits of the
   sides themselves, even if a side admits many witnesses. [VoteRun](Rankwidth/VoteRun.lean)
   charges these visits and a stopping and update step in each round,
   and charges rounding once. The result is the distribution used
   in the actual shortlist.

3. **Preparing trials.** [Preparation](Rankwidth/Preparation.lean) sums the optimal third-side
   searches and [MetricBatch](Rankwidth/MetricBatch.lean) over all winning pairs. The latter uses
   one total query and one oriented count for each ordered atom pair.
   It also charges the prediction, ball and singleton choices, and
   all padded row tuples, including repetitions. The counts recover
   the correction matrix and every ball. [Screen](Rankwidth/Screen.lean) charges a check per
   candidate and a readiness test on each of its distinct pieces,
   including those of rejected candidates. A readiness test includes
   a suitability query. The proof reduces the union condition on row
   candidates to the span bound and a nonemptiness check.

4. **Tables.** [PartitionSearch](Rankwidth/PartitionSearch.lean) and [PieceWork](Rankwidth/PieceWork.lean) attach the partition
   searches to the shared nodes. The model counts calls to find
   a maximizing hyperplane test, list maximum proper sides by prefix
   queries, and minimize a marker objective. [TrialWork](Rankwidth/TrialWork.lean) reserves a
   partition pass, basis and word tests, the listing budget, and
   the table circuit budget with a marker allowance at each step.
   A table split, a many-child join, and a comparison of two tables
   each count as one operation. Computing all entries of a join,
   including the entire probe and role search, is internal to that
   operation. A trial has up to three final joins and a minimum
   comparison in addition to its shared calculations. [Dispatch](Rankwidth/Dispatch.lean) sums
   over precisely the shortlisted trials or uses a single piece.

5. **Labellings.** [RootWork](Rankwidth/RootWork.lean) includes width testing for each graph,
   one singleton table per vertex and finalization. [OutputWork](Rankwidth/OutputWork.lean)
   charges both marked root runs and a marking and comparison step
   per extension test. These charges are summed over the greedy rows
   and the ordered pairs in the stabilizer chain. [Scale](Rankwidth/Scale.lean) provides a
   common bound $B=2^{7272000 k^2}(n+1)^2$. The proof bounds a terminal
   calculation by $B^{14}$, a root by $B^{18}$ and the output by
   $B^{26}$. [HighLevel](Rankwidth/HighLevel.lean) expands the last expression.

The proof counts calls to these mathematical procedures. It does
not charge the inner work of a query, a local catalogue step, a
partition pass, a join or a comparison. For example, the proof of
the bound on probe descriptions is useful for estimating the work
inside a join. It is not needed to count calls to the join. The
separate state and arithmetic bounds above support the manuscript's
analysis of these procedures.

## Reproduce the checks

Use an installation of Lean with Elan and Lake. The [toolchain](lean-toolchain)
pins Lean 4.37.1 and the [manifest](lake-manifest.json) pins Mathlib and its
dependencies. From the directory containing `lakefile.toml`, run

```sh
lake exe cache get
sh verify.sh
```

The first command downloads precompiled dependencies and is optional.
The second command builds [Rankwidth.lean](Rankwidth.lean), runs
[Audit.lean](Audit.lean) and replays the project modules with Lean's
`leanchecker` using one thread. Use the same command after edits.
The [GitHub workflow](.github/workflows/lean.yml) expects this directory at
the repository root.

The audit checks that every Lean file directly under `Rankwidth/` is imported,
including indirect imports. It inspects all declarations from the project
modules, including generated ones. It rejects unsafe declarations, new axioms
and axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`.
The script also checks the proof sources for placeholders. The printed
declaration counts include compiler-generated declarations. The audit
checks proof dependencies. A separate mathematical review is needed to
check that the statements express the intended claims.

## Proof map

| Manuscript | Main checked steps |
| --- | --- |
| Cut rank | [Cuts](Rankwidth/Cuts.lean) [CutRank](Rankwidth/CutRank.lean) [Graphs](Rankwidth/Graphs.lean) prove symmetry, submodularity and isomorphism transport. |
| §3, tables | [Rows](Rankwidth/Rows.lean) [Words](Rankwidth/Words.lean) [Indices](Rankwidth/Indices.lean) prove the existence of bases, uniqueness and transport of coordinates and the $2^{q^2}$ index bound. [Tables](Rankwidth/Tables.lean) [TableChoice](Rankwidth/TableChoice.lean) [Binary](Rankwidth/Binary.lean) [BinaryMap](Rankwidth/BinaryMap.lean) verify entries, minima and transport of the binary candidate pool. |
| §3.1, probes | [Probes](Rankwidth/Probes.lean) [Extensions](Rankwidth/Extensions.lean) [FirstMinor](Rankwidth/FirstMinor.lean) [Reuse](Rankwidth/Reuse.lean) [ProbeSets](Rankwidth/ProbeSets.lean) [SixProbes](Rankwidth/SixProbes.lean) [Records](Rankwidth/Records.lean) prove the reconstruction identities, the maximum cut characterization, the seed bound and the existence of at most $6b$ probes touching at most $2b$ children. Equal records determine equal cross-child bits for that probe set. |
| §3.1, join and search | [ManyJoin](Rankwidth/ManyJoin.lean) [PortJoin](Rankwidth/PortJoin.lean) prove that child entries can be renamed and assembled into a displaying parent entry. [Types](Rankwidth/Types.lean) [Templates](Rankwidth/Templates.lean) [Roles](Rankwidth/Roles.lean) bound temporary types and padded specifications, realize prescribed types and verify the role-assignment dynamic program for supplied local options. |
| §4, hierarchy | [Tangles](Rankwidth/Tangles.lean) [Separation](Rankwidth/Separation.lean) [Hierarchy](Rankwidth/Hierarchy.lean) [Atoms](Rankwidth/Atoms.lean) [Passive](Rankwidth/Passive.lean) [Contract](Rankwidth/Contract.lean) [Contractions](Rankwidth/Contractions.lean) cover minimal sides, both merge rules, rounding and the new active and passive atoms. [Branches](Rankwidth/Branches.lean) [Schedule](Rankwidth/Schedule.lean) [RootSchedule](Rankwidth/RootSchedule.lean) establish the recursion and its call bound. |
| §5, marker tests | [Tree](Rankwidth/Tree.lean) [Markers](Rankwidth/Markers.lean) [MarkerFamily](Rankwidth/MarkerFamily.lean) [Successful](Rankwidth/Successful.lean) [MarkerCodes](Rankwidth/MarkerCodes.lean) prove safety, a strict drop, evaluation by compressed data and a bound on the number of codes. [Refinement](Rankwidth/Refinement.lean) [Sweep](Rankwidth/Sweep.lean) [Partition](Rankwidth/Partition.lean) [Transport](Rankwidth/Transport.lean) prove the common refinement and its equivariance. |
| §6, suitable pieces | [Balance](Rankwidth/Balance.lean) [Suitable](Rankwidth/Suitable.lean) [Hyperplanes](Rankwidth/Hyperplanes.lean) [Reward](Rankwidth/Reward.lean) [Division](Rankwidth/Division.lean) [NaturalTests](Rankwidth/NaturalTests.lean) cover the balanced subset and the alternatives in the search. [Functionals](Rankwidth/Functionals.lean) [FlatOrders](Rankwidth/FlatOrders.lean) [Orders](Rankwidth/Orders.lean) [SuitableStep](Rankwidth/SuitableStep.lean) [Subdivision](Rankwidth/Subdivision.lean) [RefineCases](Rankwidth/RefineCases.lean) [SuitableTree](Rankwidth/SuitableTree.lean) construct and transport the shared partition and bound the number of calls. |
| §7, weights | [Comparison](Rankwidth/Comparison.lean) [Packing](Rankwidth/Packing.lean) [Penalty](Rankwidth/Penalty.lean) [Updates](Rankwidth/Updates.lean) [Potential](Rankwidth/Potential.lean) [Distribution](Rankwidth/Distribution.lean) [InvariantWeights](Rankwidth/InvariantWeights.lean) [Entrance](Rankwidth/Entrance.lean) prove the small comparison set, weighted packing, winner bounds, termination, the integer rounding guarantee with total at most $5n$, equivariance of weights and the split into suitable or light pieces. |
| §8, distances | [FairCuts](Rankwidth/FairCuts.lean) [Balls](Rankwidth/Balls.lean) [BallSplit](Rankwidth/BallSplit.lean) prove existence of a fair cut, the discrete threshold estimate, and the large-ball split with child orders at most $35k$. |
| §8, residual components | [Correction](Rankwidth/Correction.lean) [Paths](Rankwidth/Paths.lean) [Components](Rankwidth/Components.lean) prove the $L^{-3}$ component mass bound. [Pieces](Rankwidth/Pieces.lean) [SplitCount](Rankwidth/SplitCount.lean) [HeavyPiece](Rankwidth/HeavyPiece.lean) [Columns](Rankwidth/Columns.lean) first choose a heavy piece and discard only components crossing that piece, giving the required $1/(10L)$ mass and $2k$ row bound. [PartOrder](Rankwidth/PartOrder.lean) [Residual](Rankwidth/Residual.lean) [MetricSplit](Rankwidth/MetricSplit.lean) prove the cut and suitability guarantees. [TerminalPlan](Rankwidth/TerminalPlan.lean) [TerminalCall](Rankwidth/TerminalCall.lean) [TerminalTree](Rankwidth/TerminalTree.lean) connect the cases to the hierarchy. |
| §9, output | [Canon](Rankwidth/Canon.lean) [Labelings](Rankwidth/Labelings.lean) [Pipeline](Rankwidth/Pipeline.lean) [Endpoints](Rankwidth/Endpoints.lean) verify the conditional reduction from root tables through marked extension tests to one labelling and generators. |

## Boundary of the verification

The high-level theorem does not certify an executable program or a
bound in bit operations. That would require efficient representations
and implementations of the operations above, including the choices
in the mathematical definitions. It would also require composing
their costs with the call counts. The manuscript supplies the analysis
of these costs. Lean checks the output and the combinatorial count
under the stated prediction hypothesis.
