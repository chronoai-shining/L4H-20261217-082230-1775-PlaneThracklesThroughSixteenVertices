# Coincident crossings in the smooth drawing model

`TripleCrossing.is_drawing` checks the frozen drawing predicate for three straight edges with six distinct endpoints. `TripleCrossing.crossing_time` shows that every pair meets exactly at parameter `1/2` on both edges. In particular, the first edge has the same crossing parameter for the other two. Pairwise transversality is checked from the three nonparallel tangent directions.

Filković’s Section 2.1 explains how to separate such crossings in the polygonal drawing while preserving the underlying graph and its rotation system. A formal reduction from the smooth drawing predicate to the strict crossing orders in Definition 2.1 needs this general-position step. [Source, Section 2.1](https://arxiv.org/html/2612.01414v1#S2.SS1)

To replay with Lean 4.35.0 and the topic’s Mathlib dependencies on `LEAN_PATH`, run these commands from the topic root. Both declarations pass at trust level zero.

```sh
build_dir=$(mktemp -d)
lean -t0 -o "$build_dir/Target.olean" lean/targets/proposition/Target.lean
LEAN_PATH="$build_dir:$LEAN_PATH" lean -t0 research/smooth-drawing-general-position/TripleCrossing.lean
```

## Crossing signs and orders

`SmoothCrossingData.parameters_swap` derives symmetry of the chosen pair of crossing parameters from uniqueness. `crossing_det_nonzero` and `crossing_sign_antisymm` give the required signs from transverse derivative vectors. For vertex-disjoint edges, `first_parameter_interior` and `second_parameter_interior` put both parameters in the open interval. Under `noTripleInteriorCrossings`, `crossing_times_total` makes the crossing-time order strict for distinct other edges. The general-position construction and the conditions involving rotations and triangles remain separate.

Replay after compiling `Target.lean` as above.

```sh
LEAN_PATH="$build_dir:$LEAN_PATH" lean -t0 research/smooth-drawing-general-position/SmoothCrossingData.lean
```

## Local smooth separation for straight lines

For a line of slope a, add δa² times a smooth cutoff that is one on an inner interval and zero outside an outer interval. Two distinct slopes a and b cross exactly at x = −δ(a+b), y = −δab whenever |δ(a+b)| lies inside the inner interval. The slopes at the crossing stay a and b. For δ ≠ 0, distinct slope pairs along one line have distinct crossing times. The construction agrees with the original lines outside the cutoff.

`SeparatedLines.smooth_separation_no_triple` verifies these properties for the line model. For general smooth curves, the remaining local step is to connect this construction to each original arc and control other intersections.

```sh
lean -t0 research/smooth-drawing-general-position/SeparatedLines.lean
```

## Quantitative perturbation of local smooth graphs

For a finite family of smooth graph functions through the same point, `NearbyGraphs.common_slope_window` supplies a common interval on which each derivative is close to its value at the common point. `graph_remainder` derives the corresponding estimate on the functions. Under the stated slope separation and size bounds on the shift, `shifted_crosses_once` gives one intersection per pair and `shifted_no_triple` excludes common intersections of three. These statements work in a local graph chart. Gluing the perturbed portions into a complete drawing remains a separate step.

```sh
lean -t0 research/smooth-drawing-general-position/NearbyGraphs.lean
```

`PerturbationSize.finite_slope_bounds` gives uniform slope magnitude and separation bounds for a finite set of distinct slopes. `PerturbationSize.exists_shift` chooses a single positive shift size that works with the common bounds for the perturbation support and its derivative.

```sh
lean -t0 research/smooth-drawing-general-position/PerturbationSize.lean
```

`SmoothFamilySeparation.separate_finite_graphs` combines these parts. A finite family of smooth graphs through a point with distinct slopes has a simultaneous smooth perturbation supported in a common interval. Each pair crosses once and transversely in that interval, and triple crossings are absent there. The perturbed graphs coincide with the original graphs near the interval endpoints.

```sh
build_dir=$(mktemp -d)
lean -t0 -o "$build_dir/NearbyGraphs.olean" research/smooth-drawing-general-position/NearbyGraphs.lean
lean -t0 -o "$build_dir/PerturbationSize.olean" research/smooth-drawing-general-position/PerturbationSize.lean
LEAN_PATH="$build_dir:$LEAN_PATH" lean -t0 research/smooth-drawing-general-position/SmoothFamilySeparation.lean
```

## Local graph charts for concurrent arcs

A finite family of nonzero tangent vectors admits a common shear after which
every horizontal component is nonzero. Pairwise transverse tangent vectors
then have distinct slopes. For each arc, the one-dimensional inverse
function theorem gives the original parameter as a smooth function of the
new horizontal coordinate. The two chart identities hold on neighborhoods
of the crossing and the original parameter. The derivative of the graph at
the crossing is the new slope.

`CommonSmoothGraph.exists_chart` combines these steps for finite families of
arcs with a common crossing point.

```sh
build_dir=$(mktemp -d)
lean -t0 -o "$build_dir/GraphChartDirection.olean" research/smooth-drawing-general-position/GraphChartDirection.lean
lean -t0 -o "$build_dir/LocalSmoothGraph.olean" research/smooth-drawing-general-position/LocalSmoothGraph.lean
LEAN_PATH="$build_dir:$LEAN_PATH" lean -t0 research/smooth-drawing-general-position/CommonSmoothGraph.lean
```

## Perturbation inside the chart

For globally smooth arcs, the inverse function is smooth on a common
neighborhood of each crossing. `SmoothGraphExtension.exists_global_graph`
uses a bump function to extend each graph while preserving its values
and slope near the crossing.

`SmoothChartPerturbation.exists_separated_chart` fits the whole
perturbation interval inside the common graph chart. Each pair crosses
once and transversely, and triple crossings are absent there. All
graph functions agree with the original arcs near the interval
endpoints. The next step is to glue the changes into the original
parametrized drawing and check the pairwise incidences outside the
local chart.

```sh
build_dir=$(mktemp -d)
export LEAN_PATH="$build_dir:$LEAN_PATH"
src=research/smooth-drawing-general-position
for module in NearbyGraphs PerturbationSize SmoothFamilySeparation GraphChartDirection SmoothGraphExtension; do
  lean -t0 -o "$build_dir/$module.olean" "$src/$module.lean" || exit
done
lean -t0 "$src/SmoothChartPerturbation.lean"
```

## Replacing one arc

`SmoothArcPatch.exists_smooth_replacement` glues a perturbed graph
into an original arc across a parameter interval. The resulting arc
is smooth, agrees with the original outside the interval and preserves
the horizontal coordinate of the chart. Its derivative is nonzero
wherever the horizontal derivative is nonzero.

`LocalArcIsolation.injective_after_patch` preserves injectivity when
the horizontal coordinate is injective on the local chart and the
edited part avoids the far part of the arc. The compact-set lemma in
the same file provides an isolating ball if the crossing is outside
the excluded compact set. Applying the hypotheses simultaneously to
the arcs of the frozen drawing and checking all pairwise intersections
remain open.

```sh
lean -t0 research/smooth-drawing-general-position/SmoothArcPatch.lean
lean -t0 research/smooth-drawing-general-position/LocalArcIsolation.lean
```

## Patch intervals and pairwise crossings

`LocalPatchInterval.monotone_nhds` gives a small chart interval
on which the horizontal derivative is nonzero and the horizontal
coordinate is strictly monotone or strictly antitone.
`LocalPatchInterval.strip_intervals` turns a sufficiently narrow
horizontal strip into an interval of arc parameters in either
orientation.

`PatchedPairCrossing.existsUnique_after_patch` transfers existence
and uniqueness of the perturbed graphs' crossing to the original
parametrized domains, under the stated isolation and coordinate
hypotheses. A mixed crossing lies in both patches because it lies
in the isolating neighborhood and its horizontal coordinate belongs
to the strip. A crossing with both arcs outside the patches would
be an original crossing, whose parameter lies in a patch.

```sh
lean -t0 research/smooth-drawing-general-position/LocalPatchInterval.lean
lean -t0 research/smooth-drawing-general-position/PatchedPairCrossing.lean
```

## Controlling the perturbation neighborhood

`FiniteArcIsolation.exists_isolation` excludes every specified far
piece of every arc and every vertex from one ball about the crossing.
`SmoothChartPerturbation.exists_separated_chart_near` keeps all
perturbed graph points inside any prescribed positive ball radius.
The chart uses `SmoothFamilySeparation.separate_finite_graphs_in_box`
to bound both horizontal and vertical coordinates.

`PatchedTangents.hasDerivAt_graph_lift` computes the derivative of the
perturbed graph lifted to the original coordinates.
`PatchedTangents.transverse` gives pairwise transversality from
distinct graph slopes and a nonzero horizontal speed.

```sh
lean -t0 research/smooth-drawing-general-position/FiniteArcIsolation.lean
lean -t0 research/smooth-drawing-general-position/PatchedTangents.lean
```

## Assembling patches from local chart data

`CommonPatchIntervals.exists_windows` chooses a suitable
parameter window for every arc and a common positive upper
bound on the strip width. The windows can enforce a given
local graph identity or other property near the crossing.

`ArcPatchConstruction.exists_patch` constructs a smooth,
injective and regular patched arc from an isolated chart and
a perturbed graph. It records the original derivative wherever
the patch leaves the arc unchanged and the graph-lift derivative
inside the patch.

`PatchedFamilyCrossings.separated` lifts the graph separation
to the patched parameter domains, including pairwise existence,
uniqueness, transversality and exclusion of triple crossings.
The construction now requires the simultaneous chart, small
strip and isolation data from the given drawing.

```sh
build_dir=$(mktemp -d)
export LEAN_PATH="$build_dir:$LEAN_PATH"
src=research/smooth-drawing-general-position
for module in SmoothArcPatch LocalPatchInterval PatchedPairCrossing LocalArcIsolation PatchedTangents ArcPatchConstruction; do
  lean -t0 -o "$build_dir/$module.olean" "$src/$module.lean" || exit
done
lean -t0 "$src/CommonPatchIntervals.lean"
lean -t0 "$src/PatchedFamilyCrossings.lean"
```

## Separating one cluster of concurrent arcs

`ConcurrentCluster.resolve` constructs the chart, windows, isolating
ball and patches together. It starts from a finite family of injected
regular smooth arcs that meet at one common interior point with
pairwise transverse tangents and have no further pairwise intersections.
A prescribed compact excluded set must miss the common point. The
theorem resolves the cluster into separate transverse crossings and
keeps the old and new patch images in a ball disjoint from the excluded
set.

This is a statement about the selected family. Applying it to the
incident arcs in a frozen drawing requires identifying the compact
excluded images of the other arcs and checking the preserved
crossings between the two groups.

```sh
build_dir=$(mktemp -d)
export LEAN_PATH="$build_dir:$LEAN_PATH"
src=research/smooth-drawing-general-position
for module in NearbyGraphs PerturbationSize SmoothFamilySeparation GraphChartDirection SmoothGraphExtension SmoothChartPerturbation SmoothArcPatch LocalPatchInterval PatchedPairCrossing LocalArcIsolation PatchedTangents ArcPatchConstruction CommonPatchIntervals PatchedFamilyCrossings FiniteArcIsolation; do
  lean -t0 -o "$build_dir/$module.olean" "$src/$module.lean" || exit
done
lean -t0 "$src/ConcurrentCluster.lean"
```

## The frozen drawing can be put in general position

`FrozenGeneralPosition.exists_without_interior_triples` takes a drawing
satisfying the frozen `drawing30` predicate and gives a drawing on the
same vertices and edges with no interior triple crossings. The pairwise
transverse intersection, regularity, endpoint and injectivity conditions
of `drawing30` all hold for the new drawing.

`ResolveFrozenCluster.resolve_at` selects all arcs through one
non-vertex crossing point. It applies the cluster resolution with the
other arc images and all vertices excluded from the perturbation
neighborhood. Any triple crossing after this step already existed
before it and occurs at a different point. The set of non-vertex triple
crossings is finite because each such point is the unique crossing of
some pair of edges. Induction on its cardinality completes the proof.

The remaining reduction to the census must still establish the rotation
data, the topological constraints on the signed crossing order, and
coverage by the abstract cases.

```sh
build_dir=$(mktemp -d)
export LEAN_PATH="$build_dir:$LEAN_PATH"
src=research/smooth-drawing-general-position
lean -t0 -R lean/targets/proposition -o "$build_dir/Target.olean" lean/targets/proposition/Target.lean || exit
for module in NearbyGraphs PerturbationSize SmoothFamilySeparation GraphChartDirection SmoothGraphExtension SmoothChartPerturbation SmoothArcPatch LocalPatchInterval PatchedPairCrossing LocalArcIsolation PatchedTangents ArcPatchConstruction CommonPatchIntervals PatchedFamilyCrossings FiniteArcIsolation ConcurrentCluster SmoothCrossingData FrozenClusterData ResolveFrozenCluster; do
  lean -t0 -R "$src" -o "$build_dir/$module.olean" "$src/$module.lean" || exit
done
lean -t0 "$src/FrozenGeneralPosition.lean"
```


## Signed crossings against a graph

`StraightCrossing.signed_crossing_sum` gives the sum of transverse crossing signs from the sides of the two endpoints. The hypotheses provide finitely many successive intervals, each with one transverse zero of the height function. The crossing direction fixes the signs on both ends of each interval by the intermediate value theorem. Summing the differences gives the endpoint formula.

`StraightCrossing.graph_height_derivative` identifies the derivative of height relative to a graph with the determinant of the graph tangent followed by the crossing path's velocity. These results apply in a graph chart. The global separation and compatibility arguments for Filković's disk conditions remain open. [Source on crossing conditions](https://arxiv.org/html/2612.01414v1#S2)

With the same Lean 4.35.0 and Mathlib environment used for this directory, run `lean --trust=0 -DwarningAsError=true StraightCrossing.lean`. The four audited declarations have only the three standard Lean axioms.

`StraightCrossing.signed_crossings_of_finset` takes the finite set of all transverse zeros in the interval. It orders the zeros, subdivides at the midpoints between consecutive zeros and computes the signed sum from the two endpoint sides. It also covers an empty set of zeros. Lean checks the result with the same replay command.

## Outgoing tangents and short chords at a vertex

`OutgoingTangents.exists_angle_order` lists exactly the incident edges in strictly increasing order of their outgoing tangent arguments. The tangent at a head is reversed so that it points away from the vertex. The target's transversality condition gives a nonzero determinant for every pair of distinct outgoing tangents.

`ShortChords.uniform_short_chord_signs` gives one positive parameter bound for the vertex. For any positive parameter below this bound, all pairs of incident short chords have the same determinant signs as their outgoing tangents. The proof takes limits of the chords divided by the parameter and uses finiteness to choose a common bound. These results supply local data for the rotation system. Compatibility with the disk conditions and coverage by the census remain open.

Build `Target.olean` and `SmoothCrossingData.olean` as above, using an isolated build directory on `LEAN_PATH`. From this directory run the following commands with Lean 4.35.0 and the same Mathlib revision.

```sh
lean --trust=0 -DwarningAsError=true -o "$build_dir/OutgoingTangents.olean" OutgoingTangents.lean
lean --trust=0 -DwarningAsError=true ShortChords.lean
```

`AnchoredRotation.precedes_iff_relativeAngle_lt` expresses the counterclockwise order from a chosen anchor using three determinant signs. It uses the two half-planes determined by the anchor and compares the pair's determinant within a half-plane. `AnchoredRotation.uniform_chord_comparisons` proves that a common positive parameter bound preserves every comparison from every incident anchor when tangent vectors are replaced by short chords.

With the same environment, compile `ShortChords.lean` to `$build_dir/ShortChords.olean` and then run `lean --trust=0 -DwarningAsError=true AnchoredRotation.lean`.

## Rotation on a small circle around a vertex

`IndependentChords.uniform_independent_chord_signs` lets the two arcs use different positive parameters. `LocalCircle.squaredRadius_strictMono_near_zero` uses the limit of the normalized chord and the continuity of the velocity to prove strict radial increase near a regular endpoint. Compactness and injectivity exclude further hits farther along the same arc.

`LocalCircle.circle_hits_preserve_rotation` chooses one positive bound on the squared radius for the entire family at a vertex. Every incident arc crosses each circle below that bound exactly once, and the circle intersections have the outgoing tangent order. The proof uses the independently varying parameters because the edges need not reach the same circle at the same time. `LocalCircle.localArc_center` identifies the center of these circles with the vertex.

Build the modules through `AnchoredRotation.olean` in the same isolated build directory, then run the following commands.

```sh
lean --trust=0 -DwarningAsError=true -o "$build_dir/IndependentChords.olean" IndependentChords.lean
lean --trust=0 -DwarningAsError=true LocalCircle.lean
```

`IsolatedVertexDisks.isolated_circles_preserve_rotation` combines the circle theorem with compact isolation. For any positive parameter cutoff, every sufficiently small closed Euclidean disk contains no other vertex and meets the drawing only in incident arcs below that cutoff. Every incident arc meets the boundary circle exactly once, and the cyclic comparisons on the boundary agree with the outgoing tangents.

Compile `LocalCircle.lean` and `FiniteArcIsolation.lean` into the same isolated build directory, then run `lean --trust=0 -DwarningAsError=true IsolatedVertexDisks.lean`.
