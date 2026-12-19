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
