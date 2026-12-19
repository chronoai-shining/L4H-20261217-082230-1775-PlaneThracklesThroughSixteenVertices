# Four eight-vertex thrackle census entries

The theorem `Thrackle.eight_vertex_first_four_excluded` excludes any satisfying pattern for the first four entries of `Thrackle.instances 8`. These are the two rotations of the triangle–hexagon figure-eight and the two rotations of the dumbbell with two triangles joined by a three-edge path. Lean checks both the exclusion proofs and the identity of all four entries. [Filković, Lemma 3.3(b)](https://arxiv.org/html/2612.01414v1#S3.Thmtheorem3) · [Pinned census](https://github.com/trivial-si/ctc/blob/80fed7267f0df626ac98b610164c63117e195310/lean/formula/ThrackleFormula/Graphs.lean)

The clauses follow from the crossing parity equations, the vertex rotations and the crossing order. For the first figure-eight rotation, the proof also uses the triangle-colouring condition. Lean checks the clauses and their resolution. The combined theorem depends on `propext`, `Classical.choice` and `Quot.sound`.

Build the pinned author modules using the instructions in [the seven-vertex proof](../seven-vertex-census-kernel/README.md) and put the modules' parent directory on `LEAN_PATH`. Then use the following commands in this directory.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true \
  -o SevenVertexSupport.olean ../seven-vertex-census-kernel/SevenVertexSupport.lean
for i in 0 1 2 3; do
  lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true \
    -o "EightVertex$i.olean" "EightVertex$i.lean" || exit
done
lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true \
  -o EightVertexFigureEights.olean EightVertexFigureEights.lean
lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true EightVertexFirstFour.lean
```

The proof files in this directory are licensed under CC BY 4.0. Codex developed and checked the proofs. [Contribution license](https://creativecommons.org/licenses/by/4.0/)
