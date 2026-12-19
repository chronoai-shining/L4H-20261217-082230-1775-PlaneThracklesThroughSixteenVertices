# Kernel proofs for the eight-vertex thrackle census

The theorem `Thrackle.instances_eight_excluded` excludes satisfying patterns for all fourteen entries of `Thrackle.instances 8`. Lean checks the exact ordered census, including the names, edge arrays and rotations. [Filković, Lemma 3.3(b)](https://arxiv.org/html/2612.01414v1#S3.Thmtheorem3) · [Pinned census](https://github.com/trivial-si/ctc/blob/80fed7267f0df626ac98b610164c63117e195310/lean/formula/ThrackleFormula/Graphs.lean)

The initial clauses follow from crossing parity, the vertex rotations and transitivity of crossing order. Four of the fourteen proofs also use the triangle-colouring condition. A finite search chose the clauses and derived the resolution traces. Lean proves the initial clauses from the exact hypotheses and verifies each resolution step. The combined theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

Build the pinned author modules using the instructions in [the seven-vertex proof](../seven-vertex-census-kernel/README.md) and put the modules' parent directory on `LEAN_PATH`. Then use the following commands in this directory.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true \
  -o SevenVertexSupport.olean ../seven-vertex-census-kernel/SevenVertexSupport.lean
for i in 0 1 2 3 4 5 6 7 8 9 10 11 12 13; do
  lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true \
    -o "EightVertex$i.olean" "EightVertex$i.lean" || exit
done
lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true EightVertexCensus.lean
```

The proof files in this directory are licensed under CC BY 4.0. Codex developed and checked the proofs. [Contribution license](https://creativecommons.org/licenses/by/4.0/)
