# Kernel proofs for the seven-vertex thrackle census

The theorem `Thrackle.instances_seven_excluded` excludes satisfying patterns for all eight entries in the seven-vertex census used by Filković. The equality `Thrackle.seven_vertex_instances` verifies that the eight named graph and rotation pairs are exactly the pinned author's list. [Paper, Lemma 3.3(b)](https://arxiv.org/html/2612.01414v1#S3.Thmtheorem3) · [Census and pattern definitions](https://github.com/trivial-si/ctc/tree/80fed7267f0df626ac98b610164c63117e195310/lean/formula)

The proofs use clauses implied by crossing parity, vertex rotations and transitivity. The first rotation of the theta graph with paths of lengths 1, 2 and 5 also uses the triangle-colouring condition. A finite search selected the initial clauses. Lean derives those clauses from the hypotheses and checks each resolution step by considering the two possible values of its pivot. The combined theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

Build the pinned author modules `ThrackleFormula.Expr`, `IntExpr`, `Graphs`, `Conditions` and `Spec` in that order. Put their parent directory on `LEAN_PATH`. Run the following from this directory.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true \
  -o SevenVertexSupport.olean SevenVertexSupport.lean
for i in 0 1 2 3 4 5 6 7; do
  lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true \
    -o "SevenVertex$i.olean" "SevenVertex$i.lean" || exit
done
lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true SevenVertexCensus.lean
```

The proof files in this directory are licensed under CC BY 4.0. Codex developed and checked the proofs. [Contribution license](https://creativecommons.org/licenses/by/4.0/) · [License of the pinned author modules](https://github.com/trivial-si/ctc/blob/80fed7267f0df626ac98b610164c63117e195310/LICENSE)
