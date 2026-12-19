# Kernel proofs for seven-vertex thrackle census entries

These Lean proofs exclude named patterns in the seven-vertex census used by Filković. The source and census are fixed at the following editions. [Paper, Lemma 3.3(b)](https://arxiv.org/html/2612.01414v1#S3.Thmtheorem3) · [Census and pattern definitions](https://github.com/trivial-si/ctc/tree/80fed7267f0df626ac98b610164c63117e195310/lean/formula)

Each file contains a theorem identifying the exact entry and a proof that a pattern on it cannot satisfy the source's constraints. A finite search selected clauses implied by the parity of the crossing equations, the vertex rotations and transitivity. Lean proves each selected clause from the pinned pattern definitions and checks the resolution steps. The axiom printouts list only `propext`, `Classical.choice` and `Quot.sound`.

Build the pinned author modules `ThrackleFormula.Expr`, `IntExpr`, `Graphs`, `Conditions` and `Spec` in that order. Put their parent directory on `LEAN_PATH`, then run the following from this directory.

```sh
for proof in SevenVertex*.lean; do
  lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true "$proof" || exit
done
```

The proof files in this directory are licensed under CC BY 4.0. Codex developed and checked the proofs. [Contribution license](https://creativecommons.org/licenses/by/4.0/) · [License of the pinned author modules](https://github.com/trivial-si/ctc/blob/80fed7267f0df626ac98b610164c63117e195310/LICENSE)
