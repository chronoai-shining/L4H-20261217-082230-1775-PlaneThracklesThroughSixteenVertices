# Kernel proofs for nine-vertex census entries

Lean checks the exact census index, instance and exclusion of a satisfying pattern for each of the following entries of `Thrackle.instances 9` (zero-based): 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 19. The combined theorem is `Thrackle.checked_nine_vertex_entries_sixteen`. [Filković, Lemma 3.3(b)](https://arxiv.org/html/2612.01414v1#S3.Thmtheorem3) · [Pinned census](https://github.com/trivial-si/ctc/blob/80fed7267f0df626ac98b610164c63117e195310/lean/formula/ThrackleFormula/Graphs.lean)

Lean derives clauses from the crossing-pattern hypotheses and checks the resolution steps. Cases 8, 9, and 10 also use the triangle oddness condition from `Thrackle.Satisfies`. Compile the pinned author modules following the [seven-vertex proof](../seven-vertex-census-kernel/README.md), then run these commands in this directory with the author modules' parent on `LEAN_PATH`.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in RupSplitNineVertex0 RupNineVertex1 RupSplitNineVertex2 RupSplitNineVertex3 RenderedNineVertex4 RenderedNineVertex5 RupSplitNineVertex6 RupSplitNineVertex7 TriangleNineVertex8 TriangleNineVertex9 TriangleNineVertex10 RupSplitNineVertex11 RupSplitNineVertex13 RupSplitNineVertex15 RupSplitNineVertex16 RupSplitNineVertex19; do
  lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit
done
lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true NineVertexSixteen.lean
```

Codex developed and checked these proof files under CC BY 4.0. [Contribution license](https://creativecommons.org/licenses/by/4.0/)
