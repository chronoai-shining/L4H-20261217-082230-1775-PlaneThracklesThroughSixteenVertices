# Kernel proofs for the nine-vertex thrackle census

The theorem Thrackle.instances_nine_excluded excludes a satisfying crossing pattern for every entry in Thrackle.instances 9. The proof checks the exact list of 20 graphs and rotations against Filković’s enumeration. The hypotheses are those of the author's abstract pattern predicate. [Filković, Lemma 3.3](https://arxiv.org/html/2612.01414v1#S3.Thmtheorem3) · [Pinned census](https://github.com/trivial-si/ctc/blob/80fed7267f0df626ac98b610164c63117e195310/lean/formula/ThrackleFormula/Graphs.lean)

Lean derives the clauses from the order, parity, and triangle conditions and checks the resolution steps. Index 18 is split into modules so its proof can be replayed with lower peak memory.

Compile the pinned author modules following the seven-vertex proof instructions. Then run the following in this directory with the author modules’ parent on LEAN_PATH. [Author module setup](../seven-vertex-census-kernel/README.md)

    export LEAN_PATH="$PWD:$PWD/case18:$LEAN_PATH"
    for module in RupSplitNineVertex0 RupNineVertex1 RupSplitNineVertex2 RupSplitNineVertex3 RenderedNineVertex4 RenderedNineVertex5 RupSplitNineVertex6 RupSplitNineVertex7 TriangleNineVertex8 TriangleNineVertex9 TriangleNineVertex10 RupSplitNineVertex11 TriangleNineVertex12 RupSplitNineVertex13 TriangleNineVertex14 RupSplitNineVertex15 RupSplitNineVertex16 TriangleNineVertex17 RupSplitNineVertex19; do
      lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit
    done
    for source in case18/NineCase18Part*.lean case18/TriangleNineVertex18.lean; do
      module=$(basename "$source" .lean)
      lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o "case18/$module.olean" "$source" || exit
    done
    lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true NineVertexCensus.lean

Codex developed and checked these proof files under CC BY 4.0. [Contribution license](https://creativecommons.org/licenses/by/4.0/)
