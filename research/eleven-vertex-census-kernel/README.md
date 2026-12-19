# Eleven-vertex abstract census

Filković's abstract census has 38 eleven-vertex entries. The theorem `Thrackle.eleven_vertex_case_0` excludes `wedge_3_9_rot0`, the first rotation of the figure-eight graph with cycles of lengths three and nine. Lean checks 121 clauses from the order and parity conditions and replays 202 additional clauses to derive the contradiction. The theorem `Thrackle.eleven_vertex_entry_0` verifies the index in the author's list. [Filković's fixed edition](https://arxiv.org/html/2612.01414v1)

The earlier odd-dumbbell theorem excludes rows 6, 7, 8, 9, 12, 13, 16 and 17. It uses the cut-parity proof linked in the ten-vertex replay instructions. The theorem `Thrackle.eleven_vertex_nine_entries` combines these with row 0. Its proof takes a pattern satisfying the abstract crossing conditions as the input it excludes. [Odd-dumbbell replay](../ten-vertex-census-kernel/README.md)

Use Lean 4.35.0, the pinned author modules and the Mathlib and cut-parity dependencies used for `AllOddDumbbellCensus`. Put their output directories on `LEAN_PATH`. Run the following from this directory.

```sh
shasum -a 256 -c sources.sha256 || exit
export LEAN_PATH="$PWD:$LEAN_PATH"
for source in ElevenCompact0Part*.lean ElevenVertex0Compact.lean ElevenVertexInitial.lean ElevenVertexNine.lean; do
  lean --trust=0 -DwarningAsError=true -o "${source%.lean}.olean" "$source" || exit
done
```
