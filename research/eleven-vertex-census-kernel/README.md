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


## The first rotation of the five-seven wedge

`Thrackle.eleven_vertex_case_2` excludes `wedge_5_7_rot0`, a figure-eight with cycles of lengths five and seven. The certificate uses 6,060 starting clauses from order and parity and 15,457 proof additions. `Thrackle.eleven_vertex_ten_entries` combines row 2 with the nine excluded rows listed above.

The archive contains 361 Lean sources. Keep the previously built modules on `LEAN_PATH`.

```sh
mkdir -p case2
tar -xJf case2-source.tar.xz -C case2
(cd case2 && shasum -a 256 -c ../case2-source.sha256) || exit
export LEAN_PATH="$PWD:$PWD/case2:$LEAN_PATH"
while IFS= read -r name; do
  source="case2/$name"
  lean --trust=0 -DwarningAsError=true -o "${source%.lean}.olean" "$source" || exit
done < case2-source.files
lean --trust=0 -DwarningAsError=true -o ElevenVertexTen.olean ElevenVertexTen.lean
```

The SHA-256 of the source archive is `e41200ac31cf7853dc001c82f12395a5801cee65e541c15d411bbc4c3a15eb02`.


## The second rotation of the one-two-nine theta graph

`Thrackle.eleven_vertex_case_21` excludes `theta_1_2_9_rot1`, a theta graph with paths of one, two and nine edges. The new proof uses 116 clauses from order and parity and 270 certificate additions. The first rotation admits a model for the order and parity conditions alone. `Thrackle.eleven_vertex_eleven_entries` adds row 21 to the ten rows already covered.

Keep the previously built modules on `LEAN_PATH`. Run the following from this directory.

```sh
shasum -a 256 -c case21-source.sha256 || exit
for source in ElevenCompact21Part*.lean ElevenVertex21Compact.lean ElevenVertexEleven.lean; do
  lean --trust=0 -DwarningAsError=true -o "${source%.lean}.olean" "$source" || exit
done
```


## The second rotations of the three-nine and six-six wedges

`Thrackle.eleven_vertex_case_1` excludes `wedge_3_9_rot1`. The certificate starts from 18,282 clauses drawn from crossing order, parity and triangle colouring, then replays 25,125 proof additions. A search using only order and signed cut constraints admits a model for this rotation.

`Thrackle.eleven_vertex_case_5` excludes `wedge_6_6_rot1` using 8,095 order and parity clauses and 20,358 proof additions. The theorem `Thrackle.eleven_vertex_thirteen_entries` adds both rows to the earlier exclusions.

The two archives contain 726 and 477 Lean source files. Keep the already built modules on `LEAN_PATH`. Run from this directory.

```sh
for case in 1 5; do
  mkdir -p "case$case"
  tar -xJf "case$case-source.tar.xz" -C "case$case"
  (cd "case$case" && shasum -a 256 -c "../case$case-source.sha256") || exit
  export LEAN_PATH="$PWD/case$case:$LEAN_PATH"
  while IFS= read -r name; do
    source="case$case/$name"
    lean --trust=0 -DwarningAsError=true -o "${source%.lean}.olean" "$source" || exit
  done < "case$case-source.files"
done
lean --trust=0 -DwarningAsError=true -o ElevenVertexThirteen.olean ElevenVertexThirteen.lean
```

The case 1 archive has SHA-256 `f824b1b7d01923f175b9208780736db29d59e7919953c2d26ad2ac08b1bfd976`. The case 5 archive has SHA-256 `5bbd15e4bd3ea2fcb6128a6f34eecece8a4a8d23040cc0dad02a7ef7ca69dd7a`.
