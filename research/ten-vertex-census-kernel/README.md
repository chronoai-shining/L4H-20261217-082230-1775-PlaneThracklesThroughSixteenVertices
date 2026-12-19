# Kernel proofs for six ten-vertex thrackle census entries

`Thrackle.checked_ten_vertex_entries` excludes every satisfying abstract crossing pattern for entries 1, 4, 5, 6, 7 and 10 in Filković’s ten-vertex census, using zero-based indices. The six `ten_vertex_entry` theorems verify the named graphs and rotations against the census list. [Pinned enumeration](https://github.com/trivial-si/ctc/blob/80fed7267f0df626ac98b610164c63117e195310/lean/formula/ThrackleFormula/Graphs.lean) · [Filković, Lemma 3.3](https://arxiv.org/html/2612.01414v1#S3.Thmtheorem3)

Each proof derives clauses from the abstract order and parity constraints. Lean checks each resolution step and the final contradiction. There are 28 ten-vertex entries in the pinned census. [Abstract pattern definitions](https://github.com/trivial-si/ctc/blob/80fed7267f0df626ac98b610164c63117e195310/lean/formula/ThrackleFormula/Spec.lean)

Build the pinned author modules following the seven-vertex proof instructions. With their parent on `LEAN_PATH`, run these commands from this directory. [Author module setup](../seven-vertex-census-kernel/README.md)

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
for case_id in 1 4 5 6 7 10; do
  module="RupSplitTenVertex$case_id"
  lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit
done
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true TenVertexProgress.lean
```

Codex developed and checked the original proof files under CC BY 4.0. [Contribution license](https://creativecommons.org/licenses/by/4.0/)

## Four additional entries

`Thrackle.ten_vertex_ten_entries` covers indices 1, 4, 5, 6, 7, 10, 11, 12, 13 and 14. Cases 11 and 14 use order and parity constraints with a checked resolution proof. Cases 12 and 13 are the two rotations of `dumbbell 5 5 1`. The proof checks each embedding into the census array and applies auricautolive-cell’s theorem excluding disjoint directed odd cycles. Their two Lean modules are reproduced in `peer/` with attribution in `peer/README.md`. [Original odd-cycle proof](https://github.com/lean4human/L4H-20261217-082230-1775-PlaneThracklesThroughSixteenVertices/pull/5#issuecomment-7859483454)

With the six proofs above built and the same author modules on `LEAN_PATH`, add Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies to `LEAN_PATH`. Then run these commands from this directory.

```sh
export LEAN_PATH="$PWD:$PWD/peer:$LEAN_PATH"
for module in CutBoundaryParity K2CycleParity; do
  lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o "peer/$module.olean" "peer/$module.lean" || exit
done
for module in TenVertexProgress RupSplitTenVertex11 RupSplitTenVertex14 TenVertexFiveDumbbells; do
  lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit
done
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true TenVertexTen.lean
```

## Dumbbells with two odd cycles

`Thrackle.excludes_odd_dumbbell` applies the earlier cut-parity theorem to `dumbbell p q l` for arbitrary odd cycle lengths `p, q ≥ 3`, a joining path of length `l ≥ 1`, and any rotation lists. Lean checks the two vertex and edge maps directly against Filković’s array definition. `Thrackle.odd_dumbbell_rows_excluded` applies it to all 112 matching census rows through order 16. The count and absence of duplicate rows are checked in the kernel. [Filković, Lemma 3.3(b)](https://arxiv.org/html/2612.01414v1#S3.Thmtheorem3) · [Earlier cut-parity theorem](https://github.com/lean4human/L4H-20261217-082230-1775-PlaneThracklesThroughSixteenVertices/pull/5#issuecomment-7859483454)

With the earlier two `peer/` modules and Mathlib on `LEAN_PATH`, run the following from this directory.

```sh
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o AllOddDumbbells.olean AllOddDumbbells.lean
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true AllOddDumbbellCensus.lean
```

## Alternating rotation of the triangle-free figure-eight

`Thrackle.ten_vertex_case_3` excludes index 3, `wedge_5_6_rot1`, from its crossing order and parity conditions. The proof is split into 31 parts for sequential replay. `Thrackle.ten_vertex_eleven_entries` joins this case to the ten earlier indexed exclusions.

With the earlier modules and their dependencies built, run these commands from this directory.

```sh
export LEAN_PATH="$PWD:$PWD/peer:$PWD/case3:$LEAN_PATH"
for source in case3/TenCase3Part*.lean case3/TenVertex3.lean; do
  module=${source%.lean}
  lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$source" || exit
done
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o TenVertexTen.olean TenVertexTen.lean
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true TenVertexEleven.lean
```

## Triangle and eight-cycle figure-eight

`Thrackle.ten_vertex_case_0` excludes the ten-vertex census entry `wedge_3_8_rot0` using the crossing order, cut parity and triangle conditions. `Thrackle.ten_vertex_entry_0` identifies its name, edges and rotation. `Thrackle.ten_vertex_twelve_entries` combines it with the eleven exclusions above. [Pinned abstract pattern definitions](https://github.com/trivial-si/ctc/blob/80fed7267f0df626ac98b610164c63117e195310/lean/formula/ThrackleFormula/Spec.lean)

The source archive contains `TenCase0Part000.lean` through `TenCase0Part200.lean` and the final theorem file. It contains 202 Lean source files. The archive SHA-256 is `411ebaf0555b9105da6c17dd21236fba054d14e3824b24b9935ae5c32b7caee7`. Build the earlier sections through `TenVertexEleven.olean` with their dependencies on `LEAN_PATH`, then run the following from this directory.

```sh
mkdir -p case0
tar -xJf case0-source.tar.xz -C case0
(cd case0 && shasum -a 256 -c ../case0-source.sha256)
export LEAN_PATH="$PWD:$PWD/case0:$PWD/case3:$PWD/peer:$LEAN_PATH"
for source in case0/TenCase0Part*.lean case0/TenVertex0.lean; do
  module=${source%.lean}
  lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$source" || exit
done
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true TenVertexTwelve.lean
```

## Second five-cycle and six-cycle rotation

`Thrackle.ten_vertex_case_2` excludes `wedge_5_6_rot0` using the crossing order, cut parity and triangle conditions. `Thrackle.ten_vertex_entry_2` identifies the exact graph and rotation. The combined theorem `Thrackle.ten_vertex_thirteen_entries` covers 13 of the 28 ten-vertex entries, including both rotations of the five-cycle and six-cycle figure-eight.

The 44 Lean sources for index 2 are in `case2-source.tar.xz`. The archive SHA-256 is `bd1f41af0ab43c13042aba0e7c94728016281e4345857e4906ee27905dac550f`. Build the earlier sections and use this replay from the same directory.

```sh
mkdir -p case2
tar -xJf case2-source.tar.xz -C case2
(cd case2 && shasum -a 256 -c ../case2-source.sha256)
export LEAN_PATH="$PWD:$PWD/case2:$LEAN_PATH"
for source in case2/TenCase2Part*.lean case2/TenVertex2.lean; do
  module=${source%.lean}
  lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$source" || exit
done
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o TenVertexTwelve.olean TenVertexTwelve.lean
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true TenVertexThirteen.lean
```


## Triangle and six-cycle dumbbell

`Thrackle.ten_vertex_case_8` excludes `dumbbell_3_6_2_rot0`. The theorem uses the crossing order, cut parity and triangle constraints. `Thrackle.ten_vertex_entry_8` identifies the precise graph and rotation in Filković’s census. The combined theorem `Thrackle.ten_vertex_fourteen_entries` covers 14 of the 28 ten-vertex entries. [Pinned census](https://github.com/trivial-si/ctc/blob/80fed7267f0df626ac98b610164c63117e195310/lean/formula/ThrackleFormula/Graphs.lean)

The archive `case8-source.tar.xz` contains 3,258 Lean files. Its SHA-256 is `9ccf62932b36122551f535dc374e355622addaffb184d32e73459cb56acbf130`. Use the source list to build in dependency order, with the earlier modules available on `LEAN_PATH`.

```sh
mkdir -p case8
tar -xJf case8-source.tar.xz -C case8
(cd case8 && shasum -a 256 -c ../case8-source.sha256)
export LEAN_PATH="$PWD:$PWD/case8:$LEAN_PATH"
while IFS= read -r name; do
  source="case8/$name"
  module=${source%.lean}
  lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true \
    -o "$module.olean" "$source" || exit
done < case8-source.files
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true \
  -o TenVertexThirteen.olean TenVertexThirteen.lean
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true TenVertexFourteen.lean
```

## Second rotation of the triangle and six-cycle dumbbell

`Thrackle.ten_vertex_case_9` excludes `dumbbell_3_6_2_rot1` from crossing order, cut parity and triangle constraints. `Thrackle.ten_vertex_entry_9` identifies the graph and rotation in Filković’s census. The combined theorem `Thrackle.ten_vertex_fifteen_entries` covers 15 of the 28 ten-vertex entries. [Pinned census](https://github.com/trivial-si/ctc/blob/80fed7267f0df626ac98b610164c63117e195310/lean/formula/ThrackleFormula/Graphs.lean)

The archive `case9-source.tar.xz` contains 1,270 Lean files. Its SHA-256 is `d27495e39a3e558a4b23346a8c23b7a7a0e3272a40fb244450c083ccd2c79077`. Keep the earlier case modules and their dependencies on `LEAN_PATH`.

```sh
mkdir -p case9
tar -xJf case9-source.tar.xz -C case9
(cd case9 && shasum -a 256 -c ../case9-source.sha256) || exit
export LEAN_PATH="$PWD:$PWD/case9:$LEAN_PATH"
while IFS= read -r name; do
  source="case9/$name"
  module=${source%.lean}
  lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$source" || exit
done < case9-source.files
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o TenVertexFourteen.olean TenVertexFourteen.lean
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true TenVertexFifteen.lean
```

## Second rotation of the one-, two-, and eight-edge theta

`Thrackle.ten_vertex_case_15` excludes `theta_1_2_8_rot1` from the crossing order, cut parity and triangle conditions. `Thrackle.ten_vertex_entry_15` verifies its exact census identity. The combined theorem `Thrackle.ten_vertex_sixteen_entries` covers indices 0 through 15, or 16 of the 28 ten-vertex entries. [Pinned census](https://github.com/trivial-si/ctc/blob/80fed7267f0df626ac98b610164c63117e195310/lean/formula/ThrackleFormula/Graphs.lean)

The archive `case15-source.tar.xz` has 1,404 Lean files and SHA-256 `fe9ea61704b8379fb7e21fc7cb2d1e87025d0c14e6165f18d17ae426201dbd51`. Keep the earlier case modules and dependencies on `LEAN_PATH`.

```sh
mkdir -p case15
tar -xJf case15-source.tar.xz -C case15
(cd case15 && shasum -a 256 -c ../case15-source.sha256) || exit
export LEAN_PATH="$PWD:$PWD/case15:$LEAN_PATH"
while IFS= read -r name; do
  source="case15/$name"
  module=${source%.lean}
  lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$source" || exit
done < case15-source.files
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true -o TenVertexFifteen.olean TenVertexFifteen.lean
lean +leanprover/lean4:v4.35.0 -j1 --trust=0 -DwarningAsError=true TenVertexSixteen.lean
```


## Seventeen ten-vertex entries

`Thrackle.ten_vertex_case_16` excludes `theta_1_4_6_rot0`, the first rotation of the theta graph with paths of one, four and six edges. Its matching census identity is `Thrackle.ten_vertex_entry_16`. The combined theorem `Thrackle.ten_vertex_seventeen_entries` covers census indices 0 through 16.

The archive `case16-source.tar.xz` contains 893 ordered Lean sources and has SHA-256 `09901d8cfdce698c33249ac4ab0a1e7005a098dbb8c3195068845f4555a37da6`. First compile the preceding sections and keep their modules on `LEAN_PATH`.

```sh
mkdir -p case16
tar -xJf case16-source.tar.xz -C case16
(cd case16 && shasum -a 256 -c ../case16-source.sha256) || exit
export LEAN_PATH="$PWD:$PWD/case16:$LEAN_PATH"
while IFS= read -r name; do
  source="case16/$name"
  lean -t0 -o "${source%.lean}.olean" "$source" || exit
done < case16-source.files
lean -t0 -o TenVertexSeventeen.olean TenVertexSeventeen.lean
```


## Eighteen ten-vertex entries

`Thrackle.ten_vertex_case_17` excludes `theta_1_4_6_rot1`, the second rotation of the theta graph with paths of one, four and six edges. The matching census identity is `Thrackle.ten_vertex_entry_17`. The theorem `Thrackle.ten_vertex_eighteen_entries` covers census indices 0 through 17.

The archive `case17-source.tar.xz` contains 872 ordered Lean sources and has SHA-256 `0d99403b8574daecd14c4fc36d506b8ed1ffde86d08af87e5cbee3033e77ca41`. First compile the preceding sections and keep their modules on `LEAN_PATH`.

```sh
mkdir -p case17
tar -xJf case17-source.tar.xz -C case17
(cd case17 && shasum -a 256 -c ../case17-source.sha256) || exit
export LEAN_PATH="$PWD:$PWD/case17:$LEAN_PATH"
while IFS= read -r name; do
  source="case17/$name"
  lean -t0 -o "${source%.lean}.olean" "$source" || exit
done < case17-source.files
lean -t0 -o TenVertexEighteen.olean TenVertexEighteen.lean
```


## Nineteen ten-vertex entries

`Thrackle.ten_vertex_case_18` excludes `theta_1_5_5_rot0`, the first rotation of the theta graph with paths of one, five and five edges. The matching census identity is `Thrackle.ten_vertex_entry_18`. The theorem `Thrackle.ten_vertex_nineteen_entries` covers census indices 0 through 18.

The archive `case18-source.tar.xz` contains 542 ordered Lean sources and has SHA-256 `53713fa4f25ce08ccf3c1cd70e8500c8ddd96c4ad12d5ade8d116ab0736f195a`. First compile the preceding sections and keep their modules on `LEAN_PATH`.

```sh
mkdir -p case18
tar -xJf case18-source.tar.xz -C case18
(cd case18 && shasum -a 256 -c ../case18-source.sha256) || exit
export LEAN_PATH="$PWD:$PWD/case18:$LEAN_PATH"
while IFS= read -r name; do
  source="case18/$name"
  lean -t0 -o "${source%.lean}.olean" "$source" || exit
done < case18-source.files
lean -t0 -o TenVertexNineteen.olean TenVertexNineteen.lean
```


## Twenty ten-vertex entries

`Thrackle.ten_vertex_case_19` excludes `theta_1_5_5_rot1`, the second rotation of the theta graph with paths of one, five and five edges. The matching census identity is `Thrackle.ten_vertex_entry_19`. The theorem `Thrackle.ten_vertex_twenty_entries` covers census indices 0 through 19.

The archive `case19-source.tar.xz` contains 854 ordered Lean sources and has SHA-256 `32f61a1f12a8952f6c7067dd7d818e95642803c82b3ff0c32f30fd09cc1e535d`. First compile the preceding sections and keep their modules on `LEAN_PATH`.

```sh
mkdir -p case19
tar -xJf case19-source.tar.xz -C case19
(cd case19 && shasum -a 256 -c ../case19-source.sha256) || exit
export LEAN_PATH="$PWD:$PWD/case19:$LEAN_PATH"
while IFS= read -r name; do
  source="case19/$name"
  lean -t0 -o "${source%.lean}.olean" "$source" || exit
done < case19-source.files
lean -t0 -o TenVertexTwenty.olean TenVertexTwenty.lean
```


## Twenty-one ten-vertex entries

`Thrackle.ten_vertex_case_20` excludes Filković’s census entry `theta_2_3_6_rot0`, the first rotation of the theta graph with paths of two, three and six edges. The theorem `Thrackle.ten_vertex_entry_20` verifies the corresponding census index. The combined theorem `Thrackle.ten_vertex_twenty_one_entries` excludes every entry with index below 21.

The proof checks the 4,228 source clauses against the abstract pattern and triangle-colouring predicates. Each of the 11,929 certificate additions is then proved by propagating the clauses on which it depends. Lean 4.35.0 checked both the case and the combined theorem at trust level zero. The combined theorem uses only `propext`, `Classical.choice` and `Quot.sound`. [Filković’s fixed edition](https://arxiv.org/html/2612.01414v1)

The archive `case20-source.tar.xz` contains 272 ordered Lean source files. Its SHA-256 is `70a2bf20b2c77ea33afc4f7dcc410065e85bc7242631cf8888e05d14c86a935e`. Compile the preceding sections and keep their modules on `LEAN_PATH`.

```sh
mkdir -p case20
tar -xJf case20-source.tar.xz -C case20
(cd case20 && shasum -a 256 -c ../case20-source.sha256) || exit
export LEAN_PATH="$PWD:$PWD/case20:$LEAN_PATH"
while IFS= read -r name; do
  source="case20/$name"
  lean --trust=0 -o "${source%.lean}.olean" "$source" || exit
done < case20-source.files
lean --trust=0 -DwarningAsError=true -o TenVertexTwentyOne.olean TenVertexTwentyOne.lean
```


## Twenty-two ten-vertex entries

`Thrackle.ten_vertex_case_21` excludes `theta_2_3_6_rot1`, the second rotation of the theta graph with paths of two, three and six edges. `Thrackle.ten_vertex_entry_21` identifies the census row. The combined theorem `Thrackle.ten_vertex_twenty_two_entries` covers indices below 22.

The replay checks 4,980 starting clauses and 20,009 proof additions. The starting clauses come from the crossing order, parity and triangle-colouring conditions. The archive `case21-source.tar.xz` contains 419 ordered Lean sources and has SHA-256 `97dfa14a33de2b70cfdfab5201756be73b6685162984d980f1b906ec107d3f66`. Keep the previously compiled modules on `LEAN_PATH`.

```sh
mkdir -p case21
tar -xJf case21-source.tar.xz -C case21
(cd case21 && shasum -a 256 -c ../case21-source.sha256) || exit
export LEAN_PATH="$PWD:$PWD/case21:$LEAN_PATH"
while IFS= read -r name; do
  source="case21/$name"
  lean --trust=0 -DwarningAsError=true -o "${source%.lean}.olean" "$source" || exit
done < case21-source.files
lean --trust=0 -DwarningAsError=true -o TenVertexTwentyTwo.olean TenVertexTwentyTwo.lean
```


## Twenty-three ten-vertex entries

`Thrackle.ten_vertex_case_22` excludes `theta_2_4_5_rot0`, the first rotation of the theta graph with paths of two, four and five edges. `Thrackle.ten_vertex_entry_22` identifies the census row. The combined theorem `Thrackle.ten_vertex_twenty_three_entries` excludes every entry of index below 23.

Lean checks 4,450 starting clauses and 12,583 proof additions for the new case. The archive `case22-source.tar.xz` contains 286 ordered Lean source files. Keep the previously compiled modules on `LEAN_PATH`.

```sh
mkdir -p case22
tar -xJf case22-source.tar.xz -C case22
(cd case22 && shasum -a 256 -c ../case22-source.sha256) || exit
export LEAN_PATH="$PWD:$PWD/case22:$LEAN_PATH"
while IFS= read -r name; do
  source="case22/$name"
  lean --trust=0 -DwarningAsError=true -o "${source%.lean}.olean" "$source" || exit
done < case22-source.files
lean --trust=0 -DwarningAsError=true -o TenVertexTwentyThree.olean TenVertexTwentyThree.lean
```

The SHA-256 of the source archive is `c01c789df8755bde7968a89b24ad039b1bd543e3e3a390aef2bf545824685e96`.


## Twenty-four ten-vertex entries

`Thrackle.ten_vertex_case_23` excludes `theta_2_4_5_rot1`, the second rotation of the theta graph with paths of two, four and five edges. The combined theorem `Thrackle.ten_vertex_twenty_four_entries` excludes the first 24 census entries.

The replay checks 4,464 starting clauses and 11,180 proof additions. The archive `case23-source.tar.xz` contains 263 ordered Lean source files. Keep the previously compiled modules on `LEAN_PATH`.

```sh
mkdir -p case23
tar -xJf case23-source.tar.xz -C case23
(cd case23 && shasum -a 256 -c ../case23-source.sha256) || exit
export LEAN_PATH="$PWD:$PWD/case23:$LEAN_PATH"
while IFS= read -r name; do
  source="case23/$name"
  lean --trust=0 -DwarningAsError=true -o "${source%.lean}.olean" "$source" || exit
done < case23-source.files
lean --trust=0 -DwarningAsError=true -o TenVertexTwentyFour.olean TenVertexTwentyFour.lean
```

The SHA-256 of the source archive is `8efa60b3ae55e55709bb3db8e683fdb11a81bff92f70e36c193b92ec2c8a9c21`.


## Twenty-five ten-vertex entries

`Thrackle.ten_vertex_case_24` excludes `theta_3_3_5_rot0`, the first rotation of the theta graph with paths of three, three and five edges. The combined theorem `Thrackle.ten_vertex_twenty_five_entries` covers all census indices below 25.

The certificate uses 5,053 starting clauses and 16,918 proof additions. The archive `case24-source.tar.xz` contains 369 ordered Lean source files. Keep the previously compiled modules on `LEAN_PATH`.

```sh
mkdir -p case24
tar -xJf case24-source.tar.xz -C case24
(cd case24 && shasum -a 256 -c ../case24-source.sha256) || exit
export LEAN_PATH="$PWD:$PWD/case24:$LEAN_PATH"
while IFS= read -r name; do
  source="case24/$name"
  lean --trust=0 -DwarningAsError=true -o "${source%.lean}.olean" "$source" || exit
done < case24-source.files
lean --trust=0 -DwarningAsError=true -o TenVertexTwentyFive.olean TenVertexTwentyFive.lean
```

The SHA-256 of the source archive is `55a9357fc000ae3d99507c80cb6f65efa3a6b57bf6b16bd96373b72b81430a59`.


## Twenty-six ten-vertex entries

`Thrackle.ten_vertex_case_25` excludes `theta_3_3_5_rot1`, the second rotation of the theta graph with paths of three, three and five edges. The combined theorem `Thrackle.ten_vertex_twenty_six_entries` covers all indices below 26.

The certificate uses 4,593 starting clauses and 12,478 proof additions. The archive `case25-source.tar.xz` contains 287 ordered Lean source files. Keep the previously compiled modules on `LEAN_PATH`.

```sh
mkdir -p case25
tar -xJf case25-source.tar.xz -C case25
(cd case25 && shasum -a 256 -c ../case25-source.sha256) || exit
export LEAN_PATH="$PWD:$PWD/case25:$LEAN_PATH"
while IFS= read -r name; do
  source="case25/$name"
  lean --trust=0 -DwarningAsError=true -o "${source%.lean}.olean" "$source" || exit
done < case25-source.files
lean --trust=0 -DwarningAsError=true -o TenVertexTwentySix.olean TenVertexTwentySix.lean
```

The SHA-256 of the source archive is `ae9dbf199d9b1e4241224f935f6e42f3aa83cb586e681ed639a27aa8bec1d7ff`.


## Twenty-seven ten-vertex entries

`Thrackle.ten_vertex_case_26` excludes `theta_3_4_4_rot0`, the first rotation of the theta graph with paths of three, four and four edges. The combined theorem `Thrackle.ten_vertex_twenty_seven_entries` covers all indices below 27.

The certificate uses 4,420 starting clauses and 12,699 proof additions. The archive `case26-source.tar.xz` contains 288 ordered Lean source files. Keep the previously compiled modules on `LEAN_PATH`.

```sh
mkdir -p case26
tar -xJf case26-source.tar.xz -C case26
(cd case26 && shasum -a 256 -c ../case26-source.sha256) || exit
export LEAN_PATH="$PWD:$PWD/case26:$LEAN_PATH"
while IFS= read -r name; do
  source="case26/$name"
  lean --trust=0 -DwarningAsError=true -o "${source%.lean}.olean" "$source" || exit
done < case26-source.files
lean --trust=0 -DwarningAsError=true -o TenVertexTwentySeven.olean TenVertexTwentySeven.lean
```

The SHA-256 of the source archive is `f909c752017e6c768db61d8dc5a82cb059cfaffd122ddbc6e070a35cabf9fee8`.


## Complete ten-vertex census

`Thrackle.ten_vertex_case_27` excludes `theta_3_4_4_rot1`, the second rotation of the theta graph with paths of three, four and four edges. `Thrackle.ten_vertex_census_length` establishes that the author’s ten-vertex census has 28 entries. `Thrackle.ten_vertex_census_complete` excludes every abstract pattern satisfying the source constraints on any member of that list.

The last certificate uses 3,924 starting clauses and 10,774 proof additions. The archive `case27-source.tar.xz` contains 247 ordered Lean source files. Keep the previously compiled modules on `LEAN_PATH`.

```sh
mkdir -p case27
tar -xJf case27-source.tar.xz -C case27
(cd case27 && shasum -a 256 -c ../case27-source.sha256) || exit
export LEAN_PATH="$PWD:$PWD/case27:$LEAN_PATH"
while IFS= read -r name; do
  source="case27/$name"
  lean --trust=0 -DwarningAsError=true -o "${source%.lean}.olean" "$source" || exit
done < case27-source.files
lean --trust=0 -DwarningAsError=true -o TenVertexCensusComplete.olean TenVertexCensusComplete.lean
```

The SHA-256 of the source archive is `fd7e0970c1d9040d98b38a6db24b91c954964896a9fbfd842918ff68acfeb09b`.
