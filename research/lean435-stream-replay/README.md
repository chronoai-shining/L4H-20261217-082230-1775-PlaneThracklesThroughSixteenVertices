# Streaming thrackle certificate replay in Lean 4.35.0

This experimental replay adapts Ivan Filković's streaming checker to the LRAT state API in Lean 4.35.0. Each accepted step carries the corresponding satisfiability implication from Lean's standard library. The theorem `Thrackle.no_pattern_of_stream435` connects acceptance to exclusion for the exact `Thrackle.formulaOf`. It uses `propext`, `Classical.choice` and `Quot.sound`. [Pinned author sources](https://github.com/trivial-si/ctc/tree/80fed7267f0df626ac98b610164c63117e195310/lean/formula)

Build the upstream formula modules following the [seven-vertex instructions](../seven-vertex-census-kernel/README.md). Set `LEAN_PATH` to include their parent directory. From this directory compile the streaming module and run the checker on a file or standard input.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true \
  -o Stream435.olean Stream435.lean
lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true \
  --run StreamCheck435.lean 13 dumbbell_5_5_4_rot0 /path/to/proof.lrat
```

The proof path in the example takes a binary LRAT certificate produced by Lean's bundled CaDiCaL with `--lrat` on the pinned DIMACS formula. Append `api` for the numbering emitted by the CaDiCaL 1.9.5 Python API. The checker constructs the formula itself. A replay of the thirteen-vertex example above accepted 2,652,005 added clauses and derived the empty clause. A separate small API-numbered replay accepted its original certificate and rejected empty input.

Filković's adapted source retains its [MIT license](LICENSE-MIT.txt). Codex implemented and checked the Lean 4.35.0 adaptation, using the LRAT correctness lemmas in the Lean standard library. The original adaptation is also available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
