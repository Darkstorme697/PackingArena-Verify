# Lean statements and proofs

A Lean proof is checked by a program, not by a person. What a person must still
trust is the statement: this folder makes it, for every case of the site, from one
definition.

## The definition

`Definitions.lean` says what a packing is: n copies of a shape, moved by isometries
of the plane, that do not overlap and stay inside a container. `Square`, `Circle`
and `Packing` are copied word for word from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
(Google DeepMind, Apache License 2.0). The other shapes were added on the same model,
in the units of [FORMAT.md](../FORMAT.md) § 1. The shapes are open (without their
border), so pieces may touch.

`Checks.lean` proves facts that a wrong definition would break: each of the nine
shapes grows with its size, keeps its form, is bounded, and is empty for a size of 0;
the vertices of a regular polygon are at the distance of its side; packing open shapes
is the same as packing closed ones whose interiors do not meet.

## The statements

```sh
python -m packing_verify.lean squinsqu 5 optimal
python -m packing_verify.lean squinsqu 11 lower_bound --value 3.8
```

This writes a whole file: the definitions, then one theorem to prove.

| kind          | what the theorem says                                                      |
|---------------|----------------------------------------------------------------------------|
| `arrangement` | n pieces fit in a container of this size                                   |
| `lower_bound` | no container smaller than this holds n pieces                              |
| `optimal`     | both: this is the smallest size                                            |

A value known by its first digits only, such as `5.301+`, gives an `arrangement` for
5.302, and no other statement.

`tools/check_lean_statements.py` has Lean read the statements of every record and
compares what Lean understood with the data.

## A proof

Replace `sorry` by the proof, and leave the definitions and the name of the theorem as
they are. Lemmas may be added before the theorem, and imports of Mathlib at the top.
`tests/lean/squinsqu_4_optimal.lean` is a short example.

```sh
python tools/judge_lean.py squinsqu 4 optimal my_proof.lean
```

The verdict is the one of `lake comparator`, which comes with Lean for this use. The
proof is compiled in a sandbox, then accepted only if it proves this statement, uses
no axiom but `propext`, `Quot.sound` and `Classical.choice` (so no `sorry` and no
`native_decide`), and is accepted by the kernel of Lean and by the other checkers that
come with it. Linux and `bubblewrap` are needed. With `--mathlib PROJECT`, Mathlib is
taken from a built copy of this folder, kept outside your home folder, which the
sandbox hides.
