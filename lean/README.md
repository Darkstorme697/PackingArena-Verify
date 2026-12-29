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

`Checks.lean` proves facts that a wrong definition would break: each of the fourteen
shapes grows with its size, keeps its form, is bounded, and is empty for a size of 0;
the vertices of a regular polygon are at the distance of its side; packing open shapes
is the same as packing closed ones whose interiors do not meet.

Two containers have a free shape, any ellipse and any triangle, and a value for a size: the
product of the half axes, or the area. A claim about them is that one of them with this value
holds the pieces: `∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = s ∧ Nonempty (Packing 2 (Circle 1) (Ellipse a b))`.

## The statements

```sh
python -m packing_verify.lean squinsqu 5 optimal
python -m packing_verify.lean squinsqu 11 lower_bound --value 3.8
```

This writes a whole file: the definitions that the case needs, word for word, then one
theorem to prove. A certificate holds for this file only, so a shape added to
`Definitions.lean` for other cases changes nothing for it. In that file, each definition has
its comment, no blank line inside, and one before the next. Anything else, such as a notation,
an instance or an import, goes before the namespace: it is a part of every statement, and
changing it there means that every proof must be certified again.

| kind          | what the theorem says                                                      |
|---------------|----------------------------------------------------------------------------|
| `arrangement` | n pieces fit in a container of this size                                   |
| `lower_bound` | no container smaller than this holds n pieces                              |
| `optimal`     | both: this is the smallest size                                            |

A case whose pieces fill the container (`fills` in its record) needs no proof: `lower_bound` and
`optimal` are refused for it.

A value without coordinates, known by its first digits only, such as `5.301+`, gives an `arrangement` for
5.302, and no other statement.

`tools/check_lean_statements.py` has Lean read statements of every family, with every form of value that the
records have, and compares what Lean understood with the data.

## A proof

Replace `sorry` by the proof, and leave the definitions and the name of the theorem as
they are. Lemmas may be added before the theorem, and imports of Mathlib at the top: the
modules that the proof uses, since `import Mathlib` is refused (the judge cannot build
what is missing from its copy).
`tests/lean/squinsqu_4_optimal.lean` is a short example.

The verdict is the one of `lake comparator`, which comes with Lean for this use. The
proof is compiled in a sandbox, then accepted only if it proves this statement, uses
no axiom but `propext`, `Quot.sound` and `Classical.choice` (so no `sorry` and no
`native_decide`), and is accepted by the kernel of Lean and by the other checkers that
come with it.

## A certificate

GitHub can run this check in your own public repository, for free, and sign the
verdict. You then send the certificate to the site, which only has to check the
signature. Put the proof in a public repository of your personal account (that of an
organization gets no certificate), with this file as `.github/workflows/packing-arena.yml`:

```yaml
name: packing arena
on: workflow_dispatch
jobs:
  certify:
    permissions:
      contents: read
      id-token: write
      attestations: write
    uses: Darkstorme697/PackingArena-Verify/.github/workflows/certify.yml@main
    with:
      family: squinsqu
      n: 4
      kind: optimal          # or lower_bound, with a line such as bound: "15/2"
      proof: Proof.lean      # its path in your repository
```

Then: Actions → packing arena → Run workflow. When the proof is accepted, the page of
the run has a file `squinsqu-4-optimal.certificate.json`: submit it on the site. The credit
goes to the GitHub account that owns the repository.

Comments are taken out before the check, and do not count in the size of the proof.

Signatures are written in the public log of [Sigstore](https://www.sigstore.dev), with
the name of your repository. Nothing can be erased from it.

**What it is worth.** GitHub gives each run an identity that it cannot choose, and
Sigstore signs for this identity. A certificate is accepted only if

* it was signed by a run of `certify.yml` of this repository, at its branch `main`:
  this file decides what is judged, and the repository that calls it cannot change it;
* the run was on a machine of GitHub, for a public repository. The repositories of
  organizations are refused (the run fails, and GitHub is asked again who the owner
  is when the certificate is received): an organization can replace these machines by its own;
* it names the case, the value, the statement and the proof: file, commit and hash.

The judge runs in a sandbox, as a user of its own without any right
(`tools/setup_judge.sh`). One must trust Lean, GitHub
and Sigstore. The proof is public: anyone can judge it again.

```sh
pip install --require-hashes -r requirements-certificates.txt
python tools/check_certificates.py data/certificates
```

With `--owners`, GitHub is also asked again who owns each repository.

## On your machine

```sh
python tools/judge_lean.py squinsqu 4 optimal my_proof.lean
```

Linux and `bubblewrap` are needed. With `--mathlib PROJECT`, Mathlib is taken from a
built copy of this folder, kept outside your home folder, which the sandbox hides. For a
proof by someone else, use a user who has no access to Docker.
