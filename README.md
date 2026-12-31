# Lean proofs of results in model theory

Proofs in [Lean 4](https://lean-lang.org/) of results from public papers of the project [Open problems in model theory](https://model-theory.github.io/). When a paper becomes public, its entry is added here. The project is by three people: [Yawara Ishida](https://yawara.github.io/), [Kota Takeuchi](https://sites.google.com/site/kota3takeuchi/) and Ryosuke Mizuno.

Every entry has a folder, whose name is the number of the problem in this project. In each of them `Challenge.lean` states the results, with all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), and `Solution.lean` proves them. So to know what is proved it is enough to read the short first file, with the definitions of Mathlib that it uses. The program `lake comparator`, which belongs to Lean, checks that the second file proves exactly these statements. `README.md` names the paper, describes the results and the proof, and says how both are related to the paper and to the results of others. `formalization.yaml` names the sources and gives an account of the work with AI and of what has been checked.

**The results are those of the papers, but the proofs in Lean differ from the proofs in the papers.** Every entry says at its beginning how far they differ, and lists the places in the section *Where the proof leaves the paper*. If a statement in Lean is not exactly that of the paper, the entry says this as well. An entry contains the main results of its paper, but not always all theorems; it says which ones are missing.

<!-- the table is made from the files formalization.yaml -->

| Problem | Result | Statements |
|---|---|---|
| [P0038](P0038) | Noncommutative groups with a homogeneous pregeometry | [Challenge.lean](P0038/Challenge.lean) |
| [P0091](P0091) | Simplicity and order properties in NTP₂ theories | [Challenge.lean](P0091/Challenge.lean) |
| [P0095](P0095) | Minimal fields are algebraically closed | [Challenge.lean](P0095/Challenge.lean) |
| [P0102](P0102) | The model companion of globally valued fields | [Challenge.lean](P0102/Challenge.lean) |
| [P0128](P0128) | Finitely axiomatizable ω-categorical supersimple theories from alternating forms | [Challenge.lean](P0128/Challenge.lean) |

<!-- end of the table -->

## The files

The root of the repository is a Lean project, for Lean 4.37.0. `Formalized/` contains the proofs, with one folder for each problem; `Formalized/Common/` has the general parts, and `Formalized/Vendor/` has files that were copied from other projects, with their licences. `PaperLib/` has 55 files of the library [PaperLib](https://github.com/google-deepmind/formal-papers) (commit `a83cc06f`) without changes: those that the proofs need, because the whole library has more than 40,000 files. The workflow in `.github/`, which is started by hand, runs the mechanical check of the registry [Palomar](https://palomar-registry.org/) for one entry.

## How to check the proofs

[Install Lean](https://lean-lang.org/install/). Then get the compiled files of Mathlib:

```bash
git clone https://github.com/model-theory/lean-proofs
cd lean-proofs
lake exe mathlib/cache get
```

The following command builds one proof, here that of P0102. The parts of the other libraries that it needs are compiled from their sources.

```bash
lake build P0102.Solution
```

To check that the proof proves the statements in `Challenge.lean`, without other axioms than the three standard ones of Lean:

```bash
lake comparator --config=P0102/comparator.json
```

This program belongs to Lean. It builds both files in a sandbox, compares the statements and all definitions below them, and lets Lean's kernel check the proof from nothing, with all parts of Mathlib that it uses. It needs Linux and the program [bubblewrap](https://github.com/containers/bubblewrap). With the option `--paranoid` it also uses other, independent kernels.

On some systems, for example Ubuntu 24.04, the command stops with `bwrap: setting up uid map: Permission denied`, because programs of ordinary users may not set up such a sandbox there. The option `--inadvisably-no-sandbox` leaves the sandbox out; the result then assumes that the files of this repository and its libraries do not try to deceive the program. `lake comparator --help` lists what the check assumes. For the strictest form use a fresh copy and leave out `lake build`.

The libraries and the compiled files of Mathlib need at least 10 GB of disk space. After that, with 4 processors, the proof of P0102 was built in about 5 minutes, that of P0095 in about 4 minutes, that of P0038 in about 1 minute, and those of P0091 and P0128 in less than 1 minute each. The comparison, with the other kernels, took about 4 minutes for P0102, 3 minutes for P0095 and at most about 1 minute for each of the other three, and up to 5 GB of memory.

## How the proofs were made

AI agents have written the proofs, the statement files and the explanations, except for the files in `Formalized/Vendor/` and `PaperLib/` and for parts of one other file, which come from other projects (see [Licence](#licence)). Lean has checked the proofs. Other AI agents have compared the theorems and the definitions with the papers and with the literature, and no human expert has checked this. The papers say of themselves that AI agents found their results and proofs, and that no human expert has checked them. Each `formalization.yaml` has the details.

What Lean proves follows from ZFC and the existence of $n$ inaccessible cardinals, where $n$ depends on the proof; see L. Bresolin and M. Mamino, *Reflections on Trusting Lean*, [arXiv:2610.30433v1](https://arxiv.org/abs/2610.30433v1). Lean does not check whether ZFC alone is enough.

## Licence

The files are under the [Apache License 2.0](LICENSE), except for those in `Formalized/Vendor/ClareLabMath/`: they come from the project [math](https://github.com/clareLab/math) of clareLab and are under the [MIT licence](Formalized/Vendor/ClareLabMath/LICENSE). The other files in `Formalized/Vendor/` come from the projects TauCeti, PaperLib and [ntp2-resilience](https://github.com/archernikov/ntp2-resilience) (by A. Chernikov), which are under the Apache License 2.0; each folder there has a copy of the licence. `Formalized/Common/ModelCompanion.lean` contains parts of the project [compact-lascar](https://github.com/archernikov/compact-lascar) by A. Chernikov, under the same licence and with changes; the file says which. The files in `PaperLib/` come from PaperLib as well, and [its licence](PaperLib/LICENSE) stands beside them. The definition of a minimal structure in the statement file of P0095 and in `Formalized/P0095/DefTools.lean` is that of PaperLib, and the definition of the language of groups in the statement files of P0038 and P0128 is that of TauCeti. The libraries that Lake downloads are not part of this repository, and its licence does not extend to them.
