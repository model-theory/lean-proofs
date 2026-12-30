# Lean proofs of results in model theory

Proofs in [Lean 4](https://lean-lang.org/) of results from public papers of the project [Open problems in model theory](https://model-theory.github.io/). The project is by three people: Yawara Ishida, Kota Takeuchi and Ryosuke Mizuno.

Every entry has a folder, whose name is the number of the problem in this project. In each of them `Challenge.lean` states the results, with all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), and `Solution.lean` proves them. So to know what is proved it is enough to read the short first file, with the definitions of Mathlib that it uses. The program `lake comparator`, which belongs to Lean, checks that the second file proves exactly these statements. `README.md` names the paper, describes the results and the proof, and says how both are related to the paper. `formalization.yaml` names the sources and gives an account of the work with AI and of what has been checked.

<!-- the table is made from the files formalization.yaml -->

| Problem | Result | Statements |
|---|---|---|

<!-- end of the table -->

## The files

The root of the repository is a Lean project, for Lean 4.37.0. `Formalized/` contains the proofs, with one folder for each problem; `Formalized/Common/` has the general parts.

## How the proofs were made

AI agents have written the proofs, the statement files and the explanations. Lean has checked the proofs. Other AI agents have compared the theorems and the definitions with the papers and with the literature, and no human expert has checked this. The papers say of themselves that AI agents found their results and proofs, that no human expert has checked them, and that no priority is claimed. Each `formalization.yaml` has the details.

What Lean proves follows from ZFC and the existence of $n$ inaccessible cardinals, where $n$ depends on the proof; see L. Bresolin and M. Mamino, *Reflections on Trusting Lean*, [arXiv:2610.30433v1](https://arxiv.org/abs/2610.30433v1). Lean does not check whether ZFC alone is enough.

## Licence

The files are under the [Apache License 2.0](LICENSE). The libraries that Lake downloads are not part of this repository, and its licence does not extend to them.
