# Lean proofs of results in model theory

Proofs in [Lean 4](https://lean-lang.org/) that were made in the project [Open problems in model theory](https://model-theory.github.io/). The project is by three people: [Yawara Ishida](https://yawara.github.io/), [Kota Takeuchi](https://sites.google.com/site/kota3takeuchi/) and Ryosuke Mizuno. There are two kinds of entries, each with a table below:

* **Results of the project**, from its public papers and notes. When a paper becomes public, its entry is added here. P0010 is Castle and Hasson's theorem; the entry contains another proof.
* **Theorems of others** that answer questions on the project's list of open problems. These theorems are due to the authors who are named in the table. Only the formal proofs were made in the project.

Every entry has a folder, whose name is the number of the problem in this project; a letter after the number marks a second entry on the same paper. In each of them `Challenge.lean` states the results, with all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), and `Solution.lean` proves them. So to know what is proved it is enough to read the short first file, with the definitions of Mathlib that it uses. The program `lake comparator`, which belongs to Lean, checks that the second file proves exactly these statements. `README.md` names the paper, describes the results and the proof, and says how both are related to the paper and to the results of others. `formalization.yaml` names the sources and gives an account of the work with AI and of what has been checked.

**The results are those of the papers, but most of the proofs in Lean differ from the proofs in the papers.** Every entry says at its beginning whether they differ and how far, and lists the places in the section *Where the proof leaves the paper*. If a statement in Lean is not exactly that of the paper, the entry says this as well. An entry contains the main results of its paper, but not always all theorems; it says which ones are missing.

P0082, P0093, P0094 and P0096 share four geometric results, all proved in Lean. The [statement file for P0096](P0096/Challenge.lean) includes the forms used here of [uniform pluricanonical maps and fibered powers](P0096/README.md#pluricanonical-maps-and-fibered-powers-in-lean), [additivity](P0096/README.md#additivity-in-lean) and [geometric Lang](P0096/README.md#geometric-lang-in-lean).

<!-- the table is made from the files formalization.yaml -->

### Results of the project

| Problem | Result | Statements |
|---|---|---|
| [P0010](P0010) | Castle and Hasson's theorem, conjectured by Peterzil: another proof | [Challenge.lean](P0010/Challenge.lean) |
| [P0021](P0021) | Zilber's trichotomy for structures interpretable in algebraically closed valued fields | [Challenge.lean](P0021/Challenge.lean) |
| [P0025](P0025) | The theory ∀E₁(ℕ) has no nonstandard computable model | [Challenge.lean](P0025/Challenge.lean) |
| [P0026](P0026) | Disjunctive correctness for sentences without closed terms implies the consistency of Peano arithmetic | [Challenge.lean](P0026/Challenge.lean) |
| [P0027](P0027) | An uncountable model of Peano arithmetic without minimal cofinal extensions | [Challenge.lean](P0027/Challenge.lean) |
| [P0028](P0028) | Lofty models of Peano arithmetic without recursively saturated simple extensions | [Challenge.lean](P0028/Challenge.lean) |
| [P0030](P0030) | Scott's problem and the continuum hypothesis | [Challenge.lean](P0030/Challenge.lean) |
| [P0031](P0031) | Countable recursively saturated models of Peano arithmetic are determined by their automorphism groups | [Challenge.lean](P0031/Challenge.lean) |
| [P0032](P0032) | The small index property for recursively saturated models of Peano arithmetic | [Challenge.lean](P0032/Challenge.lean) |
| [P0038](P0038) | Noncommutative groups with a homogeneous pregeometry | [Challenge.lean](P0038/Challenge.lean) |
| [P0041](P0041) | A simple 1-based theory that does not eliminate hyperimaginaries | [Challenge.lean](P0041/Challenge.lean) |
| [P0041b](P0041b) | A simple theory in which forking and thorn-forking are different | [Challenge.lean](P0041b/Challenge.lean) |
| [P0042](P0042) | A simple theory without dependent dividing | [Challenge.lean](P0042/Challenge.lean) |
| [P0045](P0045) | Invariant types with the same Morley sequences need not be compatible in NTP₂ theories | [Challenge.lean](P0045/Challenge.lean) |
| [P0046](P0046) | A characterization of NTP₂ theories by singular local character | [Challenge.lean](P0046/Challenge.lean) |
| [P0047](P0047) | The chain condition for uniformly definable subgroups in NTP₂ theories does not need normality | [Challenge.lean](P0047/Challenge.lean) |
| [P0050](P0050) | A dp-minimal theory without a linear bound on the number of types | [Challenge.lean](P0050/Challenge.lean) |
| [P0052](P0052) | VC-minimal theories have low VC-density | [Challenge.lean](P0052/Challenge.lean) |
| [P0055](P0055) | A definably amenable NIP group that is not an extension of an fsg group by a dfg group | [Challenge.lean](P0055/Challenge.lean) |
| [P0058](P0058) | A simple theory without stable Kim-forking over models | [Challenge.lean](P0058/Challenge.lean) |
| [P0059](P0059) | A rosy NSOP₁ theory that is not simple | [Challenge.lean](P0059/Challenge.lean) |
| [P0060](P0060) | Kim-stabilizers of Lascar strong types are type-definable | [Challenge.lean](P0060/Challenge.lean) |
| [P0066](P0066) | Torsion-free abelian groups definable in o-minimal structures need not split | [Challenge.lean](P0066/Challenge.lean) |
| [P0069](P0069) | Integrals of definable functions need not be definable in any o-minimal structure | [Challenge.lean](P0069/Challenge.lean) |
| [P0076](P0076) | Dense cyclic orders are not weakly VC-minimal | [Challenge.lean](P0076/Challenge.lean) |
| [P0077](P0077) | A convexly orderable theory that is not a reduct of a VC-minimal theory | [Challenge.lean](P0077/Challenge.lean) |
| [P0079](P0079) | An unstable theory whose generic automorphisms are axiomatizable | [Challenge.lean](P0079/Challenge.lean) |
| [P0080](P0080) | Topological dimension is a dimension function in d-minimal expansions of ordered groups | [Challenge.lean](P0080/Challenge.lean) |
| [P0081](P0081) | The Kₖ-free EPPA numbers of graphs are superexponential but not doubly exponential | [Challenge.lean](P0081/Challenge.lean) |
| [P0083](P0083) | Short limit models can be isomorphic without tameness | [Challenge.lean](P0083/Challenge.lean) |
| [P0086](P0086) | A tame valued field is NTP₂ if and only if its residue field is | [Challenge.lean](P0086/Challenge.lean) |
| [P0087](P0087) | Elimination down to additive formulas in Hahn fields over finite fields | [Challenge.lean](P0087/Challenge.lean) |
| [P0088](P0088) | One rational function defines all henselian valuation rings with a given finite residue field | [Challenge.lean](P0088/Challenge.lean) |
| [P0089](P0089) | Two existential quantifiers, but not one, define henselian valuation rings with pseudo-algebraically closed residue field | [Challenge.lean](P0089/Challenge.lean) |
| [P0091](P0091) | Simplicity and order properties in NTP₂ theories | [Challenge.lean](P0091/Challenge.lean) |
| [P0092](P0092) | The order types of nonstandard models of Peano arithmetic depend on the theory | [Challenge.lean](P0092/Challenge.lean) |
| [P0095](P0095) | Minimal fields are algebraically closed | [Challenge.lean](P0095/Challenge.lean) |
| [P0096](P0096) | Strictly n-dependent fields | [Challenge.lean](P0096/Challenge.lean) |
| [P0102](P0102) | The model companion of globally valued fields | [Challenge.lean](P0102/Challenge.lean) |
| [P0103](P0103) | Uniform local character over finite sets in NTP₂ theories | [Challenge.lean](P0103/Challenge.lean) |
| [P0109](P0109) | Finite central extensions of o-minimal groups are definable | [Challenge.lean](P0109/Challenge.lean) |
| [P0110](P0110) | A countably categorical supersimple theory without stable forking | [Challenge.lean](P0110/Challenge.lean) |
| [P0111](P0111) | A countably categorical simple theory that is not low | [Challenge.lean](P0111/Challenge.lean) |
| [P0112](P0112) | A dichotomy for Morley sequences in supersimple theories | [Challenge.lean](P0112/Challenge.lean) |
| [P0112b](P0112b) | Kim's pseudolinearity conjecture for simple theories | [Challenge.lean](P0112b/Challenge.lean) |
| [P0117](P0117) | Every foliation on a surface without rational first integrals supports a strongly minimal vector field | [Challenge.lean](P0117/Challenge.lean) |
| [P0128](P0128) | Finitely axiomatizable ω-categorical supersimple theories from alternating forms | [Challenge.lean](P0128/Challenge.lean) |
| [P0140](P0140) | Randomly generically stable Keisler measures are generically stable | [Challenge.lean](P0140/Challenge.lean) |
| [P0144](P0144) | Real-valued functions with a tree of height O(2^k) have a ladder of length k | [Challenge.lean](P0144/Challenge.lean) |
| [P0153](P0153) | Monadically dependent classes have few types over finite sets | [Challenge.lean](P0153/Challenge.lean) |
| [P0158](P0158) | Dp-minimal theories have VC-density one | [Challenge.lean](P0158/Challenge.lean) |
| [P0160](P0160) | Stability of existentially closed globally valued fields | [Challenge.lean](P0160/Challenge.lean) |

### Theorems of others

| Problem | Result | Authors of the theorem | Statements |
|---|---|---|---|
| [P0009](P0009) | NSOP₃ theories are NSOP₂ | A. Chernikov | [Challenge.lean](P0009/Challenge.lean) |
| [P0017](P0017) | Quasi-isometry of finitely generated groups is a universal K_σ equivalence relation | M. Lupini | [Challenge.lean](P0017/Challenge.lean) |
| [P0029](P0029) | Recursively saturated models of Peano arithmetic without full satisfaction classes | S. T. Smith | [Challenge.lean](P0029/Challenge.lean) |
| [P0033](P0033) | An expansion of the standard model of arithmetic without conservative extensions | A. Enayat; S. Shelah | [Challenge.lean](P0033/Challenge.lean) |
| [P0034](P0034) | Fixed points of automorphisms of arithmetically saturated models of Peano arithmetic | A. Enayat | [Challenge.lean](P0034/Challenge.lean) |
| [P0036](P0036) | A stable theory of finite rank without the canonical base property | M. Loesch and D. Palacín; E. Hrushovski, D. Palacín and A. Pillay | [Challenge.lean](P0036/Challenge.lean) |
| [P0037](P0037) | Stable fields of finite generic weight | G. Conant, J. Freitag, C. Terry, J. Ye, C.-M. Tran and E. Walsberg | [Challenge.lean](P0037/Challenge.lean) |
| [P0044](P0044) | Resilience is preserved under reducts | A. Chernikov | [Challenge.lean](P0044/Challenge.lean) |
| [P0048](P0048) | Pseudo real closed fields: the theory is NTP₂ if and only if the field is bounded | S. Montenegro | [Challenge.lean](P0048/Challenge.lean) |
| [P0049](P0049) | Adler's conjecture on two-cardinal type-counting functions | A. Chernikov and C. Jiang | [Challenge.lean](P0049/Challenge.lean) |
| [P0054](P0054) | Morley products of generically stable types are generically stable | G. Conant, K. Gannon and J. E. Hanson | [Challenge.lean](P0054/Challenge.lean) |
| [P0056](P0056) | Ramsey numbers and the Erdős–Hajnal property in NIP structures | S. Hanneke and A. Shaeiri; T. Nguyen, A. Scott and P. Seymour | [Challenge.lean](P0056/Challenge.lean) |
| [P0057](P0057) | The Ellis group of a definably amenable NIP group | A. Chernikov and P. Simon | [Challenge.lean](P0057/Challenge.lean) |
| [P0062](P0062) | An NSOP₁ theory without the existence axiom | S. Mutchnik | [Challenge.lean](P0062/Challenge.lean) |
| [P0063](P0063) | Existence for Kim-forking in NSOP₁ theories | B. Kim, J. Kim and H. Lee | [Challenge.lean](P0063/Challenge.lean) |
| [P0068](P0068) | Normal generators of perfect groups definable in o-minimal structures | A. Conversano | [Challenge.lean](P0068/Challenge.lean) |
| [P0070](P0070) | C-minimal fields have the exchange property | W. Johnson | [Challenge.lean](P0070/Challenge.lean) |
| [P0071](P0071) | A C-minimal group that is not abelian-by-finite | P. Simonetta | [Challenge.lean](P0071/Challenge.lean) |
| [P0082](P0082) | A NIP field without a nontrivial henselian valuation | G. Conant, J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye | [Challenge.lean](P0082/Challenge.lean) |
| [P0093](P0093) | A stable field that is not separably closed | G. Conant, J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye | [Challenge.lean](P0093/Challenge.lean) |
| [P0094](P0094) | A simple field that is not pseudo-algebraically closed | G. Conant, J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye | [Challenge.lean](P0094/Challenge.lean) |
| [P0105](P0105) | Tarski's problem for the free group factors | OpenAI | [Challenge.lean](P0105/Challenge.lean) |
| [P0107](P0107) | A negative answer to the Hjorth–Kechris problem | X. Peng; A. B. Palabıyık | [Challenge.lean](P0107/Challenge.lean) |
| [P0118](P0118) | Order-invariant first-order logic collapses on graphs of bounded degree | H. Y.-S. Hwang | [Challenge.lean](P0118/Challenge.lean) |
| [P0120](P0120) | Simple homogeneous structures are supersimple of finite rank | J. Baldwin, J. Freitag and S. Mutchnik | [Challenge.lean](P0120/Challenge.lean) |
| [P0147](P0147) | Proper sample compression schemes need exponential size | S. Hanneke and A. Shaeiri | [Challenge.lean](P0147/Challenge.lean) |
| [P0149](P0149) | Single-subspace localized packing at VC₂ dimension one | G. Jagiella | [Challenge.lean](P0149/Challenge.lean) |
| [P0151](P0151) | Defining multiplication from addition and primality | S. Z. Fazekas and F. Manea | [Challenge.lean](P0151/Challenge.lean) |
| [P0154](P0154) | Projective clone homomorphisms and countable binary tests | M. Okuno | [Challenge.lean](P0154/Challenge.lean) |

<!-- end of the table -->

## The files

The root of the repository is a Lean project, for Lean 4.37.0. `Formalized/` contains the proofs, with one folder for each problem; `Formalized/Common/` has the general parts, and `Formalized/Vendor/` has files that were copied from other projects, with their licences. `PaperLib/` has some files of the library [PaperLib](https://github.com/google-deepmind/formal-papers) (commit `a83cc06f`) without changes: only those that the proofs need, because the whole library has more than 40,000 files. The workflow in `.github/`, which is started by hand, runs the mechanical check of the registry [Palomar](https://palomar-registry.org/) for one entry.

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

The libraries and the compiled files of Mathlib need at least 10 GB of disk space. After that, with 4 processors, most of the proofs are built in less than 5 minutes each. Examples of longer builds include those of P0066 (half an hour), P0117 (17 minutes) and P0069 (12 minutes), and for the entries on Peano arithmetic (P0027 to P0032 and P0034) the library [Foundation](https://github.com/FormalizedFormalLogic/Foundation) is compiled as well. For entries other than the four field constructions above, comparisons with the other kernels have taken up to about 15 minutes more and used up to 8 GB of memory, or up to 18 GB for the entries on Peano arithmetic. These figures exclude the proofs of geometric Lang and additivity.

## How the proofs were made

AI agents have written the proofs, the statement files and the explanations, except for the files in `Formalized/Vendor/` and `PaperLib/` and for parts of the files listed below, which come from other projects (see [Licence](#licence)). Lean has checked the proofs. Other AI agents have compared the theorems and the definitions with the papers and with the literature, and no human expert has checked this. The papers of the project say of themselves that AI agents found their results and proofs, and that no human expert has checked them. Each `formalization.yaml` has the details.

Lean is based on a type theory, not on ZFC. A statement of second-order arithmetic can be proved in this theory if and only if it follows from ZFC and the existence of some finite number of inaccessible cardinals ([Bresolin and Mamino](https://arxiv.org/abs/2610.30433)). The same is expected of other ordinary statements of mathematics, but it has not been proved in general. So a proof of a theorem in Lean does not show that the theorem can be proved in ZFC alone. This is not just a theoretical possibility: the consistency of ZFC can be proved in Lean, but not in ZFC itself (if ZFC is consistent).

## Licence

The files are under the [Apache License 2.0](LICENSE), with two exceptions. The definition `PrimeRun` in [Cluster.lean](Formalized/P0151/Cluster.lean) adapts `Run` in [UnaryDense.lean](https://hexagonmath.org/api/v1/works/2612.13159v1/source?path=anc%2FSkolem%2FUnaryDense.lean), copyright S. Z. Fazekas and F. Manea, under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). It specializes the predicate to primality and names the fields of the structure.

The files in `Formalized/Vendor/ClareLabMath/` come from the project [math](https://github.com/clareLab/math) of clareLab and are under the [MIT licence](Formalized/Vendor/ClareLabMath/LICENSE).

The 502 geometry files in `Formalized/Vendor/OAI/` are adapted from the [Lean sources of OpenAI](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI) for [*Vojta’s conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). See their [Apache License 2.0](Formalized/Vendor/OAI/LICENSE) and the [record of the changes](Formalized/Vendor/OAI/NOTICE).

For [P0105](P0105), the 27 files in [OAI/Analysis/FreeGroupFactor](Formalized/Vendor/OAI/Analysis/FreeGroupFactor) come from [OpenAI’s Lean proof of the isomorphism theorem for free group factors](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/FreeGroupFactor). See the [Apache License 2.0](Formalized/Vendor/OAI/LICENSE) and [changes for Lean 4.37.0](Formalized/Vendor/OAI/Analysis/NOTICE). The [statement file](P0105/Challenge.lean) uses the definitions of tracial terms, their evaluation and tracial formulas from [PaperLib](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Analysis/VonNeumannAlgebra/ContinuousLogic.lean) under the same licence. It adapts formula evaluation to a vector state.

The files in `Formalized/Vendor/ABC/` are adapted from [Luke Sernau’s revision](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) of the [Lean proofs of Alpöge et al.](https://math.mit.edu/~drew/alpoge-anon-claude/). P0082, P0093, P0094 and P0096 use its results on pluricanonical systems and fibered powers. See the [Apache License 2.0](Formalized/Vendor/ABC/LICENSE) and [notice with attributions and changes](Formalized/Vendor/ABC/NOTICE).

The other files in `Formalized/Vendor/` come from the projects TauCeti, PaperLib, [AlphaCentauri](https://github.com/FormalizedFormalLogic/AlphaCentauri) and [ntp2-resilience](https://github.com/archernikov/ntp2-resilience) (by A. Chernikov), which are under the Apache License 2.0; each folder there has a copy of the licence.

`Formalized/Common/ModelCompanion.lean` contains parts of the project [compact-lascar](https://github.com/archernikov/compact-lascar) by A. Chernikov, under the same licence and with changes; the file says which. The proof of one theorem in `Formalized/P0092/Theory.lean` is adapted from PaperLib; the file says which one. The first two private lemmas in [MinorArcs.lean](Formalized/P0151/MinorArcs.lean) also come from PaperLib, with changes to imports and namespace. The files in `PaperLib/` come from PaperLib as well, and [its licence](PaperLib/LICENSE) stands beside them.

Some statement files repeat definitions of PaperLib and of TauCeti, so that they can be read without these projects; these definitions are under the same licence. From PaperLib they are: the order property and stable formulas (P0036, P0037, P0077, P0079, P0093, P0110); stable theories (P0036, P0037, P0077, P0079, P0093); indiscernible sequences (P0044, P0055, P0091, P0103); the algebraic closure (P0070, P0128); minimal structures (P0095, and also `Formalized/P0095/DefTools.lean`); strongly minimal structures (P0010, P0021); o-minimal structures (P0010, P0068, P0069, P0109); Rolle leaves (P0069). From TauCeti: quantifier elimination (P0059); saturated structures (P0036, P0037, P0041, P0055, P0057, P0058, P0059, P0111); model complete theories and model companions (P0079); the language of groups (P0038, P0071, P0128); the join and the characteristic function of sets of natural numbers (P0030).

The libraries that Lake downloads are not part of this repository, and its licence does not extend to them.

[P0107](P0107) uses 165 modules adapted from Matthew Harrison-Trainor’s [Lean implementation of the transfer to first-order theories](https://github.com/MatthewHT/Vaughts-conjecture/tree/7caf260bfc27d6bbb0c4fdc7f3f4072913dc6357/lean/Transfer). The [notice](Formalized/Vendor/VaughtTransfer/NOTICE) describes the changes for Lean 4.37.0 and the [licence](Formalized/Vendor/VaughtTransfer/LICENSE) applies to those files.
