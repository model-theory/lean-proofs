# Defining multiplication from addition and primality

**Yes.** A single first-order formula with no parameters defines the graph of multiplication on the natural numbers, including zero. This [Lean 4](https://lean-lang.org/) proof establishes the last sentence of Theorem 4 in

> S. Z. Fazekas and F. Manea, [*Which Skolem Relations Can Be Added to Addition?*](https://hexagonmath.org/abs/2612.13159v1), version 1 (2026), p. 4, with the proof on pp. 16–18 and in Appendices B and C.

**The theorem is due to Fazekas and Manea.** Only this alternative formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/). The paper proves the result unconditionally. Its accompanying Lean proof takes facts about primes as hypotheses. The proof here uses prime clusters and Fourier analysis to obtain the required finite sets of labels without those hypotheses.

## The statement

Write $P(n)$ to mean that $n$ is prime. The language of $(\mathbb N,+,P)$ has one binary function symbol and one unary relation symbol. The instance in [Challenge.lean](Challenge.lean) interprets them by ordinary addition and `Nat.Prime`. There are no constant symbols. We seek a formula $\varphi$ such that for all $x,y,z\in\mathbb N$,

$$
(\mathbb N,+,P)\models\varphi(x,y,z)\quad\Longleftrightarrow\quad xy=z.
$$

The product on the right specifies which triples the formula must recognize.

| Statement | In `Challenge.lean` |
|---|---|
| Language with addition and primality | `P0151.primeLanguage` |
| Definability of the multiplication graph over the empty set | `P0151.Statement.answer` |
| Existence of a formula with three free variables and the displayed interpretation | `P0151.Statement.exists_formula` |

[Solution.lean](Solution.lean) gives both forms of the result from [the main proof](../Formalized/P0151.lean). The second follows from the first by Mathlib's `Set.empty_definable_iff`. See [how to check the proofs](../README.md#how-to-check-the-proofs).

## Where the proof leaves the paper

Theorem 4 also treats predicates for prime powers with arbitrary nonempty sets of positive exponents and finitely many excluded primes. Here $S=\varnothing$ and $`J=\{1\}`$, so the predicate picks out exactly the primes. This entry proves definability directly on $\mathbb N$. The general prime-power theorem, the classification of Skolem relations and the undecidability statements are outside its scope.

The authors' [`corollary4`](https://hexagonmath.org/api/v1/works/2612.13159v1/source?path=anc%2FSkolem%2FResults16.lean) is a theorem on the **positive integers** with a hypothesis [`PrimeInputs`](https://hexagonmath.org/api/v1/works/2612.13159v1/source?path=anc%2FSkolem%2FUnaryConverse.lean). For the prime predicate two of the three inputs suffice, as described in Appendix I.1 and the proof of Proposition 22.

* `offsets` supplies a positive proportion of the possible short gap patterns between consecutive primes, for each fixed length and arbitrarily large bounds. The paper obtains this from Lemma 46.
* `linearPrimes` supplies simultaneous prime values for certain systems of affine forms. Appendix C uses the theorem of Green, Tao and Ziegler on linear equations in primes.

The third field, `grids`, concerns higher powers. **Neither of the two inputs for primes is a hypothesis here.** The argument below replaces the use of Lemmas 20 and 21. It gives no proof of the general assertion `Labels.LinearPrimes`.

### From labels to squares

As in Lemma 15 and Proposition 22, the key is to recognize arbitrarily long finite lists of numbers $h_i=i(i+1)$. For example, the gap from $12$ to $20$ in $0,2,6,12,20$ is $8=2\cdot3+2$, which identifies the left index as $3$. Subtracting $3$ from $12$ gives its square.

In general, [Definability](../Formalized/P0151/Definability.lean) tests whether $t+i$ and $t+i+2i+2$ are adjacent labels. For a true list through index $n+1$ this test recognizes $t=i^2$ for every $i\le n$. To guard against arbitrary choices of the ten numbers encoding a list, the formula requires the test to hold at $(0,0)$, to pass from $(i,t)$ to $(i+1,t+2i+1)$ for $i<n$, and to accept only the proposed value at $n$. Induction forces that value to equal $n^2$. All ten numbers are existentially quantified. [PrimeLanguage](../Formalized/P0151/PrimeLanguage.lean) defines zero, one and order in the given language. The identity $x^2+y^2+2z=(x+y)^2$ then defines $xy=z$.

### How the labels are obtained

Fix the number $K$ of blocks needed for a run of $k+1$ consecutive primes. The density bound in step 2 depends only on $K$ and $k$, so it also fixes the error tolerance for the intersections in step 3 before we choose $q$.

1. [Labels](../Formalized/P0151/Labels.lean) chooses $q,c$ by the Chinese remainder theorem. The modulus $q$ is a multiple of $(K+1)!$ and of every prime up to a cutoff determined by the tolerance. Each $c+h_i$ for $0\le i\le k$ is coprime to $q$. For every other $h$ between $0$ and $h_k$, some prime dividing $q$ divides $c+h$.
2. [Cluster](../Formalized/P0151/Cluster.lean) uses the [Maynard–Tao theorem](https://doi.org/10.4007/annals.2015.181.1.7) and a sieve of [Banks, Freiberg and Turnage-Butterbaugh](https://arxiv.org/abs/1311.7003). Choose one offset in each block, all multiples of $q$. Some translate contains $k+1$ consecutive primes among these positions. [Runs](../Formalized/P0151/Runs.lean) finds a pattern of block indices shared by a positive proportion of the choices, uniformly in the block width $M$.
3. Choose $M$ large enough that $N=qM>c+h_k$. [Supply](../Formalized/P0151/Supply.lean) uses [Fourier estimates](../Formalized/P0151/Uniform.lean) to find shifts $d$ modulo $M$ for which $c+h_i+qd$ is congruent modulo $N$ to a prime $p$ with $q<p\le N$. [Intersection](../Formalized/P0151/Intersection.lean) selects two choices with such a difference in each selected block. They give two prime runs with origins $A,B$.
4. For primes $u,v$ in the respective runs, the formula tests $p+u+B=c+h+v+A$, allowing $N$ to be added to either side. At corresponding positions these equalities recover every $h_i$. For any pair of positions they imply $p\equiv c+h\pmod q$. Since $p>q$, the exclusions in step 1 rule out every other $h\le h_k$. [Patterns](../Formalized/P0151/Patterns.lean) combines the steps. The ten numbers are the four endpoints, $A,B,N,c,h_k,q$.

## Related results

[Woods](https://zbmath.org/7183905) (1981, Chapter 3) and [Bateman, Jockusch and Woods](https://doi.org/10.2307/2275227) (1993, Theorem 1) obtained the definability result assuming Dickson's conjecture. Under the same assumption [Boffa](https://doi.org/10.2307/2586585) (1998, p. 50) treated primes in a fixed reduced residue class. [Nieuwveld](https://arxiv.org/abs/2611.32977v1) (2026, Theorems 1.2 and 1.3) proved unconditional undecidability for the predicate and definability of multiplication for the function that maps $n$ to the prime of index $n$. His Section 5 discusses the question for the predicate.

## Credits and licences

The [source record](https://hexagonmath.org/2612.13159v1) credits Fazekas and Manea with the initial ideas and direction and describes the use of AI for the paper and its Lean files. `PrimeRun` in [Cluster](../Formalized/P0151/Cluster.lean) adapts their [`Run`](https://hexagonmath.org/api/v1/works/2612.13159v1/source?path=anc%2FSkolem%2FUnaryDense.lean), copyright S. Z. Fazekas and F. Manea, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). It specializes the predicate to primality and gives names to the two conditions. This proof imports no module of their Lean development.

The project's code is under the [Apache License 2.0](../LICENSE). The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers), all under Apache 2.0. The first two private lemmas in [MinorArcs](../Formalized/P0151/MinorArcs.lean) come from [PaperLib, lines 492–592](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/NumberTheory/Prime/Goldbach/CircleMethodArcs.lean#L492-L592), with changes to imports and namespace. See the [PaperLib licence](../PaperLib/LICENSE).

AI agents developed this alternative proof and wrote the Lean files and documentation, with the adaptations credited above. No human expert has checked this formalization. See [formalization.yaml](formalization.yaml).
