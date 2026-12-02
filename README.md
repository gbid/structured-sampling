# Adaptive prefix queries for one grammar-conditioned sample

For the regular language “contains either of two distinguished tokens,” cached rejection **minimizes expected prefix queries at every instance and every positive horizon**. The kernel may vary independently at every prefix and may contain zeros. A two-token model with capped branch weights also admits an exact instance-by-instance optimum. A sparse model admits an exact minimax formula at every TV tolerance. All comparisons allow adaptive queries at arbitrary prefixes. Private randomness, local computation, knowledge of the grammar, and known parts of the kernel are free.

## An exact optimum on a genuinely branching tree

Let $G$ be the words containing at least one of two distinguished tokens. At any positive horizon, give each internal prefix a completely unknown next-token distribution. On **every** $P$ with $P(G)>0$, including kernels with deterministic transitions and unreachable branches, the minimum expected number of queries among universally exact samplers is

$$
\boxed{\displaystyle
\sum_{|u|<T}\frac{P(C_u)}{P(C_u\cup G)} ,}
$$

where $C_u$ is the event that the terminal word starts with $u$. Cached rejection attains this sum and minimizes the query probability of **each individual row**. Consequently the result also holds for arbitrary nonnegative per-prefix query fees and for fixed, untrusted advice of any quality. In the alphabet $\{a,b,\#, !\}$ with triggers $\#, !$, both ordinary tokens retain uncertainty about future validity. At every depth $d<T$, there are $2^d$ such unresolved histories. A one-trigger variant has the same optimum at every full-support kernel when $T\ge2$ and the alphabet has at least two tokens. Its comparator is exact for every kernel with positive valid mass, including kernels with zeros.

This tree has unknown transitions both before and after the grammar condition is met. With alphabet $\{a,b,\#\}$, there are $2^d$ unresolved histories of length $d$. Both $a$ and $b$ can lead to continuations whose validity depends on deeper rows. For example, with three tokens remaining at the root, future validity after $a$ equals
$$
P(\#\mid a)+P(a\mid a)P(\#\mid aa)+P(b\mid a)P(\#\mid ab).
$$
A change to the row at $aa$ changes conditional probabilities at the root even when the kernel at the root and its immediate children stays fixed.

**Lower bound for an arbitrary language.** Fix a prefix $u$, its unconditioned reach probability $\rho=P(C_u)$, and valid mass $o=P(G\setminus C_u)$ outside its subtree. Fix two distinct candidate tokens $s,t$. Let $h_t$ be the probability of valid completion in the subtree following $ut$, calculated under the fixed descendant kernels. Force the entire row at $u$ to the point mass on $t$ or on $s$, leaving every other row identical. Assume both forced worlds have positive valid mass. For any sampler universally within TV $\varepsilon$,

$$
\Pr_P[\text{query }u]\;\ge\;
\frac{\rho h_t}{o+\rho h_t}-2\varepsilon .
$$

Indeed, the event “output begins with $ut$” has conditional probabilities $\rho h_t/(o+\rho h_t)$ and zero in the two worlds. The same random tape can give different outputs only if the sampler reads $u$, even when its queries reach descendants before ancestors. This is a lower bound for arbitrary grammars and can be maximized over eligible $t$. If all completions after $ut$ are grammatical, $h_t=1$ and the zero-error bound equals the exact cached-rejection read probability. With two distinguished tokens, force first one and then the other. The grammar mass is $o+\rho=P(C_u\cup G)>0$ in both counterfactuals, so this works even for deterministic kernels. For the one-marker grammar choose $t=\#$ at every prefix. Strict positivity of the original kernel and $T\ge2$ ensure both forced worlds retain a valid positive-mass word. The marker may appear before the forced row or after it.

**Lean scope.** The proof constructs terminal probabilities as products of actual prefix rows. It proves that changing one complete row preserves both the factors before that row and the descendant factors. The before-token-after representation is injective and covers every word of the given length. The lower bound quantifies over complete-row adaptive programs with arbitrary random tapes. A shared tape fixes all free predictor evaluations as well. The upper calculation uses the first decisive independent proposal in cached rejection and sums the finite-trial limits over the tree. The mark is part of the output and all remaining tokens after the mark must be generated. For general languages without a certified child, the row inequality still holds wherever its two forced worlds are feasible. Simultaneous tightness in those languages is open.

## Independent accepting probabilities

The first token chooses a branch. Every branch followed by the accepting token belongs to the grammar. There is a public anchor with unnormalized valid mass $a>0$. Other branches have known caps $b_i\ge0$ and unknown valid masses $0\le w_i\le b_i$, independently variable throughout this box. The root assigns probabilities proportional to $a,b_1,\ldots,b_n$. The anchor always accepts. A call at branch $i$ reveals the whole Bernoulli kernel, whose acceptance probability is $w_i/b_i$. A zero-cap branch has probability zero and can return a fixed response. Thus $W=a+\sum_iw_i$ is the normalizer of the conditional branch law.

The minimum expected number of queries at every instance $w$ is

$$
\boxed{\displaystyle
C(w)=\sum_i \frac{b_i}{W-w_i+b_i}.}
$$

The same sampler attains this simultaneously on every input, and actually minimizes the probability of querying each individual prefix. This also establishes optimality for every choice of nonnegative prefix query fees. The public root and anchor are part of the subclass promise.

**Sampler.** Propose a branch proportionally to its current envelope weight. Known branches use their true weights and immediately succeed. Unread branches use their caps. On proposing an unread branch, query it and accept with probability $w_i/b_i$. Upon rejection, replace its cap by its revealed weight and repeat. Every rejection removes one unread branch. The output is always grammatical and has the exact conditional law. The proof calculates the output and query marginals from the same weighted finite trace recursion. With unread set $S$, the proposal normalizer is $W+\sum_{j\in S}(b_j-w_j)$. The recurrence for reaching $i\in S$ has immediate mass $b_i$ and continuation terms only for rejected $j\ne i$. Substituting $b_i/(W-w_i+b_i)$ solves it at every state.

**Lower bound.** Fix the random tape, the entire advice function, and every coordinate other than $i$. Compare the worlds $w_i=0$ and $w_i=b_i$. The conditional probability of emitting $i$ increases by exactly $b_i/(W-w_i+b_i)$. Any tape on which the endpoint outputs differ must reach $i$ on the original instance, including an original value strictly inside the interval. This yields the coordinate bound. For a sampler uniformly within TV $\varepsilon$, each endpoint can consume up to $\varepsilon$ of error, giving

$$
\mathbb E Q(w)\ \ge\ \sum_i
\left(\frac{b_i}{W-w_i+b_i}-2\varepsilon\right)_+ .
$$

The proof models a random tape on an arbitrary probability space and a deterministic next instruction given the tape and the entire query history. Query and output events are unions of finite observations, so the lower bound allows unbounded stopping times. The expected number of distinct queried locations equals the sum of their query probabilities for measurable algorithms. Repeated queries can only increase the charged cost.

**Untrusted future-validity advice.** Uniform correctness for every advice function permits fixing the function when switching between endpoint worlds. This includes fixing it to the *perfect* predictor of the instance on which cost is measured. Consequently, even perfect untrusted advice cannot improve exact query cost anywhere on this box. A trusted or certified predictor changes the information model.

## One additional viable prefix and positive TV tolerance

Suppose at most one of $n\ge1$ candidate prefixes can have an accepting continuation. On the baseline instance the conditional law is concentrated on the anchor. With a mark at $i$, it puts mass $r\in(0,1)$ on $i$ and $1-r$ on the anchor. For example, take identical caps $b>0$, weights either 0 or $b$, and $r=b/(a+b)$.

Over these $n+1$ kernels the minimax expected query count is

$$
\boxed{\displaystyle \max\{0,\; nr-(n+1)\varepsilon\}.}
$$

For the lower bound, let $p_i$ be the baseline probability of emitting $i$. TV accuracy gives $\sum_i p_i\le\varepsilon$. World $i$ must emit $i$ with probability at least $r-\varepsilon$. Comparison on the same tape gives $\Pr_0[\text{query }i]+p_i\ge r-\varepsilon$. Summing forces the claimed baseline cost.

For the matching upper bound, emit the anchor with probability $1-r$. Otherwise, with probability $g$ output a uniform element of the $n+1$ possible branch labels. With probability $1-g$ inspect the candidates until finding the mark or ruling out every candidate. Output the found mark or the anchor. All outputs are in the grammar, including a guessed label assigned zero mass by the kernel. The TV error on **every** world is exactly $rg n/(n+1)$, witnessed by the singleton containing that world's label. The baseline uses exactly $nr(1-g)$ queries in expectation, and is the worst case. Taking $g=\min\{1,\varepsilon(n+1)/(nr)\}$ gives the formula.

An untrusted predictor can order this scan. If the unique marked prefix has advice rank $k$, its expected query cost is exactly $r(1-g)k$. Accurate rankings can therefore help on marked instances while *every* ranking retains the minimax guarantee. Perfect advice on the all-zero baseline still pays the lower bound. Equally good predictions can have different value depending on whether a single queried mark certifies the rest of the instance.

## Arbitrary finite-horizon kernels

Cached rejection is a general adaptive upper bound. Draw independent complete proposals from the autoregressive model until one belongs to $G$. Cache the full next-token distribution the first time each prefix is visited. For a prefix cylinder $C_u$, its exact probability of ever being queried is

$$
\frac{P(C_u)}{P(C_u\cup G)}
=\frac{P(C_u)}{P(G)+P(C_u)-P(C_u\cap G)}.
$$

The first trial reaching $C_u\cup G$ decides whether this prefix is read. It is read exactly when that trial lies in $C_u$. The denominator is positive because $P(G)>0$. Summing over all nonterminal prefixes gives the expected distinct query count, bounded by the number of such prefixes and by $T/P(G)$. The accepted sample has law $P(\cdot\mid G)$. This upper bound applies without the star promise. The marker-language theorem above identifies a class on which this cost is exactly optimal.

Already the binary regular language “last bit is 1” exhibits exponential worst-case complexity. At horizon $T=d+1$, let the first $d$ bits be public independent fair coins. Designate one depth-$d$ prefix as anchor with acceptance probability $\alpha>0$. All others have zero acceptance probability, except for at most one hidden prefix with acceptance probability one. Earlier-prefix queries always give the public fair-coin law. The conditional marked mass is $r=1/(1+\alpha)$, and $n=2^d-1$. Any arbitrary-prefix algorithm can be simulated for free on public prefixes, with a single coordinate read on each previously unread candidate it queries. The sparse lower bound applies even when this promise and the anchor law are disclosed. Taking $\alpha\downarrow0$ gives the worst-case lower bound $\max(0,n-(n+1)\varepsilon)$ as a supremum. Enumerating all binary nonterminal prefixes costs at most $2^T-1$, and yields an exact sample by finite normalization. Hence the unrestricted worst-case cost is $\Theta(2^T)$ for every fixed $0\le\varepsilon<1$. The binary construction permits positive grammar mass arbitrarily close to zero.

## Formal scope and verification

The project pins Lean and mathlib v4.34.1. The files verify the following results.

| File | Main checked content |
| --- | --- |
| AlignedSampling/Upper.lean | Well-founded finite recurrences, conditional output law, and exact individual query probabilities |
| AlignedSampling/Trace.lean | Joint trace semantics, nonnegativity, normalization, and derivation of both marginals |
| AlignedSampling/Lower.lean | Common-tape locality of adaptive executions, approximate coordinate and sum lower bounds, exact comparison |
| AlignedSampling/Sparse.lean | Finite-event TV lower bound, exact TV of the mixture, optimizing its mixing parameter, correctness and rank cost of the inspection |
| AlignedSampling/Model.lean | Two-token conditional-law realization, joint comparison theorem, and the sparse bound instantiated on all non-anchor binary words of length $d$ |
| AlignedSampling/Tree.lean | Autoregressive path products, prefix-row counterfactuals, the TV lower bound and matching certified-row cost |
| AlignedSampling/Marker.lean | Positive-mass witnesses and simultaneous exact optimality on the full marker-language tree |
| AlignedSampling/Retry.lean | Finite-trial recurrence and infinite limits for cached rejection's exact output and prefix-read marginals |

Finite real weighted transitions give the constructive upper bounds. The lower bounds quantify over random-tape instruction programs. The upper sampler is specified by its joint finite probabilistic semantics. A compiler from these weighted transitions to random bits is outside the formalization. Sparse inspection and the mixture's law are checked separately. For the binary corollary Lean counts the candidate sites and instantiates the lower bound. The reduction from public-prefix queries and the enumeration upper bound are given above. The general cached-rejection formalization uses the finite terminal law and prefix cylinders, with the independent-trial first-decision recurrence.

With Elan and Python 3 installed, run

```sh
lake exe cache get AlignedSampling.lean
LEAN_NUM_THREADS=1 nice -n 10 lake build AlignedSampling
LEAN_NUM_THREADS=1 nice -n 10 lake env lean Audit.lean
python3 check_small.py
python3 check_tree.py
```

**Verified 2026-12-01 UTC.** The final build completed without warnings. All 35 audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`. All 10 project Lean source files passed the placeholder and local axiom scan. All independent enumerations passed. [Saved verification output](verification.txt)

The development checkout shares the already installed sibling package cache. A portable checkout uses the regular Lake manifest. The axiom audit prints the transitive dependencies for the main declarations. The independent Python check enumerates uniform permutations of tickets using exact rational arithmetic for 48 small cap/weight vectors, including zero caps and intermediate weights. It also checks 36 sparse mixture parameter choices. A separate exact finite-state computation solves the cached-rejection recurrence over reachable cache sets on three trees. It checks all 38 possible prefix rows against exact TV distances of forced-kernel output laws, including a four-symbol tree with zero-probability branches.

## Relation to prior work

Park et al. define grammar-aligned decoding, identify expected future grammaticality, and derive ASAp's convergence as previous samples refine an upper bound. Nie et al. analyze local-mask speculative decoding, future validity as a Doob-transform statistic, and how estimation error affects the sampling law. Those results motivate the conditional target and predictor. Their operational questions differ from the expected prefix queries for one output under an arbitrary adaptive algorithm. [Park et al., NeurIPS 2024](https://arxiv.org/abs/2405.21047) · [Nie et al., 2026 preprint](https://arxiv.org/html/2605.07698v1)

Adaptive envelope refinement after rejection is established machinery, including OS*. A* sampling uses bounded perturbations to obtain exact samples and studies the evaluation cost. Chewi et al. study minimax query costs for constructing efficient rejection envelopes for shape-constrained discrete distributions. O'Donnell et al. study revealment, the probability of reading a coordinate in an adaptive decision tree, through influence and variance inequalities. [Dymetman, Bouchard and Carter](https://arxiv.org/abs/1207.0742) · [Maddison, Tarlow and Minka](https://arxiv.org/abs/1411.0030) · [Chewi et al.](https://arxiv.org/abs/2105.14166) · [O'Donnell et al.](https://arxiv.org/abs/cs/0508071)

Mansinghka et al. develop adaptive sequential rejection for exact sampling with discrete factors. *On the Query Complexity of Verifier-Assisted Language Generation* gives a closely related hidden-prefix exponential lower bound for successful generation under access to sampled next tokens. That precedent applies directly to the technique behind the binary exponential example. *Understanding Target Probability Reuse in Speculative Decoding* uses indistinguishability of changed unqueried rows and studies coverage and token progress in speculative decoding. The marker theorem quantifies the unavoidable probability of reading each row for one grammar-conditioned output. [Mansinghka et al.](https://proceedings.mlr.press/v5/mansinghka09a.html) · [Verifier-assisted generation](https://arxiv.org/html/2502.12123v2) · [Target probability reuse](https://arxiv.org/html/2610.29210v1)

The research contribution here includes the matching result on a multi-step marker language with arbitrary prefix-dependent transition kernels. The two shorter-horizon results give the matching **coordinate-by-coordinate**, **every-instance** comparison against all exact samplers in the capped box, the sharp **positive-TV minimax frontier** in the sparse family, and their different implications for untrusted advice. The general cached-rejection formula is a first-hit calculation. The literature comparison supports these distinctions in scope. Priority for the formulas across all of sampling theory has not been established.
