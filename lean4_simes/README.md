# Finite common-filtration Simes games

Lean 4.37.1, using only `Std`. Run from this directory.

```sh
lake build
```

The default target [CheckAxioms.lean](CheckAxioms.lean) imports the full development through [Simes.lean](Simes.lean). The [clean build log](build.log) ends with `Build completed successfully (52 jobs).` The source scan returned no matches. The generated tables are included, so building requires neither Python nor the cards.

## Exact finite optima

[Exact](Simes/Exact.lean) combines a valid forcing tree of minimum cost, a labeled rule attaining the maximum guarantee, positivity, the identity `1/g = κ`, and a checked spine of mass π. Each coordinate has its own unit spending budget. Prices run from 1/K to 1. Labels start at zero in Lean and ranks start at one.

| Theorem | Tree cost and dual guarantee g | κ | Spine mass π | Leaves |
|---|---:|---:|---:|---:|
| [kappa2_exact](Simes/Certificates.lean) | 3/4 | 4/3 | 1/2 | 2 |
| [kappa3_exact](Simes/Certificates.lean) | 2/3 | 3/2 | 1/9 | 6 |
| [kappa4_exact](Simes/Certificates.lean) | 1193/1920 | 1920/1193 | 9/800 | 25 |
| [kappa5_exact](Simes/Certificates.lean) | 46996167149/79293900000 | 79293900000/46996167149 | 2612271/5286260000 | 147 |
| [kappa6_exact](Simes/Six.lean) | 41811696974956223/73277119707822000 | 73277119707822000/41811696974956223 | 129631/13410335268 | 922 |

[gen_certs.py](gen_certs.py) translates the four c3 JSON files into the postorder definitions in `Data2` through `Data5`. Each occurrence of a shared row is checked with its own residual deficit, level profile and budgets. A missing entry spends the remaining budget and ends payment. The K=5 traversal checks 2,164 active histories across 555 rows. The proof for a paid prefix handles all suffixes.

[gen_six.py](gen_six.py) calls the c5 integer solver and relabels its primal by the spine order 3,1,2,4,5,6. The dual reuses a continuation when its required budgets per unit deficit fit. This gives 3,497 nodes. [Compression.check_sound](Simes/Compression.lean) proves that the integer comparisons fund each child and produce a valid labeled rule. The K=6 theorem quantifies over that rule. Lean checks every node and permutation. All certificate proofs use kernel reduction.

## Proof guide

- [Rat](Simes/Rat.lean) and [Primal](Simes/Primal.lean) use the built-in exact `Rat` field. `price_iff` equates the threshold and product tests. `checkPrimal_sound` verifies validity, pathwise rejection and root cost. `primal_soundness` computes expectations from a separate list of leaf masses and proves unit means after uniform cyclic relabeling and scaling.
- [Dual](Simes/Dual.lean), [Words](Simes/Words.lean) and [Game](Simes/Game.lean) prove first-appearance permutation coverage, spending feasibility, terminal receipts and finite weak duality. `stopping_budget` serializes every available crossing before conditioning on the children. Its invariant bounds the deficit by the remaining budgets dotted with current values.
- [BranchAdmissibility](Simes/BranchAdmissibility.lean) passes the checked path explicitly to `splice` so the modified tree is computable. The last coordinate alone can decrease. The proof handles q = 1 without a zero-mass branch. For every rational corner, the saving is π times (1/K − x_K) times the product of (q_i − p_i)/(1 − p_i). `simes_admissible_K2` through `simes_admissible_K6` give strict enlargement.
- [Admissibility](Simes/Admissibility.lean) proves the implication for deterministic symmetric coordinatewise increasing mergers on the rational unit cube. `corrected_simes` proves validity and maximality of the rejection regions for all five dimensions under the finite tests in `Merger.Passes`. Those tests activate a scaled cyclic mixture with rational probability and require rejection on every active path.
- [Dimension](Simes/Dimension.lean) lowers all sole-rank-K leaves, preserves earlier crossings and mixes the two embeddings. `dimension_witness` constructs the next tree. `strict_monotonicity_step` compares optima assuming a stopped optimizer with first coordinate at least 1/K and positive sole-rank mass P. The guaranteed saving is at least P divided by K(K+1)².
- [EntropyCore](Simes/EntropyCore.lean) uses one-based prices, level zero for unseen labels and sums over half-open intervals. Eq. (1) gives the zero-fraction and atom bounds, monotonicity and convexity for fixed final cumulative coordinate. Nonnegativity uses Y ≤ 2y₁. Eq. (3) retains both subtracted terms. For a first visit, `First` requires s = 0 and nonnegative Qₗ + w, as holds for cumulative probabilities. Eqs. (4) and (5) derive the cutoff and both strict bounds from failure at one fixed post-move vector. Eq. (6) proves support at ties, the active-weight identity, the old/new comparison and total positive drop at most Y.
- [SupFDR](Simes/SupFDR.lean) proves all five segments of the two-true, one-false finite LP by a stopping inequality, explicit hedges, endpoint laws and interpolation. The initial multiplier is 41/24. [MonotonePF](Simes/MonotonePF.lean) proves the increasing capped example, freeze domination, the tight four-row price 6/5 and the unit-budget contradiction.

## Kernel audit and exact Lean statements

The [log](build.log) records the individual `#print axioms` outputs for all 186 explicitly declared theorems. The output for 185 theorems, including all the main results, has the same dependency list as this example. The second line gives the sole exception.

```text
'Simes.kappa6_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Simes.nodup_map' depends on axioms: [propext, Quot.sound]
```

Expand a module below for the types printed by Lean with `#check`.

<details>
<summary>Simes/Rat.lean</summary>

```lean
Simes.price_pos {r : Nat} (hr : 0 < r) : 0 < Simes.price r

Simes.price_anti {s r : Nat} (hs : 0 < s) (h : s ≤ r) : Simes.price r ≤ Simes.price s

Simes.price_iff {r : Nat} (hr : 0 < r) {x : Simes.Q} : Simes.price r ≤ x ↔ 1 ≤ ↑r * x

Simes.mix_le {p a b c : Simes.Q} (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : c ≤ a) (hb : c ≤ b) : c ≤ Simes.mix p a b

Simes.total_nil {α : Type} (f : α → Simes.Q) : Simes.total [] f = 0

Simes.total_cons {α : Type} (x : α) (l : List α) (f : α → Simes.Q) : Simes.total (x :: l) f = f x + Simes.total l f

Simes.total_perm {α : Type} {l r : List α} (p : l.Perm r) (f : α → Simes.Q) : Simes.total l f = Simes.total r f

Simes.total_congr {α : Type} {l : List α} {f g : α → Simes.Q} (h : ∀ (i : α), i ∈ l → f i = g i) :
  Simes.total l f = Simes.total l g

Simes.total_mono {α : Type} {l : List α} {f g : α → Simes.Q} (h : ∀ (i : α), i ∈ l → f i ≤ g i) :
  Simes.total l f ≤ Simes.total l g

Simes.total_add {α : Type} (l : List α) (f g : α → Simes.Q) :
  (Simes.total l fun i => f i + g i) = Simes.total l f + Simes.total l g

Simes.total_sub {α : Type} (l : List α) (f g : α → Simes.Q) :
  (Simes.total l fun i => f i - g i) = Simes.total l f - Simes.total l g

Simes.total_mul {α : Type} (l : List α) (p : Simes.Q) (f : α → Simes.Q) :
  (Simes.total l fun i => p * f i) = p * Simes.total l f

Simes.total_zero {α : Type} (l : List α) : (Simes.total l fun x => 0) = 0

Simes.total_nonneg {α : Type} {l : List α} {f : α → Simes.Q} (h : ∀ (i : α), i ∈ l → 0 ≤ f i) : 0 ≤ Simes.total l f

Simes.total_swap {α β : Type} (l : List α) (r : List β) (f : α → β → Simes.Q) :
  (Simes.total l fun i => Simes.total r (f i)) = Simes.total r fun j => Simes.total l fun i => f i j

Simes.sum_change {K : Nat} (f g : Simes.Vec K) (i : Fin K) (h : ∀ (j : Fin K), j ≠ i → f j = g j) :
  Simes.sum f = Simes.sum g + (f i - g i)

Simes.sum_axis {K : Nat} (i : Fin K) (y : Simes.Q) : Simes.sum (Simes.axis i y) = y

Simes.sum_mix {K : Nat} (p : Simes.Q) (u v : Simes.Vec K) :
  (Simes.sum fun i => Simes.mix p (u i) (v i)) = Simes.mix p (Simes.sum u) (Simes.sum v)

Simes.nodup_map {α β : Type} {f : α → β} {l : List α} (hf : ∀ (i j : α), f i = f j → i = j) (hl : l.Nodup) :
  (List.map f l).Nodup

Simes.count_embed {K N : Nat} {p : Fin K → Bool} {q : Fin N → Bool} (f : Fin K → Fin N)
  (inj : ∀ (i j : Fin K), f i = f j → i = j) (h : ∀ (i : Fin K), p i = true → q (f i) = true) :
  Simes.count p ≤ Simes.count q

Simes.count_mono {K : Nat} {p q : Fin K → Bool} (h : ∀ (i : Fin K), p i = true → q i = true) :
  Simes.count p ≤ Simes.count q

Simes.hit_mono {K : Nat} {v u : Simes.Vec K} (h : Simes.GridLE v u) {r : Nat} (hr : 0 < r) (hk : r ≤ K)
  (a : Simes.Hit v r) : Simes.Hit u r

Simes.simes_mono {K : Nat} {v u : Simes.Vec K} (h : Simes.GridLE v u) (a : Simes.SimesHit v) : Simes.SimesHit u

Simes.hit_all {K : Nat} {v : Simes.Vec K} : Simes.Hit v K ↔ ∀ (i : Fin K), Simes.price K ≤ v i

```

</details>

<details>
<summary>Simes/Primal.lean</summary>

```lean
Simes.cost_leaf {K : Nat} (i : Fin K) (y : Simes.Q) : Simes.cost (Simes.Tree.leaf i y) = y

Simes.cost_branch {K : Nat} (p : Simes.Q) (a b : Simes.Tree K) :
  Simes.cost (Simes.Tree.branch p a b) = Simes.mix p (Simes.cost a) (Simes.cost b)

Simes.valid_nonneg {K : Nat} {t : Simes.Tree K} (h : Simes.validTree t) (i : Fin K) : 0 ≤ Simes.val t i

Simes.join_grid {K : Nat} {u v a b : Simes.Vec K} (h : Simes.GridLE u v) (g : Simes.GridLE a b) :
  Simes.GridLE (Simes.join u a) (Simes.join v b)

Simes.grid_refl {K : Nat} (v : Simes.Vec K) : Simes.GridLE v v

Simes.forces_extend {K : Nat} {A : Simes.Vec K → Prop} (inc : ∀ (v : Simes.Vec K), Simes.SimesHit v → A v)
  {t : Simes.Tree K} {u v : Simes.Vec K} (hu : Simes.forcesSimes t u) (h : Simes.GridLE u v) : Simes.Forces A t v

Simes.testHit_sound {K : Nat} {v : Simes.Vec K} (h : Simes.testHit v = true) : Simes.SimesHit v

Simes.checkPaths_sound {K : Nat} {t : Simes.Tree K} {v : Simes.Vec K} (h : Simes.checkPaths t v = true) :
  Simes.validTree t ∧ Simes.forcesSimes t v

Simes.checkPrimal_sound {K : Nat} {t : Simes.Tree K} {g : Simes.Q} (h : Simes.checkPrimal t g = true) :
  Simes.validTree t ∧ Simes.forcesSimes t Simes.zero ∧ Simes.sum (Simes.val t) = g

Simes.total_append {α : Type} (l r : List α) (f : α → Simes.Q) :
  Simes.total (l ++ r) f = Simes.total l f + Simes.total r f

Simes.leaf_expectation {K : Nat} (t : Simes.Tree K) (m : Simes.Q) (i : Fin K) :
  (Simes.total (Simes.leaves t m) fun z => z.fst * z.snd i) = m * Simes.val t i

Simes.leaf_law {K : Nat} {t : Simes.Tree K} (ht : Simes.validTree t) {m : Simes.Q} (hm : 0 < m) :
  Simes.total (Simes.leaves t m) Prod.fst = m ∧ ∀ (z : Simes.Q × Simes.Vec K), z ∈ Simes.leaves t m → 0 < z.fst

Simes.rotate_perm {K : Nat} (i : Fin K) : (List.map (Simes.rotate i) (List.finRange K)).Perm (List.finRange K)

Simes.primal_soundness {K : Nat} {t : Simes.Tree K} {g : Simes.Q} (ht : Simes.validTree t)
  (hf : Simes.forcesSimes t Simes.zero) (hc : Simes.sum (Simes.val t) = g) :
  Simes.forcesSimes t Simes.zero ∧
    Simes.total (Simes.leaves t 1) Prod.fst = 1 ∧
      (∀ (z : Simes.Q × Simes.Vec K), z ∈ Simes.leaves t 1 → 0 < z.fst) ∧
        (∀ (i : Fin K), (Simes.total (Simes.leaves t 1) fun z => z.fst * z.snd i) = Simes.val t i) ∧
          (∀ (i : Fin K), (Simes.sum fun j => Simes.val t (Simes.rotate i j)) = g) ∧
            (0 < g → ∀ (i : Fin K), (Simes.sum fun j => ↑K / g * Simes.val t (Simes.rotate i j)) / ↑K = 1)

```

</details>

<details>
<summary>Simes/Dual.lean</summary>

```lean
Simes.liveTest_sound {K : Nat} {d : Simes.Profile K} (h : Simes.liveTest d = true) : Simes.Live d

Simes.exchange_twice {K : Nat} (i j a : Fin K) : Simes.exchange i j (Simes.exchange i j a) = a

Simes.rename_inj {K : Nat} {ρ : Fin K → Fin K} (hr : Simes.Injective ρ) (s : Nat) (i : Fin K) :
  Simes.Injective (Simes.renameNext ρ s i)

Simes.unchanged {K : Nat} {α : Type} {v : Fin K → α} {a : α} {s : Nat} (h : ∀ (i : Fin K), s ≤ ↑i → v i = a)
  (i j : Fin K) : v (Simes.exchange i (Simes.canonical s i) j) = v j

Simes.rename_self {K : Nat} (ρ : Fin K → Fin K) (s : Nat) (i : Fin K) :
  Simes.renameNext ρ s i i = Simes.canonical s (ρ i)

Simes.adapt_sound {K : Nat} {R : Simes.Rule K} {s : Nat} {d : Simes.Profile K} {b : Simes.Vec K} {g : Simes.Q}
  (h : Simes.checkAt R s d b g = true) (unseen : ∀ (j : Fin K), s ≤ ↑j → d j = K + 1 ∧ b j = 1) {ρ : Fin K → Fin K}
  (hr : Simes.Injective ρ) : Simes.Valid (Simes.adapt R s ρ) (d ∘ ρ) (b ∘ ρ) g

Simes.checkDual_sound {K : Nat} {R : Simes.Rule K} {g : Simes.Q} (h : Simes.checkDual R g = true) :
  Simes.Valid (Simes.adapt R 0 id) Simes.start Simes.unitBudget g

Simes.debit_bounds {K : Nat} {b : Simes.Vec K} (hb : ∀ (j : Fin K), 0 ≤ b j) (i : Fin K) {z : Simes.Q} (hz : 0 ≤ z)
  (he : z ≤ b i) (j : Fin K) : 0 ≤ Simes.debit b i z j ∧ Simes.debit b i z j ≤ b j

Simes.word_guarantee {K : Nat} {R : Simes.Rule K} {d : Simes.Profile K} {b : Simes.Vec K} {g : Simes.Q}
  {l : List (Fin K)} (h : Simes.Valid R d b g) (hb : ∀ (i : Fin K), 0 ≤ b i) (hw : Simes.FirstEntry d l) :
  g ≤ (Simes.receipts R d b l).fst ∧
    ∀ (i : Fin K), 0 ≤ (Simes.receipts R d b l).snd i ∧ (Simes.receipts R d b l).snd i ≤ b i

```

</details>

<details>
<summary>Simes/Words.lean</summary>

```lean
Simes.perm_of_inj {K : Nat} {ρ : Fin K → Fin K} (h : Simes.Injective ρ) :
  (List.map ρ (List.finRange K)).Perm (List.finRange K)

Simes.live_equivariant {K : Nat} {ρ : Fin K → Fin K} (h : Simes.Injective ρ) (d : Simes.Profile K) :
  Simes.Live (d ∘ ρ) ↔ Simes.Live d

Simes.entry_equivariant {K : Nat} {ρ : Fin K → Fin K} (h : Simes.Injective ρ) {l : List (Fin K)} {d : Simes.Profile K}
  (e : Simes.FirstEntry (d ∘ ρ) l) : Simes.FirstEntry d (List.map ρ l)

Simes.rename_word {K : Nat} (s : Nat) (l : List (Fin K)) {ρ : Fin K → Fin K} (h : Simes.Injective ρ) :
  ∃ σ, Simes.Injective σ ∧ Simes.Canonical s (List.map σ l) ∧ ∀ (a : Fin K), ↑(ρ a) < s → σ a = ρ a

Simes.canonical_coverage {K : Nat} {l : List (Fin K)} (e : Simes.FirstEntry Simes.start l) :
  ∃ σ,
    (List.map σ (List.finRange K)).Perm (List.finRange K) ∧
      Simes.Canonical 0 (List.map σ l) ∧ Simes.FirstEntry Simes.start (List.map σ l)

Simes.canonical_receipts {K : Nat} {l : List (Fin K)} {s : Nat} (h : Simes.Canonical s l) (R : Simes.Rule K)
  (d : Simes.Profile K) (b : Simes.Vec K) : Simes.receipts (Simes.adapt R s id) d b l = Simes.receipts R d b l

Simes.canonical_guarantee {K : Nat} {l : List (Fin K)} {R : Simes.Rule K} {g : Simes.Q}
  (ok : Simes.checkDual R g = true) (h : Simes.Canonical 0 l) (e : Simes.FirstEntry Simes.start l) :
  g ≤ (Simes.receipts R Simes.start Simes.unitBudget l).fst ∧
    ∀ (i : Fin K),
      0 ≤ (Simes.receipts R Simes.start Simes.unitBudget l).snd i ∧
        (Simes.receipts R Simes.start Simes.unitBudget l).snd i ≤ 1

```

</details>

<details>
<summary>Simes/Game.lean</summary>

```lean
Simes.capital_branch {K : Nat} (b : Simes.Vec K) (p : Simes.Q) (a c : Simes.Tree K) :
  Simes.capital b (Simes.val (Simes.Tree.branch p a c)) =
    Simes.mix p (Simes.capital b (Simes.val a)) (Simes.capital b (Simes.val c))

Simes.pay_le {K : Nat} {v b : Simes.Vec K} {i : Fin K} {y z : Simes.Q} (hz : 0 ≤ z) (hy : y ≤ v i) :
  y * z + Simes.capital (Simes.debit b i z) v ≤ Simes.capital b v

Simes.not_hit {K : Nat} {d : Simes.Profile K} {v : Simes.Vec K} (a : Simes.Live d) (e : Simes.Caught d v) :
  ¬Simes.SimesHit v

Simes.caught_join {K : Nat} {d : Simes.Profile K} {u v : Simes.Vec K} (a : Simes.Caught d u)
  (none : ¬∃ i, 2 ≤ d i ∧ Simes.quote d i ≤ v i) : Simes.Caught d (Simes.join u v)

Simes.stopping_budget {K : Nat} {R : Simes.Rule K} {d : Simes.Profile K} {b u : Simes.Vec K} {g : Simes.Q}
  {t : Simes.Tree K} (hR : Simes.Valid R d b g) (hb : ∀ (i : Fin K), 0 ≤ b i) (hu : Simes.Caught d u)
  (ht : Simes.validTree t) (hf : Simes.forcesSimes t u) : g ≤ Simes.capital b (Simes.val t)

Simes.weak_duality_finite {K : Nat} {t : Simes.Tree K} {R : Simes.Rule K} {g : Simes.Q} (ht : Simes.validTree t)
  (hf : Simes.forcesSimes t Simes.zero) (hr : Simes.Valid R Simes.start Simes.unitBudget g) :
  g ≤ Simes.sum (Simes.val t)

```

</details>

<details>
<summary>Simes/Compression.lean</summary>

```lean
Simes.Compression.scaled {a d u e r b k : Nat} {v t : Simes.Q} (ha : 0 < a) (ht : 0 ≤ t)
  (h : t * (↑u + ↑e) * ↑b ≤ v * ↑a) (ok : a * (u * k + r * d) ≤ (u + e) * b * d) : t * ↑u * ↑k ≤ (v - t * ↑r) * ↑d

Simes.Compression.settle {a b r : Nat} {g v : Simes.Q} (ha : 0 < a) (hr : 0 < r) (hg : 0 ≤ g) (h : g * ↑b ≤ v * ↑a)
  (ok : r * a ≤ b) : g - Simes.price r * v ≤ 0

Simes.Compression.edge_sound {K : Nat} {x : Simes.Compression.Node K} {ρ : Fin K → Fin K} {b : Simes.Vec K}
  {g : Simes.Q} {i : Fin K} {l : Simes.Compression.Edge K} (hx : 0 < x.C) (hi : Simes.Injective ρ)
  (hb : ∀ (j : Fin K), 0 ≤ b j) (hg : 0 ≤ g) (hf : Simes.Compression.Funds x ρ b g) (hr : 2 ≤ x.d (ρ i))
  (ok : Simes.Compression.fits x (ρ i) l = true) :
  ∃ z R,
    0 ≤ z ∧ z ≤ b i ∧ Simes.Valid R (Simes.advance (x.d ∘ ρ) i) (Simes.debit b i z) (g - Simes.quote (x.d ∘ ρ) i * z)

Simes.Compression.check_sound {K : Nat} {x : Simes.Compression.Node K}
  {edges : Fin K → Option (Simes.Compression.Edge K)} (h : Simes.Compression.check x edges = true) :
  Simes.Compression.Good x

```

</details>

<details>
<summary>Simes/BranchAdmissibility.lean</summary>

```lean
Simes.split_spec {n : Nat} (i : Fin n) :
  0 < Simes.pSplit i ∧ Simes.pSplit i < 1 ∧ Simes.pSplit i * Simes.price (↑i + 1) = Simes.height i

Simes.split_bounds {n : Nat} (i : Fin n) {x : Simes.Vec (n + 1)} (hx : Simes.Corner x) :
  Simes.pSplit i < Simes.qSplit i x ∧
    Simes.qSplit i x ≤ 1 ∧ x i.castSucc ≤ Simes.pSplit i / Simes.qSplit i x * Simes.price (↑i + 1)

Simes.reroute_val {K : Nat} {p q : Simes.Q} (hq : 0 < q) (a b c : Simes.Tree K) (i : Fin K) :
  Simes.val (Simes.reroute p q a b c) i =
    Simes.mix p (Simes.val a i) (Simes.val b i) + (q - p) * (Simes.val c i - Simes.val b i)

Simes.reroute_valid {K : Nat} {p q : Simes.Q} {a b c : Simes.Tree K} (hp : 0 < p) (h : p < q) (hq : q ≤ 1)
  (ha : Simes.validTree a) (hb : Simes.validTree b) (hc : Simes.validTree c) : Simes.validTree (Simes.reroute p q a b c)

Simes.Path.gain_mark {n : Nat} (i : Fin n) (s : Simes.Path n) (x : Simes.Vec (n + 1)) :
  (Simes.Path.mark i s).gain x = (Simes.qSplit i x - Simes.pSplit i) * s.gain x

Simes.Path.effects {n : Nat} (s : Simes.Path n) {x : Simes.Vec (n + 1)} (hx : Simes.Corner x)
  (ht : Simes.validTree s.old) :
  Simes.validTree (Simes.Path.modify x s) ∧
    0 < s.mass ∧
      0 < s.gain x ∧
        ∀ (j : Fin (n + 1)),
          Simes.val (Simes.Path.modify x s) j = Simes.val s.old j - Simes.axis (Fin.last n) (s.gain x) j

Simes.Path.keeps_grid {n : Nat} (s : Simes.Path n) {x : Simes.Vec (n + 1)} (hx : Simes.Corner x)
  (ht : Simes.validTree s.old) (hl : Simes.Path.low s.old) :
  Simes.GridLE (Simes.val s.old) (Simes.val (Simes.Path.modify x s))

Simes.Path.prior_join {n : Nat} {s : Simes.Path n} {x v : Simes.Vec (n + 1)} (e : s.Prior x v) (a : Simes.Vec (n + 1)) :
  s.Prior x (Simes.join v a)

Simes.Path.intermediate {n : Nat} {x : Simes.Vec (n + 1)} (hx : Simes.Corner x) (i : Fin n) {c : Simes.Tree (n + 1)}
  (hc : Simes.validTree c) :
  x i.castSucc ≤ Simes.val (Simes.Tree.branch (Simes.pSplit i / Simes.qSplit i x) (Simes.endpoint i) c) i.castSucc

Simes.Path.forcing {n : Nat} (s : Simes.Path n) {x u v : Simes.Vec (n + 1)} (hx : Simes.Corner x)
  (ht : Simes.validTree s.old) (hg : s.guard = true) (hf : Simes.forcesSimes s.old u) (h : Simes.GridLE u v)
  (e : s.Prior x v) : Simes.Forces (Simes.Enlarged x) (Simes.Path.modify x s) v

Simes.branch_perturbation_theorem {n : Nat} {t : Simes.Tree (n + 1)} {π : Simes.Q} (ht : Simes.validTree t)
  (hf : Simes.forcesSimes t Simes.zero) (s : Simes.HasSpine t π) {x : Simes.Vec (n + 1)} (hx : Simes.Corner x) :
  Simes.validTree (Simes.splice s x) ∧
    Simes.Forces (Simes.Enlarged x) (Simes.splice s x) Simes.zero ∧
      0 < π ∧
        0 < Simes.saving π x ∧
          Simes.cost (Simes.splice s x) = Simes.cost t - Simes.saving π x ∧ Simes.cost (Simes.splice s x) < Simes.cost t

```

</details>

<details>
<summary>Simes/Exact.lean</summary>

```lean
Simes.exact_of_valid {n : Nat} {t : Simes.Tree (n + 1)} {R : Simes.Rule (n + 1)} {g κ π : Simes.Q}
  (hp : Simes.checkPrimal t g = true) (h : Simes.Valid R Simes.start Simes.unitBudget g) (hs : Simes.HasSpine t π)
  (hg : 0 < g) (hk : 1 / g = κ) : Simes.Exact t R g κ π

Simes.exact_of_checks {n : Nat} {t : Simes.Tree (n + 1)} {R : Simes.Rule (n + 1)} {g κ π : Simes.Q}
  (hp : Simes.checkPrimal t g = true) (hd : Simes.checkDual R g = true) (hs : Simes.HasSpine t π) (hg : 0 < g)
  (hk : 1 / g = κ) : Simes.Exact t (Simes.adapt R 0 id) g κ π

Simes.Exact.admissible {n : Nat} {t : Simes.Tree (n + 1)} {R : Simes.Rule (n + 1)} {g κ π : Simes.Q}
  (e : Simes.Exact t R g κ π) : Simes.StrictEnlargement (n + 1) g

```

</details>

<details>
<summary>Simes/Dimension.lean</summary>

```lean
Simes.sole_iff {K : Nat} {v : Simes.Vec K} :
  Simes.sole v = true ↔ (∀ (i : Fin K), Simes.price K ≤ v i) ∧ ∀ (r : Nat), 0 < r → r < K → ¬Simes.Hit v r

Simes.fresh {K : Nat} {i : Fin K} {y : Simes.Q} {v : Simes.Vec K} (h : ¬Simes.SimesHit v)
  (e : Simes.sole (Simes.join v (Simes.axis i y)) = true) : v i < Simes.price K ∧ Simes.price K ≤ y

Simes.lower_keeps {K : Nat} {t : Simes.Tree K} {v : Simes.Vec K} (hs : Simes.Stopped t v) (hv : ¬Simes.SimesHit v)
  (h : Simes.Q) (i : Fin K) (hi : Simes.price K ≤ v i) : Simes.val (Simes.lower h t v) i = Simes.val t i

Simes.lower_grid {K : Nat} {p : Simes.Q} {a b : Simes.Tree K} {v : Simes.Vec K}
  (hs : Simes.Stopped (Simes.Tree.branch p a b) v) (h : Simes.Q) :
  Simes.GridLE (Simes.val (Simes.Tree.branch p a b)) (Simes.val (Simes.lower h (Simes.Tree.branch p a b) v))

Simes.lower_forces {K : Nat} {t : Simes.Tree K} {v u : Simes.Vec K} {h : Simes.Q} (hh : h ≤ Simes.price K)
  (hs : Simes.Stopped t v) (hf : Simes.forcesSimes t v) (e : Simes.GridLE v u) :
  Simes.Forces (Simes.Fallback h) (Simes.lower h t v) u

Simes.lower_cost {K : Nat} {t : Simes.Tree K} {v : Simes.Vec K} {h : Simes.Q} (hh : 0 ≤ h) (ht : Simes.validTree t)
  (hs : Simes.Stopped t v) (hv : ¬Simes.SimesHit v) :
  Simes.validTree (Simes.lower h t v) ∧
    Simes.cost (Simes.lower h t v) ≤ Simes.cost t - Simes.soleMass t v * (Simes.price K - h)

Simes.embed_cost {K N : Nat} (f : Fin K → Fin N) (t : Simes.Tree K) : Simes.cost (Simes.embed f t) = Simes.cost t

Simes.embed_valid {K N : Nat} (f : Fin K → Fin N) {t : Simes.Tree K} (h : Simes.validTree t) :
  Simes.validTree (Simes.embed f t)

Simes.embed_val {K N : Nat} {f : Fin K → Fin N} (hi : Simes.Injective f) (t : Simes.Tree K) (i : Fin K) :
  Simes.val (Simes.embed f t) (f i) = Simes.val t i

Simes.embed_miss {K N : Nat} (f : Fin K → Fin N) (t : Simes.Tree K) (j : Fin N) (hj : ∀ (i : Fin K), j ≠ f i) :
  Simes.val (Simes.embed f t) j = 0

Simes.embed_forces {K N : Nat} {A : Simes.Vec K → Prop} {f : Fin K → Fin N} (hi : Simes.Injective f) {t : Simes.Tree K}
  {u : Simes.Vec K} {v w : Simes.Vec N}
  (he :
    ∀ (a : Simes.Vec K) (z : Simes.Vec N),
      A a → (∀ (i : Fin K), a i ≤ z (f i)) → (∀ (j : Fin N), w j ≤ z j) → Simes.SimesHit z)
  (hf : Simes.Forces A t u) (e : ∀ (i : Fin K), u i ≤ v (f i)) (h : ∀ (j : Fin N), w j ≤ v j) :
  Simes.forcesSimes (Simes.embed f t) v

Simes.embed_hit {K N : Nat} {f : Fin K → Fin N} (hi : Simes.Injective f) (hk : K ≤ N) {a : Simes.Vec K}
  {z : Simes.Vec N} (ha : Simes.SimesHit a) (e : ∀ (i : Fin K), a i ≤ z (f i)) : Simes.SimesHit z

Simes.zero_misses {K : Nat} : ¬Simes.SimesHit Simes.zero

Simes.step_algebra {K : Nat} (hk : 0 < K) {c P : Simes.Q} (hc : Simes.price K ≤ c) (hP : 0 < P) :
  have h := Simes.price (K + 1);
  have p := h / c;
  have D := P / (↑K * (↑K + 1) ^ 2);
  0 < p ∧ p < 1 ∧ p * c = h ∧ 0 < D ∧ D ≤ (1 - p) * (P * (Simes.price K - h))

Simes.dimension_witness {K : Nat} (hk : 0 < K) {t : Simes.Tree K} (ht : Simes.validTree t)
  (hf : Simes.forcesSimes t Simes.zero) (hs : Simes.Stopped t Simes.zero) (hc : Simes.price K ≤ Simes.val t ⟨0, hk⟩)
  (hm : 0 < Simes.soleMass t Simes.zero) :
  ∃ u,
    Simes.validTree u ∧
      Simes.forcesSimes u Simes.zero ∧
        Simes.cost u ≤ Simes.cost t - Simes.soleMass t Simes.zero / (↑K * (↑K + 1) ^ 2) ∧
          Simes.cost t - Simes.soleMass t Simes.zero / (↑K * (↑K + 1) ^ 2) < Simes.cost t

Simes.strict_monotonicity_step {K : Nat} (hk : 0 < K) {t : Simes.Tree K} {u : Simes.Tree (K + 1)} (ht : Simes.Optimal t)
  (hu : Simes.Optimal u) (hs : Simes.Stopped t Simes.zero) (hc : Simes.price K ≤ Simes.val t ⟨0, hk⟩)
  (hm : 0 < Simes.soleMass t Simes.zero) :
  Simes.cost u ≤ Simes.cost t - Simes.soleMass t Simes.zero / (↑K * (↑K + 1) ^ 2) ∧
    Simes.cost t - Simes.soleMass t Simes.zero / (↑K * (↑K + 1) ^ 2) < Simes.cost t

```

</details>

<details>
<summary>Simes/Certificates.lean</summary>

```lean
Simes.kappa2_exact : Simes.Exact Simes.K2.tree (Simes.adapt Simes.K2.rule 0 id) (3 / 4) (4 / 3) (1 / 2)

Simes.kappa3_exact : Simes.Exact Simes.K3.tree (Simes.adapt Simes.K3.rule 0 id) (2 / 3) (3 / 2) (1 / 9)

Simes.kappa4_exact : Simes.Exact Simes.K4.tree (Simes.adapt Simes.K4.rule 0 id) (1193 / 1920) (1920 / 1193) (9 / 800)

Simes.kappa5_exact :
  Simes.Exact Simes.K5.tree (Simes.adapt Simes.K5.rule 0 id) (46996167149 / 79293900000) (79293900000 / 46996167149)
    (2612271 / 5286260000)

Simes.simes_admissible_K2 : Simes.StrictEnlargement 2 (3 / 4)

Simes.simes_admissible_K3 : Simes.StrictEnlargement 3 (2 / 3)

Simes.simes_admissible_K4 : Simes.StrictEnlargement 4 (1193 / 1920)

Simes.simes_admissible_K5 : Simes.StrictEnlargement 5 (46996167149 / 79293900000)

```

</details>

<details>
<summary>Simes/SixPrimal.lean</summary>

```lean
Simes.K6.primal : Simes.checkPrimal Simes.K6.tree Simes.K6.g = true

```

</details>

<details>
<summary>Simes/Six.lean</summary>

```lean
Simes.K6.dual : ∃ R, Simes.Valid R Simes.start Simes.unitBudget Simes.K6.g

Simes.kappa6_exact :
  ∃ R,
    Simes.Exact Simes.K6.tree R (41811696974956223 / 73277119707822000) (73277119707822000 / 41811696974956223)
      (129631 / 13410335268)

Simes.simes_admissible_K6 : Simes.StrictEnlargement 6 (41811696974956223 / 73277119707822000)

```

</details>

<details>
<summary>Simes/Admissibility.lean</summary>

```lean
Simes.sorted_corner {K : Nat} {v : Simes.Vec K} (hv : ∀ (i : Fin K), 0 ≤ v i) (miss : ¬Simes.SimesHit v) :
  ∃ σ, Simes.Injective σ ∧ Simes.Corner (v ∘ σ)

Simes.forces_imp {K : Nat} {A B : Simes.Vec K → Prop} {t : Simes.Tree K} {v : Simes.Vec K}
  (e : ∀ (z : Simes.Vec K), A z → B z) (h : Simes.Forces A t v) : Simes.Forces B t v

Simes.Merger.pv_cube {K : Nat} (scale : Simes.Q) (v : Simes.Vec K) : Simes.Merger.Cube (Simes.Merger.pvals scale v)

Simes.Merger.pv_hit {K : Nat} {scale g α : Simes.Q} (hs : 0 < scale) (eq : scale * (α * g) = ↑K) {v : Simes.Vec K}
  (h : Simes.SimesHit v) : Simes.Merger.Reject g α (Simes.Merger.pvals scale v)

Simes.Merger.reciprocal_corner {K : Nat} {p : Simes.Vec K} {g α scale : Simes.Q} (hk : 0 < K) (hs : 0 < scale)
  (hb : 0 < α * g) (eq : scale * (α * g) = ↑K) (hp : Simes.Merger.Cube p) (miss : ¬Simes.Merger.Reject g α p) :
  ∃ σ,
    Simes.Injective σ ∧
      ∃ x,
        Simes.Corner x ∧
          ∀ (v : Simes.Vec K), (∀ (i : Fin K), x i ≤ v i) → ∀ (i : Fin K), Simes.Merger.pvals scale v i ≤ p (σ i)

Simes.Merger.activation {α g d : Simes.Q} (ha : 0 < α) (hl : α < 1) (hg : 0 < g) (hd : d < g) :
  ∃ a, α < a ∧ a ≤ 1 ∧ a * d ≤ α * g

Simes.Merger.rot_inj {K : Nat} (j : Fin K) : Simes.Injective (Simes.rotate j)

Simes.Merger.rot_cost {K : Nat} (v : Simes.Vec K) (i : Fin K) : (Simes.sum fun j => v (Simes.rotate j i)) = Simes.sum v

Simes.Merger.symmetric_admissibility {K : Nat} {g : Simes.Q} (hk : 0 < K) (hg : 0 < g)
  (strict : Simes.StrictEnlargement K g) : Simes.Merger.Admissible K g

Simes.Merger.valid_scale {K : Nat} {d : Simes.Q} (hd : 0 ≤ d) {t : Simes.Tree K} (ht : Simes.validTree t) :
  Simes.validTree (Simes.Merger.scaleTree d t)

Simes.Merger.scale_val {K : Nat} (d : Simes.Q) (t : Simes.Tree K) :
  Simes.val (Simes.Merger.scaleTree d t) = fun i => d * Simes.val t i

Simes.Merger.scale_forces {K : Nat} {d : Simes.Q} (hd : 0 ≤ d) {t : Simes.Tree K} {v : Simes.Vec K}
  (h : Simes.Forces (fun w => Simes.SimesHit fun i => d * w i) t v) :
  Simes.forcesSimes (Simes.Merger.scaleTree d t) fun i => d * v i

Simes.Merger.normalized_hit {K : Nat} {g α s d : Simes.Q} (hk : 0 < K) (h1 : α * g < 1) (de : d * ↑K = s * (α * g))
  {v : Simes.Vec K} (h : Simes.Merger.Reject g α (Simes.Merger.pvals s v)) : Simes.SimesHit fun i => d * v i

Simes.Merger.corrected_valid {K : Nat} {g : Simes.Q} {R : Simes.Rule K} (hk : 0 < K) (hg : 0 < g) (h1 : g ≤ 1)
  (hr : Simes.Valid R Simes.start Simes.unitBudget g) : Simes.Merger.Passes (Simes.Merger.Reject g)

Simes.Merger.sharp_of_exact {n : Nat} {t : Simes.Tree (n + 1)} {R : Simes.Rule (n + 1)} {g κ π : Simes.Q}
  (e : Simes.Exact t R g κ π) (h : g ≤ 1) : Simes.Merger.Sharp (n + 1) g

```

</details>

<details>
<summary>Simes/EntropyCore.lean</summary>

```lean
Simes.Entropy.mem_interval {a b l : Nat} : l ∈ Simes.Entropy.interval a b ↔ a ≤ l ∧ l < b

Simes.Entropy.seg_empty (a : Nat) (f : Simes.Entropy.Seq) : Simes.Entropy.seg a a f = 0

Simes.Entropy.seg_split {a b k : Nat} (h : a ≤ k) (g : k ≤ b) (f : Simes.Entropy.Seq) :
  Simes.Entropy.seg a b f = Simes.Entropy.seg a k f + Simes.Entropy.seg k b f

Simes.Entropy.seg_cons {a b : Nat} (h : a < b) (f : Simes.Entropy.Seq) :
  Simes.Entropy.seg a b f = f a + Simes.Entropy.seg (a + 1) b f

Simes.Entropy.seg_snoc {a b : Nat} (h : a ≤ b) (f : Simes.Entropy.Seq) :
  Simes.Entropy.seg a (b + 1) f = Simes.Entropy.seg a b f + f b

Simes.Entropy.seg_congr {a b : Nat} {f g : Simes.Entropy.Seq} (h : ∀ (i : Nat), a ≤ i → i < b → f i = g i) :
  Simes.Entropy.seg a b f = Simes.Entropy.seg a b g

Simes.Entropy.seg_mono {a b : Nat} {f g : Simes.Entropy.Seq} (h : ∀ (i : Nat), a ≤ i → i < b → f i ≤ g i) :
  Simes.Entropy.seg a b f ≤ Simes.Entropy.seg a b g

Simes.Entropy.seg_nonneg {a b : Nat} {f : Simes.Entropy.Seq} (h : ∀ (i : Nat), a ≤ i → i < b → 0 ≤ f i) :
  0 ≤ Simes.Entropy.seg a b f

Simes.Entropy.seg_zero (a b : Nat) : (Simes.Entropy.seg a b fun x => 0) = 0

Simes.Entropy.seg_add (a b : Nat) (f g : Simes.Entropy.Seq) :
  (Simes.Entropy.seg a b fun i => f i + g i) = Simes.Entropy.seg a b f + Simes.Entropy.seg a b g

Simes.Entropy.seg_sub (a b : Nat) (f g : Simes.Entropy.Seq) :
  (Simes.Entropy.seg a b fun i => f i - g i) = Simes.Entropy.seg a b f - Simes.Entropy.seg a b g

Simes.Entropy.seg_mul (a b : Nat) (c : Simes.Q) (f : Simes.Entropy.Seq) :
  (Simes.Entropy.seg a b fun i => c * f i) = c * Simes.Entropy.seg a b f

Simes.Entropy.seg_right (a b : Nat) (c : Simes.Q) (f : Simes.Entropy.Seq) :
  (Simes.Entropy.seg a b fun i => f i * c) = Simes.Entropy.seg a b f * c

Simes.Entropy.Group.dpos {l : Nat} (G : Simes.Entropy.Group) (hi : 1 ≤ l) (hl : l < G.n) : 0 ≤ G.D l

Simes.Entropy.telescope {a b : Nat} (G : Simes.Entropy.Group) (h : a ≤ b) : Simes.Entropy.seg a b G.D = G.y b - G.y a

Simes.Entropy.monotone_fraction {m : Nat} {s z : Simes.Q} {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group)
  (hm : m ≤ G.n) (hs : s ≤ z) : Simes.Entropy.f G m s P ≤ Simes.Entropy.f G m z P

Simes.Entropy.f_floor {m : Nat} {s : Simes.Q} {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group) (hp : 1 ≤ m)
  (hm : m ≤ G.n) : (G.y m * P m - Simes.Entropy.seg 1 m fun l => G.D l * (P l + G.w)) ≤ Simes.Entropy.f G m s P

Simes.Entropy.eq1_nonneg {m : Nat} {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group) (hp : 1 ≤ m) (hm : m ≤ G.n)
  (mono : Simes.Entropy.Mono G.n P) (hw : G.w ≤ P m) : G.w * (2 * G.y 1 - G.y m) ≤ Simes.Entropy.f G m 0 P

Simes.Entropy.contribution_nonneg {m : Nat} {s : Simes.Q} {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group) (hp : 1 ≤ m)
  (hm : m ≤ G.n) (mono : Simes.Entropy.Mono G.n P) (hw : G.w ≤ P m) (narrow : G.Y ≤ 2 * G.y 1) (hs : 0 ≤ s) :
  0 ≤ Simes.Entropy.f G m s P

Simes.Entropy.eq1_point_mass_lower {m j : Nat} {s : Simes.Q} (G : Simes.Entropy.Group) (hj : 1 ≤ j) (hm : j ≤ m)
  (hn : m ≤ G.n) : G.y j - 2 * G.w * (G.Y - G.y 1) ≤ Simes.Entropy.f G m s (Simes.Entropy.atom G.w j)

Simes.Entropy.tail_diff (G : Simes.Entropy.Group) (j : Nat) (s z : Simes.Q) (P : Simes.Entropy.Seq) :
  Simes.Entropy.tailChange G j s z P =
    (Simes.Entropy.seg j G.n fun l => G.D l * Simes.Entropy.hinge G.w z (P l)) -
      Simes.Entropy.seg j G.n fun l => G.D l * Simes.Entropy.hinge G.w s (P l)

Simes.Entropy.max_pos (a b : Simes.Q) : max a b = a + Simes.Entropy.pos (b - a)

Simes.Entropy.hinge_flip (s q w : Simes.Q) : q + w + Simes.Entropy.hinge w s q = s + Simes.Entropy.pos (q + w - s)

Simes.Entropy.eq3_pre_division_identity {j : Nat} {s z : Simes.Q} {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group)
  (hj : 1 ≤ j) (hn : j ≤ G.n) (h0 : Simes.Entropy.First G j s P) :
  Simes.Entropy.f G j z P - Simes.Entropy.f G (j - 1) s P =
    G.y j * (z - s) + G.y j * Simes.Entropy.pos (P j - z) + Simes.Entropy.tailChange G j s z P -
      Simes.Entropy.penalty G j s P

Simes.Entropy.eq3_bound {j : Nat} {s z : Simes.Q} {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group) (hj : 1 ≤ j)
  (hn : j ≤ G.n) (h0 : Simes.Entropy.First G j s P) :
  Simes.Entropy.f G j z P - Simes.Entropy.f G (j - 1) s P ≤
    G.y j * (z - s) + G.y j * Simes.Entropy.pos (P j - z) + Simes.Entropy.tailChange G j s z P

Simes.Entropy.tail_bounds {j : Nat} {s z : Simes.Q} {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group) (hj : 1 ≤ j)
  (hn : j ≤ G.n) (hs : s ≤ z) :
  0 ≤ Simes.Entropy.tailChange G j s z P ∧ Simes.Entropy.tailChange G j s z P ≤ (G.Y - G.y j) * (z - s)

Simes.Entropy.eq4_cutoff {j : Nat} {s z : Simes.Q} {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group) (hj : 1 ≤ j)
  (mono : Simes.Entropy.Mono G.n P) (hs : s ≤ z) (cut : z ≤ P j + G.w ∨ z = s) : Simes.Entropy.tailChange G j s z P = 0

Simes.Entropy.eq4_failure {j : Nat} {s z : Simes.Q} {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group) (hj : 1 ≤ j)
  (hn : j ≤ G.n) (h0 : Simes.Entropy.First G j s P) (mono : Simes.Entropy.Mono G.n P) (hs : s ≤ z) (hz : P j ≤ z)
  {loss : Simes.Q} (hl : 0 ≤ loss)
  (fail : G.y j * (z - s) < Simes.Entropy.f G j z P - Simes.Entropy.f G (j - 1) s P - loss) :
  0 < z - s ∧ P j + G.w < z ∧ loss < Simes.Entropy.tailChange G j s z P

Simes.Entropy.singleton_sum {m n : Nat} (hp : 1 ≤ m) (hm : m ≤ n) (u : Simes.Q) :
  ((Simes.Entropy.seg 1 n fun l => if l = m then u else 0) + if m = n then u else 0) = u

Simes.Entropy.decompose {m : Nat} {s : Simes.Q} {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group) (hm : m ≤ G.n) :
  Simes.Entropy.f G m s P = Simes.Entropy.seg 1 G.n (Simes.Entropy.piece G m s P) + Simes.Entropy.top G m s P

Simes.Entropy.slope_identity {l m : Nat} {t : Simes.Q} {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group) :
  Simes.Entropy.slope G m t P l = Simes.Entropy.ceilingSlope G m l - Simes.Entropy.active G m t P l

Simes.Entropy.active_nonneg {l m : Nat} {t : Simes.Q} {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group) (hl : 1 ≤ l)
  (hn : l < G.n) : 0 ≤ Simes.Entropy.active G m t P l

Simes.Entropy.max_support (q r t : Simes.Q) : (if t ≤ q then 1 else 0) * (r - q) ≤ max t r - max t q

Simes.Entropy.hinge_support (w q r t : Simes.Q) :
  (if q + w < t then -1 else 0) * (r - q) ≤ Simes.Entropy.hinge w t r - Simes.Entropy.hinge w t q

Simes.Entropy.piece_support {l m : Nat} {t : Simes.Q} {P U : Simes.Entropy.Seq} (G : Simes.Entropy.Group) (hl : 1 ≤ l)
  (hn : l < G.n) :
  Simes.Entropy.slope G m t P l * (U l - P l) ≤ Simes.Entropy.piece G m t U l - Simes.Entropy.piece G m t P l

Simes.Entropy.supporting_slope {m : Nat} {t : Simes.Q} {P U : Simes.Entropy.Seq} (G : Simes.Entropy.Group)
  (hm : m ≤ G.n) (h : U G.n = P G.n) :
  (Simes.Entropy.seg 1 G.n fun l => Simes.Entropy.slope G m t P l * (U l - P l)) ≤
    Simes.Entropy.f G m t U - Simes.Entropy.f G m t P

Simes.Entropy.eq1_convex {m : Nat} {t : Simes.Q} {P U : Simes.Entropy.Seq} (G : Simes.Entropy.Group) (hm : m ≤ G.n)
  (h : U G.n = P G.n) {p : Simes.Q} (hp : 0 ≤ p) (hq : p ≤ 1) :
  (Simes.Entropy.f G m t fun i => Simes.mix p (P i) (U i)) ≤
    Simes.mix p (Simes.Entropy.f G m t P) (Simes.Entropy.f G m t U)

Simes.Entropy.max_loss {t c q u : Simes.Q} (hc : 0 ≤ c) (ht : 0 ≤ t) (hu : u ≤ q) :
  (if q < t then c * u else 0) ≤ max ((1 + c) * t) q - max t q

Simes.Entropy.hinge_loss {t c : Simes.Q} (G : Simes.Entropy.Group) {q u : Simes.Q} (hc : 0 ≤ c) (ht : 0 ≤ t)
  (hu : u ≤ q) :
  (if q + G.w < t then c * u else 0) ≤ Simes.Entropy.hinge G.w ((1 + c) * t) q - Simes.Entropy.hinge G.w t q

Simes.Entropy.piece_loss {l m : Nat} {t c : Simes.Q} {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group) {u : Simes.Q}
  (hl : 1 ≤ l) (hn : l < G.n) (hc : 0 ≤ c) (ht : 0 ≤ t) (hu : u ≤ P l) :
  c * (u * Simes.Entropy.active G m t P l) ≤ Simes.Entropy.piece G m ((1 + c) * t) P l - Simes.Entropy.piece G m t P l

Simes.Entropy.label_loss {m : Nat} {t c : Simes.Q} {P U : Simes.Entropy.Seq} (G : Simes.Entropy.Group) (hm : m ≤ G.n)
  (hc : 0 ≤ c) (ht : 0 ≤ t) (hu : ∀ (l : Nat), 1 ≤ l → l < G.n → U l ≤ P l) :
  (c * Simes.Entropy.seg 1 G.n fun l => U l * Simes.Entropy.active G m t P l) ≤
    Simes.Entropy.f G m ((1 + c) * t) P - Simes.Entropy.f G m t P

Simes.Entropy.loss_bound {c : Simes.Q} {P U : Simes.Entropy.Seq} (G : Simes.Entropy.Group) {L : Simes.Entropy.State}
  (ha : Simes.Entropy.Feasible G L) (hc : 0 ≤ c) (hu : ∀ (l : Nat), 1 ≤ l → l < G.n → U l ≤ P l) :
  (c * Simes.Entropy.seg 1 G.n fun l => U l * Simes.Entropy.W G L P l) ≤ Simes.Entropy.loss G L P c

Simes.Entropy.eq5_loss {c : Simes.Q} {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group) {L : Simes.Entropy.State}
  (ha : Simes.Entropy.Feasible G L) (hc : 0 ≤ c) (hp : ∀ (l : Nat), 1 ≤ l → l < G.n → G.w ≤ P l) :
  (c * Simes.Entropy.seg 1 G.n fun l => P l * Simes.Entropy.W G L P l) ≤ Simes.Entropy.loss G L P c ∧
    c * (G.w * Simes.Entropy.seg 1 G.n (Simes.Entropy.W G L P)) ≤ Simes.Entropy.loss G L P c

Simes.Entropy.cancel_loss {δ v u r : Simes.Q} (hr : 0 < r) (hu : 0 < u) (h : r * u * v < δ * u) : v < δ / r

Simes.Entropy.eq5_dilution_bounds {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group) {L : Simes.Entropy.State}
  {δ rate : Simes.Q} (ha : Simes.Entropy.Feasible G L) (hw : 0 < G.w) (hr : 0 < rate)
  (hp : ∀ (l : Nat), 1 ≤ l → l < G.n → G.w ≤ P l) {u : Simes.Q} (hu : 0 < u)
  (hl : Simes.Entropy.loss G L P (rate * u) < δ * u) :
  (Simes.Entropy.seg 1 G.n fun l => P l * Simes.Entropy.W G L P l) < δ / rate ∧
    Simes.Entropy.seg 1 G.n (Simes.Entropy.W G L P) < δ / (rate * G.w)

Simes.Entropy.dilution_of_failure {j : Nat} {s z : Simes.Q} {P : Simes.Entropy.Seq} (G : Simes.Entropy.Group)
  {L : Simes.Entropy.State} {δ rate : Simes.Q} (hj : 1 ≤ j) (hn : j ≤ G.n) (h0 : Simes.Entropy.First G j s P)
  (mono : Simes.Entropy.Mono G.n P) (hs : s ≤ z) (hz : P j ≤ z) (ha : Simes.Entropy.Feasible G L) (hw : 0 < G.w)
  (hr : 0 < rate) (hp : ∀ (l : Nat), 1 ≤ l → l < G.n → G.w ≤ P l) (width : G.Y - G.y j ≤ δ * G.y j)
  (fail :
    G.y j * (z - s) <
      Simes.Entropy.f G j z P - Simes.Entropy.f G (j - 1) s P - Simes.Entropy.loss G L P (rate * (G.y j * (z - s)))) :
  (Simes.Entropy.seg 1 G.n fun l => P l * Simes.Entropy.W G L P l) < δ / rate ∧
    Simes.Entropy.seg 1 G.n (Simes.Entropy.W G L P) < δ / (rate * G.w)

Simes.Entropy.eq6_subgradient (G : Simes.Entropy.Group) (L : Simes.Entropy.State) (P : Simes.Entropy.Seq) (l : Nat) :
  Simes.Entropy.d G L P l = Simes.Entropy.B G L l - Simes.Entropy.W G L P l

Simes.Entropy.objective_support {P U : Simes.Entropy.Seq} (G : Simes.Entropy.Group) {L : Simes.Entropy.State}
  (ha : Simes.Entropy.Feasible G L) (h : U G.n = P G.n) :
  (Simes.Entropy.seg 1 G.n fun l => Simes.Entropy.d G L P l * (U l - P l)) ≤
    Simes.Entropy.objective G L U - Simes.Entropy.objective G L P

Simes.Entropy.eq6_comparison {l : Nat} {P U : Simes.Entropy.Seq} (G : Simes.Entropy.Group)
  {old new : Simes.Entropy.State} (hl : 1 ≤ l) (hn : l < G.n) :
  Simes.Entropy.d G old P l - Simes.Entropy.d G new U l ≤
    Simes.Entropy.W G new U l + Simes.Entropy.pos (Simes.Entropy.B G old l - Simes.Entropy.B G new l)

Simes.Entropy.same_ceiling (G : Simes.Entropy.Group) {old new : Simes.Entropy.State}
  (h : List.map Prod.fst old = List.map Prod.fst new) (l : Nat) : Simes.Entropy.B G old l = Simes.Entropy.B G new l

Simes.Entropy.one_drop {l j : Nat} (G : Simes.Entropy.Group) (hj : 1 ≤ j) (hn : j ≤ G.n) (hl : 1 ≤ l) :
  Simes.Entropy.pos (Simes.Entropy.ceilingSlope G (j - 1) l - Simes.Entropy.ceilingSlope G j l) =
    if l = j - 1 then G.y j else 0

Simes.Entropy.eq6_slope_drop_bound {j : Nat} {s t : Simes.Q} (G : Simes.Entropy.Group) {old new : Simes.Entropy.State}
  (hj : 1 ≤ j) (hn : j ≤ G.n) (h : List.map Prod.fst old = List.map Prod.fst new) :
  (Simes.Entropy.seg 1 G.n fun l =>
      Simes.Entropy.pos (Simes.Entropy.B G ((j - 1, s) :: old) l - Simes.Entropy.B G ((j, t) :: new) l)) ≤
    G.Y

```

</details>

<details>
<summary>Simes/MonotonePF.lean</summary>

```lean
Simes.PF.capped_increasing {x x' y y' : Simes.Q} (hx : x ≤ x') (hy : y ≤ y') :
  Simes.PF.capped x y ≤ Simes.PF.capped x' y'

Simes.PF.freeze_dominates (x y : Simes.Q) : Simes.PF.capped x y ≤ Simes.PF.hold 0 1 x (if x < 1 then 1 else 0) y

Simes.PF.monotone_pf_obstruction {c b u v : Simes.Q} (h : Simes.PF.Grid c b u v) : 6 / 5 ≤ c + b

Simes.PF.grid_tight : Simes.PF.Grid (2 / 5) (4 / 5) (2 / 5) (1 / 5) ∧ 2 / 5 + 4 / 5 = 6 / 5

Simes.PF.monotone_pf_refutation {c b u v : Simes.Q} (h : Simes.PF.Grid c b u v) (budget : c + b ≤ 1) : False

```

</details>

<details>
<summary>Simes/SupFDR.lean</summary>

```lean
Simes.FDP.one_purchase {p c a b z h t M N F H x y u v : Simes.Q} (hz : 0 ≤ z) (ha : 0 ≤ a - z) (ht : 0 ≤ t)
  (hh : h ≤ c + p * z) (left : F ≤ (c + p * z) * M + (a - z) * x + b * y)
  (right : H ≤ (c + p * z) * N + (a - z) * u + b * v) :
  h * t + F + H ≤ c * (t + M + N) + a * max (p * (t + M + N)) (x + u) + b * (y + v)

Simes.FDP.fdp_budget {m w : Simes.FDP.Table} {T : Simes.FDP.Fan} {x y : Nat} {c a b : Simes.Q}
  (hm : Simes.FDP.nonneg m T = true) (hw : Simes.FDP.hedge w T x y c a b = true) :
  have A := Simes.FDP.stats m T x y;
  A.pay ≤ c * A.mass + a * A.X + b * A.Y

Simes.FDP.endpoint {m : Simes.FDP.Table} {c b q r : Simes.Q} (hk : Simes.FDP.knot m q r = true)
  (hf : Simes.FDP.Feasible c b) : r ≤ Simes.FDP.line c b q

Simes.FDP.interpolate {lo hi c b : Simes.Q} (hf : Simes.FDP.Feasible c b)
  (hl : ∀ (d e : Simes.Q), Simes.FDP.Feasible d e → Simes.FDP.line c b lo ≤ Simes.FDP.line d e lo)
  (hh : ∀ (d e : Simes.Q), Simes.FDP.Feasible d e → Simes.FDP.line c b hi ≤ Simes.FDP.line d e hi) :
  Simes.FDP.Segment lo hi c b

Simes.FDP.endpoint_laws :
  Simes.FDP.knot Simes.FDP.m1 (2 / 3) (41 / 54) = true ∧
    Simes.FDP.knot Simes.FDP.m2 (5 / 6) (8 / 9) = true ∧
      Simes.FDP.knot Simes.FDP.m3 (7 / 8) (11 / 12) = true ∧
        Simes.FDP.knot Simes.FDP.m4 (15 / 16) (17 / 18) = true ∧ Simes.FDP.knot Simes.FDP.m5 1 (26 / 27) = true

Simes.FDP.piece_of_knots {lo hi c b : Simes.Q} (w m m' : Simes.FDP.Table)
  (hw : 0 ≤ c ∧ 0 ≤ b ∧ Simes.FDP.hedge w Simes.FDP.fan 0 0 c b b = true)
  (a : Simes.FDP.knot m lo (Simes.FDP.line c b lo) = true) (z : Simes.FDP.knot m' hi (Simes.FDP.line c b hi) = true) :
  Simes.FDP.Segment lo hi c b

Simes.FDP.supfdr_five_pieces :
  Simes.FDP.Segment 0 (2 / 3) 0 (41 / 24) ∧
    Simes.FDP.Segment (2 / 3) (5 / 6) (13 / 54) (7 / 6) ∧
      Simes.FDP.Segment (5 / 6) (7 / 8) (1 / 3) 1 ∧
        Simes.FDP.Segment (7 / 8) (15 / 16) (19 / 36) (2 / 3) ∧ Simes.FDP.Segment (15 / 16) 1 (2 / 3) (4 / 9)

```

</details>

<details>
<summary>Simes.lean</summary>

```lean
Simes.corrected_simes :
  Simes.Merger.Sharp 2 (3 / 4) ∧
    Simes.Merger.Sharp 3 (2 / 3) ∧
      Simes.Merger.Sharp 4 (1193 / 1920) ∧
        Simes.Merger.Sharp 5 (46996167149 / 79293900000) ∧ Simes.Merger.Sharp 6 (41811696974956223 / 73277119707822000)

```

</details>

