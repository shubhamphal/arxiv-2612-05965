module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Worst-Case Redundancy of Bounded-Alphabet Streaming Range Asymmetric Numeral Systems

This file resolves the bounded-alphabet worst-case redundancy open question of Kamila Szewczyk
(*The Worst-Case Redundancy of Streaming Range Asymmetric Numeral Systems*, arXiv:2612.05965,
Section VII, first open question, p. 8) for matched streaming range asymmetric numeral systems
(rANS) and establishes a complete quantitative and asymptotic theory across precision ratios
`K = 2 ^ kappa`, word radices `b = 2 ^ w` (`w >= 1`), and finite alphabet sizes `sigma >= 1`:

1. **Exact boundary-chain duality, finite-block bound, and drift identity (Sections 1--2)**:
   self-contained formalization of streaming period-`M` spreads (including streaming tANS at
   `K = 1`) and streaming rANS encoders, Cesaro existence of stationary boundary distributions,
   the finite-block sandwich `|w * E_n(x) - n * (H(q) + R)| <= w`, uniqueness and initial-state
   independence of the asymptotic mean redundancy `R`, the boundary-drift rate identity,
   `worstCaseRedundancy w kappa 1 = 0`, and `worstCaseRedundancy w kappa sigma <= U(2 ^ kappa)`.
2. **Exact all-`K` binary radix-`2` supremum and universal period-`M` / tANS rigidity (Section 3)**:
   `worstCaseRedundancy 1 kappa 2 = cumWorstCaseRedundancy 1 kappa 2 = 1 - h_2(K / (2 K + 1))`
   for every `K = 2 ^ kappa`, strict unattainability on dyadic tables, universal bound
   `R <= 1 - h_2(K / (2 K + 1))` over all integers `K >= 1, M >= 2` and all binary period-`M`
   spreads (hence all binary radix-`2` streaming tANS tables at `K = 1`) with exact equality
   characterization, global fixed-boundary family matching Corollary 1 of Szewczyk (2026) at
   `M = 4 K ^ 2` and strictly surpassing it for all `M = 2 ^ m >= 8 K ^ 2` (`K >= 2`), and exact
   asymptotics `K ^ 2 * r_2(K; 2) -> 1 / (8 ln 2)` and
   `K ^ 4 * (U(K) - r_2(K; 2)) -> 1 / (72 ln 2)`.
3. **Exact all-`K` ternary radix-`2` collapse and four-symbol separation (Section 4)**:
   `worstCaseRedundancy 1 kappa 3 = worstCaseRedundancy 1 kappa 2 = 1 - h_2(K / (2 K + 1))` for
   every `K = 2 ^ kappa`, strict unattainability on dyadic tables, exact general-`(K, M)` ternary
   rANS equality locus, and strict jumps `r_2(1; 4) >= log_2(16 / 11) - 5 / 11 > r_2(1; 3)` and
   `r_2(2; 4) >= Delta_2(10 / 19) / ln 2 > r_2(2; 3)`.
4. **General-radix caterpillar prefix-tree envelope and exponential sandwich (Section 5)**:
   exact characterization of nonempty proper subset sums of complete radix-`b` prefix laws of size
   at most `sigma` as `{j / b ^ t : 1 <= j < b ^ t}` (`t = (sigma - 1) / (b - 1)`), explicit
   fixed-boundary and frequency-`1` tail-split rANS families proving
   `U_b(K; sigma) <= r_b(K; sigma) <= U(K)` and
   `U(K) - r_b(K; sigma) <= ((K + 1) ^ 2 / (8 K ^ 4 ln 2)) / b ^ (2 t)` for all `sigma >= b`,
   and the exact radix-`2` first-jump threshold `sigma_*(1) = 4`, `sigma_*(2 ^ kappa) = kappa + 3`
   (`kappa >= 1`) of `U_2(K; sigma)` above `1 - h_2(K / (2 K + 1))`.
5. **Sharp all-radix phase transition at `sigma = b` and `Theta(1 / w)` word-size law (Section 6)**:
   uniform sub-radix escape `r_b(K; sigma) <= (1 - 1 / (4096 b ^ 2 (2 sigma + 1))) U(K)` for all
   `b = 2 ^ w >= 4` and `2 <= sigma < b`, exact three-way asymptotic equivalence characterizing
   `sigma >= b`, universal harmonic-drift bound
   `r_{2 ^ w}(K; sigma) <= (K + 1) ^ 2 (log_2 sigma + U(K)) / (w K ^ 4 ln 2)`, deterministic
   binary `w`-cycle bound `r_{2 ^ w}(K; 2) >= 1 - h_2(2 ^ (w - 1) K / (2 ^ w K + 1))`, and
   matching `Theta_{K, sigma}(1 / w)` word-size scaling for every fixed `(K, sigma)` (`sigma >= 2`),
   including the explicit `K = 1` lower bound `r_{2 ^ w}(1; 2) >= 1 / (8000 w)` for all `w >= 1`.
-/

@[expose] public section

namespace Arxiv261205965

/-! ## Public Definitions: Streaming rANS, Period-`M` Spreads, and Redundancy Envelopes -/

/-- Validity of a matched `sigma`-symbol streaming rANS model with `w`-bit output words (radix
`b = 2 ^ w`), table size `M = 2 ^ m`, and positive integer symbol frequencies `f : Fin sigma -> Nat`
summing to `2 ^ m` (Szewczyk 2026, Section II-A, Definitions 1--2, pp. 1--2). -/
def ValidRansModel (w m σ : ℕ) (f : Fin σ → ℕ) : Prop :=
  1 ≤ w ∧ 1 ≤ σ ∧ (∀ s : Fin σ, 0 < f s) ∧ ∑ s : Fin σ, f s = 2 ^ m

/-- Cumulative frequency `c_s = sum_{t < s} f_t` of symbol `s` in a `sigma`-symbol rANS table. -/
def cumFreq {σ : ℕ} (f : Fin σ → ℕ) (s : Fin σ) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin σ => t < s), f t

/-- Contiguous period-`M` rANS coding map `C_s(z) = (z / f_s) * M + c_s + (z % f_s)`. -/
def ransCoding {σ : ℕ} (M : ℕ) (f : Fin σ → ℕ) (s : Fin σ) (z : ℕ) : ℕ :=
  z / f s * M + cumFreq f s + z % f s

/-- Number of radix-`b` output words `k_s(x) = floor(log_b(x / (K * f_s)))` emitted when encoding
symbol `s` from encoder state `x` at precision ratio `K`. -/
def ransEmitCount {σ : ℕ} (b K : ℕ) (f : Fin σ → ℕ) (s : Fin σ) (x : ℕ) : ℕ :=
  Nat.log b (x / (K * f s))

/-- Streaming rANS state transition `T_s(x) = C_s(floor(x / b ^ k_s(x)))`. -/
def ransStep {σ : ℕ} (b K M : ℕ) (f : Fin σ → ℕ) (s : Fin σ) (x : ℕ) : ℕ :=
  ransCoding M f s (x / b ^ ransEmitCount b K f s x)

/-- Expected total output bits `E[B_n]` emitted over `n` i.i.d. matched symbols `p_s = f_s / M`
starting from encoder state `x` with `w`-bit output words. -/
noncomputable def ransExpectedBits {σ : ℕ} (w K M : ℕ) (f : Fin σ → ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, x =>
      ∑ s : Fin σ, (f s : ℝ) / (M : ℝ) *
        (((w * ransEmitCount (2 ^ w) K f s x : ℕ) : ℝ) +
          ransExpectedBits w K M f n (ransStep (2 ^ w) K M f s x))

/-- Shannon entropy `H(p) = -sum_s p_s log_2 p_s` (in bits per symbol) of `p_s = f_s / M`. -/
noncomputable def modelEntropy {σ : ℕ} (M : ℕ) (f : Fin σ → ℕ) : ℝ :=
  -(∑ s : Fin σ, (f s : ℝ) / (M : ℝ) * Real.log ((f s : ℝ) / (M : ℝ))) / Real.log 2

/-- A matched streaming rANS model has asymptotic mean redundancy `R` (in bits per symbol) if
`E[B_n] / n - H(p) -> R` as `n -> infinity` from every initial state `x` in `[L, b * L)` with
`L = 2 ^ kappa * 2 ^ m` and `b = 2 ^ w`. -/
def HasRansRedundancy {σ : ℕ} (w κ m : ℕ) (f : Fin σ → ℕ) (R : ℝ) : Prop :=
  ∀ x ∈ Finset.Ico (2 ^ κ * 2 ^ m) (2 ^ w * (2 ^ κ * 2 ^ m)),
    Filter.Tendsto
      (fun n : ℕ =>
        ransExpectedBits w (2 ^ κ) (2 ^ m) f n x / (n : ℝ) - modelEntropy (2 ^ m) f)
      Filter.atTop (nhds R)

/-- Set of asymptotic mean redundancies achieved by valid matched `sigma`-symbol streaming rANS
models with `w`-bit output words and precision ratio `K = 2 ^ kappa`. -/
def ransRedundancySet (w κ σ : ℕ) : Set ℝ :=
  {R : ℝ | ∃ (m : ℕ) (f : Fin σ → ℕ), ValidRansModel w m σ f ∧ HasRansRedundancy w κ m f R}

/-- Exact `sigma`-symbol worst-case matched streaming rANS redundancy `r_{2 ^ w}(2 ^ kappa; sigma)`.
-/
noncomputable def worstCaseRedundancy (w κ σ : ℕ) : ℝ :=
  sSup (ransRedundancySet w κ σ)

/-- Cumulative bounded-alphabet redundancy set over all alphabet sizes `1 <= sigma' <= sigma`. -/
def cumRansRedundancySet (w κ σ : ℕ) : Set ℝ :=
  {R : ℝ | ∃ σ' ∈ Finset.Icc 1 σ, R ∈ ransRedundancySet w κ σ'}

/-- Cumulative bounded-alphabet worst-case redundancy `sup_{1 <= sigma' <= sigma} r_b(K; sigma')`.
-/
noncomputable def cumWorstCaseRedundancy (w κ σ : ℕ) : ℝ :=
  sSup (cumRansRedundancySet w κ σ)

/-- Frequency `f_s = |{r in Fin M : pi r = s}|` of symbol `s` in a period-`M` spread `pi`. -/
def spreadFreq {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) : ℕ :=
  (Finset.univ.filter (fun r : Fin M => π r = s)).card

/-- Validity of a period-`M` streaming ANS spread `pi : Fin M -> Fin sigma` at radix `b >= 2` and
scale multiple `K >= 1` (`L = K * M`; at `K = 1` this is a general streaming tANS table of size
`L = M`, Szewczyk 2026, Definition 1, pp. 1--2). -/
def ValidPeriodSpread (b K M σ : ℕ) (π : Fin M → Fin σ) : Prop :=
  2 ≤ b ∧ 1 ≤ K ∧ 1 ≤ M ∧ 1 ≤ σ ∧ ∀ s : Fin σ, 0 < spreadFreq π s

/-- Prefix symbol count `N_s(r) = |{i in Fin M : i < r and pi i = s}|` within one period. -/
def spreadPrefixCount {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) (r : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin M => i.1 < r ∧ π i = s)).card

/-- Position in `{0, ..., M - 1}` of the `t`-th occurrence (`0 <= t < f_s`) of symbol `s` in `pi`.
-/
def spreadSlot {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) (t : ℕ) : ℕ :=
  ((Finset.range M).filter (fun r : ℕ => spreadPrefixCount π s (r + 1) ≤ t)).card

/-- Period-`M` coding map `C_s(z) = (z / f_s) * M + slot_s(z % f_s)` placing the `z`-th appearance
of symbol `s` across consecutive length-`M` blocks. -/
def spreadCoding {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) (z : ℕ) : ℕ :=
  z / spreadFreq π s * M + spreadSlot π s (z % spreadFreq π s)

/-- Number of radix-`b` output words emitted from state `x` on symbol `s` under spread `pi`. -/
def spreadEmitCount {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (s : Fin σ) (x : ℕ) : ℕ :=
  Nat.log b (x / (K * spreadFreq π s))

/-- Streaming ANS state transition `T_s(x) = C_s(floor(x / b ^ k_s(x)))` for spread `pi`. -/
def spreadStep {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (s : Fin σ) (x : ℕ) : ℕ :=
  spreadCoding π s (x / b ^ spreadEmitCount b K π s x)

/-- Expected number of radix-`b` output words emitted over `n` i.i.d. symbols drawn from source
distribution `q : Fin sigma -> Real`, starting from state `x`. -/
noncomputable def spreadExpectedWords {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (q : Fin σ → ℝ) :
    ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, x =>
      ∑ s : Fin σ, q s *
        ((spreadEmitCount b K π s x : ℝ) +
          spreadExpectedWords b K π q n (spreadStep b K π s x))

/-- Strictly positive probability mass function `q : Fin sigma -> Real` on `Fin sigma`. -/
def ValidSource {σ : ℕ} (q : Fin σ → ℝ) : Prop :=
  (∀ s : Fin σ, 0 < q s) ∧ ∑ s : Fin σ, q s = 1

/-- Matched model distribution `p_s = f_s / M` associated with a period-`M` spread `pi`. -/
noncomputable def matchedSource {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) : ℝ :=
  (spreadFreq π s : ℝ) / (M : ℝ)

/-- Shannon entropy `H(q) = -sum_s q_s log_2 q_s` (in bits per symbol) of source `q`. -/
noncomputable def sourceEntropy {σ : ℕ} (q : Fin σ → ℝ) : ℝ :=
  -(∑ s : Fin σ, q s * Real.log (q s)) / Real.log 2

/-- Asymptotic mean redundancy `R` (in bits per symbol) of a period-`M` spread `pi` with radix `b`
(each word carrying `log_2 b` bits) driven by source `q`. -/
def HasSpreadRedundancy {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (q : Fin σ → ℝ) (R : ℝ) : Prop :=
  ∀ x ∈ Finset.Ico (K * M) (b * (K * M)),
    Filter.Tendsto
      (fun n : ℕ =>
        Real.log (b : ℝ) / Real.log 2 * spreadExpectedWords b K π q n x / (n : ℝ) -
          sourceEntropy q)
      Filter.atTop (nhds R)

/-- Unnormalized boundary preimage `z_s(y) = (y / M) * f_s + N_s(y % M)` (Szewczyk 2026,
Section III, Definition 3, p. 3). -/
def boundaryPre {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) (y : ℕ) : ℕ :=
  y / M * spreadFreq π s + spreadPrefixCount π s (y % M)

/-- Renormalization exponent `j_s(y) >= 0` scaling `z_s(y)` into `[K * M, b * K * M)`. -/
def boundaryShift {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (s : Fin σ) (y : ℕ) : ℕ :=
  ((Finset.range (K * M)).filter (fun j : ℕ => b ^ j * boundaryPre π s y < K * M)).card

/-- Boundary-chain transition `g_s(y) = b ^ j_s(y) * z_s(y)` in `[K * M, b * K * M)` (Szewczyk
2026, Section III, Eq. (8), p. 3). -/
def boundaryNext {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (s : Fin σ) (y : ℕ) : ℕ :=
  b ^ boundaryShift b K π s y * boundaryPre π s y

/-- Local boundary Kullback--Leibler divergence `delta(y) = D_KL(q || r(y))` in bits, where
`r_s(y) = z_s(y) / y` (Szewczyk 2026, Section III, Theorem 2, p. 4). -/
noncomputable def boundaryLocalKL {M σ : ℕ} (π : Fin M → Fin σ) (q : Fin σ → ℝ) (y : ℕ) : ℝ :=
  (∑ s : Fin σ, q s * Real.log (q s / ((boundaryPre π s y : ℝ) / (y : ℝ)))) / Real.log 2

/-- Stationary distribution `nu` of the boundary Markov chain on `[K * M, b * K * M)` driven by
source distribution `q`. -/
def IsBoundaryStationary {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (q : Fin σ → ℝ)
    (ν : ℕ → ℝ) : Prop :=
  (∀ y : ℕ, 0 ≤ ν y) ∧
  (∀ y : ℕ, y ∉ Finset.Ico (K * M) (b * (K * M)) → ν y = 0) ∧
  ∑ y ∈ Finset.Ico (K * M) (b * (K * M)), ν y = 1 ∧
  ∀ y' ∈ Finset.Ico (K * M) (b * (K * M)),
    ∑ y ∈ Finset.Ico (K * M) (b * (K * M)),
      ν y * ∑ s ∈ Finset.univ.filter (fun s : Fin σ => boundaryNext b K π s y = y'), q s = ν y'

/-- Predicate expressing that a period-`M` spread `pi` is the contiguous rANS spread with positive
frequency tuple `f` summing to `M`. -/
def IsContiguousRansSpread {M σ : ℕ} (f : Fin σ → ℕ) (π : Fin M → Fin σ) : Prop :=
  (∀ s : Fin σ, 0 < f s) ∧
  ∑ s : Fin σ, f s = M ∧
  ∀ r : Fin M, ∀ s : Fin σ, cumFreq f s ≤ r.1 ∧ r.1 < cumFreq f s + f s → π r = s

/-- Predicate characterizing the two extremal binary period-`M` contiguous block spreads
`0 ^ (K M / (2 K + 1)) 1 ^ ((K + 1) M / (2 K + 1))` and
`1 ^ (K M / (2 K + 1)) 0 ^ ((K + 1) M / (2 K + 1))` at integer precision multiple `K >= 1`. -/
def IsExtremalBinarySpread (K M : ℕ) (π : Fin M → Fin 2) : Prop :=
  (2 * K + 1) ∣ M ∧
  ∃ a : Fin 2, ∀ r : Fin M, (π r = a ↔ (2 * K + 1) * r.1 < K * M)

/-- Predicate characterizing the two extremal ternary radix-`2` contiguous rANS frequency triples
`(K M / (2 K + 1), (K + 1) M / (2 (2 K + 1)), (K + 1) M / (2 (2 K + 1)))` and
`(K M / (2 (2 K + 1)), K M / (2 (2 K + 1)), (K + 1) M / (2 K + 1))` at integer `(K, M)`. -/
def IsExtremalTernaryFreq (K M : ℕ) (f : Fin 3 → ℕ) : Prop :=
  ((2 * K + 1) * f 0 = K * M ∧ 2 * (2 * K + 1) * f 1 = (K + 1) * M ∧
    2 * (2 * K + 1) * f 2 = (K + 1) * M) ∨
  (2 * (2 * K + 1) * f 0 = K * M ∧ 2 * (2 * K + 1) * f 1 = K * M ∧
    (2 * K + 1) * f 2 = (K + 1) * M)

/-- Binary Shannon entropy `h_2(x) = (-x ln x - (1 - x) ln (1 - x)) / ln 2` in bits. -/
noncomputable def binaryEntropy (x : ℝ) : ℝ :=
  (-x * Real.log x - (1 - x) * Real.log (1 - x)) / Real.log 2

/-- Natural-log concavity chord gap `Delta_a(u) = ln (a + u) - (1 - u) ln a - u ln (a + 1)`
(Szewczyk 2026, Section IV-A, Lemma 3, p. 5). -/
noncomputable def chordGap (a u : ℝ) : ℝ :=
  Real.log (a + u) - (1 - u) * Real.log a - u * Real.log (a + 1)

/-- Unbounded-alphabet Specht redundancy bound `U(K) = (tau_K - 1 - ln tau_K) / ln 2` with
`tau_K = K ln (1 + 1 / K)` (Specht 1960; Szewczyk 2026, Section II-B, Theorem 1, p. 2). -/
noncomputable def spechtRedundancy (K : ℕ) : ℝ :=
  ((K : ℝ) * Real.log (1 + 1 / (K : ℝ)) - 1 -
    Real.log ((K : ℝ) * Real.log (1 + 1 / (K : ℝ)))) / Real.log 2

/-- Closed-form exact binary and ternary radix-`2` worst-case redundancy
`T(K) = 1 - h_2(K / (2 K + 1))`. -/
noncomputable def binarySupremum (K : ℕ) : ℝ :=
  1 - binaryEntropy ((K : ℝ) / (2 * (K : ℝ) + 1))

/-- Maximum internal-node count `t = floor((sigma - 1) / (b - 1))` of a full `b`-ary prefix tree
with at most `sigma` leaves. -/
def prefixTreeDepth (b σ : ℕ) : ℕ :=
  (σ - 1) / (b - 1)

/-- General radix-`b` caterpillar prefix-tree redundancy lower envelope
`U_b(K; sigma) = max_{1 <= j < b ^ t} Delta_K(K j / (b ^ t (K + 1) - j)) / ln 2`, where
`t = floor((sigma - 1) / (b - 1))`. -/
noncomputable def prefixEnvelope (b K σ : ℕ) : ℝ :=
  sSup ((fun j : ℕ =>
    chordGap (K : ℝ)
      ((K : ℝ) * (j : ℝ) /
        ((b ^ prefixTreeDepth b σ : ℕ) * ((K : ℝ) + 1) - (j : ℝ))) /
      Real.log 2) '' (Finset.Ico 1 (b ^ prefixTreeDepth b σ) : Set ℕ))

/-- Completeness (Kraft equality) of positive integer radix-`b` codeword lengths
`ell : Fin n -> Nat`: `ell i >= 1` and `sum_i b ^ (-ell i) = 1`. -/
def IsCompletePrefixLengths (b : ℕ) {n : ℕ} (ℓ : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, 1 ≤ ℓ i) ∧ ∑ i : Fin n, ((b : ℝ) ^ ℓ i)⁻¹ = 1

/-! ## Section 1: Analytic Theory of `chordGap`, `spechtRedundancy`, and `binarySupremum` -/
private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
private lemma log_two_ne_zero : Real.log 2 ≠ 0 := log_two_pos.ne'
private noncomputable def spechtNat (a : ℝ) : ℝ :=
  a * Real.log (1 + 1 / a) - 1 - Real.log (a * Real.log (1 + 1 / a))
private noncomputable def binaryNat (K : ℝ) : ℝ :=
  chordGap K (K / (2 * K + 1))
private noncomputable def binarySlope (K : ℝ) : ℝ :=
  (2 * K + 1) / (2 * K * (K + 1)) - Real.log (1 + 1 / K)
private noncomputable def parabCoeff (a : ℝ) : ℝ :=
  Real.log (1 + 1 / a) - 1 / (a + 1)
private lemma spechtRedundancy_eq (K : ℕ) :
    spechtRedundancy K = spechtNat (K : ℝ) / Real.log 2 := rfl
private lemma chordGap_zero (a : ℝ) : chordGap a 0 = 0 := by simp [chordGap]
private lemma chordGap_one (a : ℝ) : chordGap a 1 = 0 := by simp [chordGap]
private lemma za0 {f f' : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hp : ∀ x ∈ Set.Ioo a b, 0 < f' x) :
    f a < f b :=
 strictMonoOn_of_deriv_pos (convex_Icc a b) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  (fun x hx => by rw [interior_Icc] at hx; rw [(hd x ⟨hx.1.le, hx.2.le⟩).deriv]; exact hp x hx)
  ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h
private lemma za1 {f f' : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hp : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    f a ≤ f b :=
 monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  (fun x hx => by
   rw [interior_Icc] at hx; exact (hd x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt)
  (fun x hx => by rw [interior_Icc] at hx; rw [(hd x ⟨hx.1.le, hx.2.le⟩).deriv]; exact hp x hx)
  ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
private lemma za2 {f f' : ℝ → ℝ} {u₀ u : ℝ} (h0 : u₀ ∈ Set.Icc (0 : ℝ) 1)
 (hu : u ∈ Set.Icc (0 : ℝ) 1) (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
 (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (t - u₀) * f' t) : f u₀ ≤ f u := by
 rcases le_total u₀ u with h | h
 · exact za1 h (fun t C => hd t ⟨h0.1.trans C.1, C.2.trans hu.2⟩) fun t C => by
    nlinarith [hp t ⟨h0.1.trans C.1.le, C.2.le.trans hu.2⟩, C.1]
 · exact neg_le_neg_iff.mp <| za1 (f := fun x => -f x) h
    (fun t C => (hd t ⟨hu.1.trans C.1, C.2.trans h0.2⟩).neg)
    fun t C => by nlinarith [hp t ⟨hu.1.trans C.1.le, C.2.le.trans h0.2⟩, C.2]
private lemma log_one_add_inv_eq {a : ℝ} (ha : 0 < a) :
    Real.log (1 + 1 / a) = Real.log (a + 1) - Real.log a := by
 rw [show 1 + 1 / a = (a + 1) / a by field_simp, Real.log_div (by positivity) ha.ne']
private lemma hasDerivAt_chordGap {a u : ℝ} (ha : 0 < a) (hau : 0 < a + u) :
    HasDerivAt (chordGap a) (1 / (a + u) - Real.log (1 + 1 / a)) u := by
 rw [log_one_add_inv_eq ha]; unfold chordGap
 exact (((((hasDerivAt_id' u).const_add a).log hau.ne').sub
  (((hasDerivAt_id' u).const_sub 1).mul_const _)).sub
  ((hasDerivAt_id' u).mul_const _)).congr_deriv (by rw [one_div]; ring)
private lemma za3 {a : ℝ} (ha : 0 < a) : Real.log (1 + 1 / a) < 1 / a := by
 linarith [Real.log_lt_sub_one_of_pos (by positivity)
  (show 1 + 1 / a ≠ 1 from ne_of_gt (by linarith [one_div_pos.mpr ha]))]
private lemma inv_add_one_lt_log_one_add_inv {a : ℝ} (ha : 0 < a) :
    1 / (a + 1) < Real.log (1 + 1 / a) := by
 have h := Real.log_lt_sub_one_of_pos (show 0 < a / (a + 1) by positivity)
  (ne_of_lt ((div_lt_one (by positivity)).mpr (by linarith)))
 rw [show a / (a + 1) - 1 = -(1 / (a + 1)) by field_simp; ring,
  Real.log_div ha.ne' (by positivity)] at h
 linarith [log_one_add_inv_eq ha]
private lemma parabCoeff_pos {a : ℝ} (ha : 0 < a) : 0 < parabCoeff a :=
 sub_pos.mpr (inv_add_one_lt_log_one_add_inv ha)
private lemma za4 {a : ℝ} (ha : 0 < a) :
    0 < a * Real.log (1 + 1 / a) ∧ a * Real.log (1 + 1 / a) < 1 :=
 ⟨mul_pos ha (lt_trans (by positivity) (inv_add_one_lt_log_one_add_inv ha)),
  by simpa [mul_inv_cancel₀ ha.ne'] using mul_lt_mul_of_pos_left (za3 ha) ha⟩
private lemma log_one_add_inv_series_bounds {a : ℝ} (ha : 0 < a) :
    2 / (2 * a + 1) + 2 / (3 * (2 * a + 1) ^ 3) < Real.log (1 + 1 / a) ∧
    Real.log (1 + 1 / a) <
      2 / (2 * a + 1) + 2 / (3 * (2 * a + 1) ^ 3) +
        2 / (5 * (2 * a + 1) ^ 3 * (4 * a * (a + 1))) := by
 set T : ℝ := 1 / (2 * a + 1); have D : 0 < T := by positivity
 have V : T < 1 := (div_lt_one (by positivity)).mpr (by linarith)
 have G : 0 < 1 - T ^ 2 := by nlinarith
 have N : Real.log (1 + 1 / a) = Real.log (1 + T) - Real.log (1 - T) := by
  rw [show 1 + T = (2 * a + 2) / (2 * a + 1) by simp only [T]; field_simp; ring,
   show 1 - T = 2 * a / (2 * a + 1) by simp only [T]; field_simp; ring,
   ← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
 have F : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt
   (fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x - 2 * x ^ 3 / 3)
   (2 * s ^ 4 / (1 - s ^ 2)) s := fun s C => by
  have Q : 0 < 1 + s := by linarith [C.1]
  have S : 0 < 1 - s := by linarith [C.2]
  have W : 1 - s ^ 2 ≠ 0 := by nlinarith
  refine ((((((hasDerivAt_id' s).const_add 1).log Q.ne').sub
   (((hasDerivAt_id' s).const_sub 1).log S.ne')).sub ((hasDerivAt_id' s).const_mul 2)).sub
   (((hasDerivAt_pow 3 s).const_mul 2).div_const 3)).congr_deriv ?_
  dsimp; field_simp [Q.ne', S.ne', W]; ring
 have P := za0 D F fun s C => div_pos (mul_pos two_pos (pow_pos C.1 4)) (by nlinarith [C.1, C.2])
 have J := za0 D (f := fun x => 2 / (5 * (1 - T ^ 2)) * x ^ 5 -
   (Real.log (1 + x) - Real.log (1 - x) - 2 * x - 2 * x ^ 3 / 3))
  (fun s C => (((hasDerivAt_pow 5 s).const_mul _).sub (F s C)).congr_deriv (by
   have : 1 - s ^ 2 ≠ 0 := by nlinarith [C.1, C.2]
   change _ = 2 * s ^ 4 * (T ^ 2 - s ^ 2) / ((1 - T ^ 2) * (1 - s ^ 2)); field_simp; ring))
  fun s C => div_pos (mul_pos (mul_pos two_pos (pow_pos C.1 4)) (by nlinarith [C.1, C.2]))
   (mul_pos G (by nlinarith [C.1, C.2]))
 simp only [add_zero, sub_zero, Real.log_one, mul_zero, zero_pow (by norm_num : 3 ≠ 0),
  zero_pow (by norm_num : 5 ≠ 0), zero_div] at P J
 rw [N]; refine ⟨?_, ?_⟩
 · rw [show 2 / (2 * a + 1) + 2 / (3 * (2 * a + 1) ^ 3) = 2 * T + 2 * T ^ 3 / 3 by
    simp only [T]; field_simp]; linarith
 · have : 2 / (5 * (1 - T ^ 2)) * T ^ 5 + 2 * T + 2 * T ^ 3 / 3 = 2 / (2 * a + 1) +
    2 / (3 * (2 * a + 1) ^ 3) + 2 / (5 * (2 * a + 1) ^ 3 * (4 * a * (a + 1))) := by
    rw [show 1 - T ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 by simp only [T]; field_simp; ring]
    simp only [T]; field_simp; ring
   linarith
private lemma binarySlope_bounds {K : ℝ} (hK : 1 ≤ K) :
    4 / (3 * (2 * K + 1) ^ 3) < binarySlope K ∧
    binarySlope K < (8 * K ^ 2 + 8 * K + 3) / (6 * K * (K + 1) * (2 * K + 1) ^ 3) ∧
    binarySlope K < 5 / (3 * (2 * K + 1) ^ 3) := by
 obtain ⟨D, C⟩ := log_one_add_inv_series_bounds (show 0 < K by positivity)
 unfold binarySlope; have N : 0 < (2 * K + 1) ^ 3 := by positivity
 have P : (2 * K + 1) / (2 * K * (K + 1)) - (2 / (2 * K + 1) + 2 / (3 * (2 * K + 1) ^ 3)) =
   (8 * K ^ 2 + 8 * K + 3) / (6 * K * (K + 1) * (2 * K + 1) ^ 3) := by field_simp; ring
 have J : (2 * K + 1) / (2 * K * (K + 1)) - (2 / (2 * K + 1) + 2 / (3 * (2 * K + 1) ^ 3) +
   2 / (5 * (2 * K + 1) ^ 3 * (4 * K * (K + 1)))) =
   (20 * K ^ 2 + 20 * K + 6) / (15 * K * (K + 1) * (2 * K + 1) ^ 3) := by field_simp; ring
 have F : 4 / (3 * (2 * K + 1) ^ 3) <
   (20 * K ^ 2 + 20 * K + 6) / (15 * K * (K + 1) * (2 * K + 1) ^ 3) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show 4 * (15 * K * (K + 1)) < (20 * K ^ 2 + 20 * K + 6) * 3 by nlinarith]
 have G : (8 * K ^ 2 + 8 * K + 3) / (6 * K * (K + 1) * (2 * K + 1) ^ 3) <
   5 / (3 * (2 * K + 1) ^ 3) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (8 * K ^ 2 + 8 * K + 3) * 3 < 5 * (6 * K * (K + 1)) by nlinarith]
 exact ⟨by linarith, by linarith, by linarith⟩
private lemma binarySlope_pos {K : ℝ} (hK : 1 ≤ K) : 0 < binarySlope K :=
 lt_trans (by positivity) (binarySlope_bounds hK).1
private lemma chordGap_strong_concave {a u₀ u : ℝ} (ha : 0 < a)
    (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    chordGap a u₀ + (1 / (a + u₀) - Real.log (1 + 1 / a)) * (u - u₀) -
        (u - u₀) ^ 2 / (2 * a ^ 2) ≤ chordGap a u ∧
    chordGap a u ≤
      chordGap a u₀ + (1 / (a + u₀) - Real.log (1 + 1 / a)) * (u - u₀) -
        (u - u₀) ^ 2 / (2 * (a + 1) ^ 2) := by
 set d := 1 / (a + u₀) - Real.log (1 + 1 / a); have F : 0 < a + u₀ := by linarith [hu₀.1]
 have G : ∀ {c : ℝ}, c ≠ 0 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
   HasDerivAt (fun x => chordGap a x - d * (x - u₀) + (x - u₀) ^ 2 / (2 * c ^ 2))
    ((t - u₀) * ((a + t) * (a + u₀) - c ^ 2) / (c ^ 2 * (a + t) * (a + u₀))) t := fun P t C => by
  have D : 0 < a + t := by linarith [C.1]
  refine (((hasDerivAt_chordGap ha D).sub (((hasDerivAt_id' t).sub_const u₀).const_mul d)).add
   ((((hasDerivAt_id' t).sub_const u₀).pow 2).div_const (2 * _ ^ 2))).congr_deriv ?_
  simp only [d]; field_simp; ring
 have J := za2 hu₀ hu (G ha.ne') fun t C => by
  rw [← mul_div_assoc, ← mul_assoc]
  exact div_nonneg (mul_nonneg (mul_self_nonneg _) (by nlinarith [C.1, hu₀.1]))
   (mul_nonneg (mul_nonneg (sq_nonneg a) (by linarith [C.1])) F.le)
 have N := za2 (f := fun x => -(chordGap a x - d * (x - u₀) + (x - u₀) ^ 2 / (2 * (a + 1) ^ 2)))
  hu₀ hu (fun t C => (G (by positivity) t C).neg) fun t C => by
   rw [mul_neg, ← mul_div_assoc, ← mul_assoc, ← neg_div, neg_mul_eq_mul_neg]
   exact div_nonneg (mul_nonneg (mul_self_nonneg _) (by nlinarith [C.1, C.2, hu₀.1, hu₀.2]))
    (mul_nonneg (mul_nonneg (sq_nonneg (a + 1)) (by linarith [C.1])) F.le)
 simp only [sub_self, mul_zero, zero_pow two_ne_zero, zero_div, add_zero] at J N
 exact ⟨by linarith, by linarith⟩
private lemma chordGap_tangent_le {a u₀ u : ℝ} (ha : 0 < a)
    (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    chordGap a u ≤ chordGap a u₀ + (1 / (a + u₀) - Real.log (1 + 1 / a)) * (u - u₀) :=
 le_trans (chordGap_strong_concave ha hu₀ hu).2 (sub_le_self _ (by positivity))
private noncomputable def spechtOptU (a : ℝ) : ℝ :=
  1 / Real.log (1 + 1 / a) - a
private lemma spechtOptU_mem_Ioo {a : ℝ} (ha : 0 < a) :
    0 < spechtOptU a ∧ spechtOptU a < 1 := by
 have C := inv_add_one_lt_log_one_add_inv ha
 have D : 0 < Real.log (1 + 1 / a) := lt_trans (by positivity) C
 refine ⟨sub_pos.mpr ((lt_div_iff₀ D).mpr (za4 ha).2),
  sub_lt_iff_lt_add'.mpr ((div_lt_iff₀ D).mpr ?_)⟩
 simpa [mul_inv_cancel₀ (show a + 1 ≠ 0 by positivity)] using
  mul_lt_mul_of_pos_left C (show 0 < a + 1 by positivity)
private lemma chordGap_spechtOptU {a : ℝ} (ha : 0 < a) :
    chordGap a (spechtOptU a) = spechtNat a := by
 have C : 0 < Real.log (1 + 1 / a) := lt_trans (by positivity) (inv_add_one_lt_log_one_add_inv ha)
 unfold chordGap spechtNat
 rw [show a + spechtOptU a = (Real.log (1 + 1 / a))⁻¹ by unfold spechtOptU; rw [one_div]; ring,
  Real.log_inv, show Real.log (a + 1) = Real.log a + Real.log (1 + 1 / a) by
   linarith [log_one_add_inv_eq ha], Real.log_mul ha.ne' C.ne']
 have : spechtOptU a * Real.log (1 + 1 / a) = 1 - a * Real.log (1 + 1 / a) := by
  unfold spechtOptU; rw [sub_mul, one_div_mul_cancel C.ne']
 linarith
private lemma chordGap_specht_sandwich {a u : ℝ} (ha : 0 < a) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (u - spechtOptU a) ^ 2 / (2 * (a + 1) ^ 2) ≤ spechtNat a - chordGap a u ∧
    spechtNat a - chordGap a u ≤ (u - spechtOptU a) ^ 2 / (2 * a ^ 2) := by
 obtain ⟨C, D⟩ := chordGap_strong_concave ha
  ⟨(spechtOptU_mem_Ioo ha).1.le, (spechtOptU_mem_Ioo ha).2.le⟩ hu
 have F : 1 / (a + spechtOptU a) - Real.log (1 + 1 / a) = 0 := by
  rw [show a + spechtOptU a = 1 / Real.log (1 + 1 / a) by unfold spechtOptU; ring,
   one_div_one_div, sub_self]
 rw [chordGap_spechtOptU ha, F, zero_mul, add_zero] at C D; exact ⟨by linarith, by linarith⟩
private lemma chordGap_le_spechtNat {a u : ℝ} (ha : 0 < a) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    chordGap a u ≤ spechtNat a := by
 linarith [(chordGap_specht_sandwich ha hu).1,
  show 0 ≤ (u - spechtOptU a) ^ 2 / (2 * (a + 1) ^ 2) by positivity]
private lemma chordGap_ge_parab {a u : ℝ} (ha : 0 < a) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    parabCoeff a * u * (1 - u) ≤ chordGap a u := by
 set c := parabCoeff a
 let g : ℝ → ℝ := fun t => chordGap a t - c * t * (1 - t)
 have G : ∀ t ∈ Set.Icc (0 : ℝ) 1,
   HasDerivAt g ((1 - t) * (1 / ((a + t) * (a + 1)) - 2 * c)) t := fun t C => by
  have D : 0 < a + t := by linarith [C.1]
  refine ((hasDerivAt_chordGap ha D).sub (((hasDerivAt_id' t).const_mul c).mul
   ((hasDerivAt_id' t).const_sub 1))).congr_deriv ?_
  simp only [c, parabCoeff]; field_simp; ring
 rcases le_total (1 / ((a + u) * (a + 1))) (2 * c) with F | F
 · have h := za1 (f := fun x => -g x) hu.2 (fun t C => (G t ⟨hu.1.trans C.1, C.2⟩).neg)
    fun t C => neg_nonneg.mpr <| mul_nonpos_of_nonneg_of_nonpos (by linarith [C.2]) <|
     sub_nonpos.mpr <| (one_div_le_one_div_of_le (mul_pos (by linarith [hu.1]) (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith [C.1]) (by positivity))).trans F
   simp only [g, chordGap_one, sub_self, mul_zero, neg_zero] at h; linarith
 · have h := za1 hu.1 (fun t C => G t ⟨C.1, C.2.trans hu.2⟩) fun t C =>
    mul_nonneg (by linarith [C.2, hu.2]) <| sub_nonneg.mpr <| F.trans <|
     one_div_le_one_div_of_le (mul_pos (by linarith [C.1]) (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith [C.2]) (by positivity))
   simp only [g, chordGap_zero, mul_zero, zero_mul, sub_self] at h; linarith
private lemma chordGap_nonneg {a u : ℝ} (ha : 0 < a) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ chordGap a u :=
 (mul_nonneg (mul_nonneg (parabCoeff_pos ha).le hu.1) (sub_nonneg.mpr hu.2)).trans
  (chordGap_ge_parab ha hu)
private lemma chordGap_pos {a u : ℝ} (ha : 0 < a) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < chordGap a u :=
 (mul_pos (mul_pos (parabCoeff_pos ha) hu0) (sub_pos.mpr hu1)).trans_le
  (chordGap_ge_parab ha ⟨hu0.le, hu1.le⟩)

/-- Algebraic equivalence `1 - h_2(K / (2 K + 1)) = Delta_K(K / (2 K + 1)) / ln 2` for every
positive integer `K >= 1`. -/
theorem binarySupremum_eq_chordGap (K : ℕ) (hK : 1 ≤ K) :
    binarySupremum K = chordGap (K : ℝ) ((K : ℝ) / (2 * (K : ℝ) + 1)) / Real.log 2 := by
 have C : (0 : ℝ) < K := Nat.cast_pos.mpr hK; unfold binarySupremum binaryEntropy chordGap
 rw [show 1 - (K : ℝ) / (2 * K + 1) = (K + 1) / (2 * K + 1) by field_simp; ring,
  show (K : ℝ) + K / (2 * K + 1) = 2 * K * (K + 1) / (2 * K + 1) by field_simp; ring,
  Real.log_div C.ne' (by positivity), Real.log_div (by positivity) (by positivity),
  Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
  Real.log_mul two_ne_zero C.ne']
 have := log_two_ne_zero; field_simp; ring
private lemma binarySupremum_eq_binaryNat (K : ℕ) (hK : 1 ≤ K) :
    binarySupremum K = binaryNat (K : ℝ) / Real.log 2 := binarySupremum_eq_chordGap K hK

/-- Explicit `K = 1` evaluation `binarySupremum 1 = 5 / 3 - log_2 3`. -/
theorem binarySupremum_one :
    binarySupremum 1 = 5 / 3 - Real.log 3 / Real.log 2 := by
 rw [binarySupremum_eq_chordGap 1 le_rfl]; unfold chordGap; norm_num
 rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
 have := log_two_ne_zero; push_cast; field_simp; ring
private lemma chordGap_binary_quad {K v : ℝ} (hK : 1 ≤ K) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    binaryNat K + binarySlope K * (v - K / (2 * K + 1)) -
        (v - K / (2 * K + 1)) ^ 2 / (2 * K ^ 2) ≤ chordGap K v ∧
    chordGap K v ≤
      binaryNat K + binarySlope K * (v - K / (2 * K + 1)) -
        (v - K / (2 * K + 1)) ^ 2 / (2 * (K + 1) ^ 2) := by
 have C : 1 / (K + K / (2 * K + 1)) - Real.log (1 + 1 / K) = binarySlope K := by
  unfold binarySlope; congr 1; field_simp; ring
 have h := chordGap_strong_concave (u₀ := K / (2 * K + 1)) (show 0 < K by positivity)
  ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩ hv
 rwa [C] at h
private lemma za5 {K : ℝ} (hK : 1 ≤ K) :
 K ^ 2 * binarySlope K ^ 2 / 2 ≤ spechtNat K - binaryNat K ∧
 spechtNat K - binaryNat K ≤ (K + 1) ^ 2 * binarySlope K ^ 2 / 2 := by
 have C : 0 < K := by positivity
 set m := binarySlope K; set u := K / (2 * K + 1)
 have G := binarySlope_pos hK; have D := (binarySlope_bounds hK).2.2
 constructor
 · have F : u + K ^ 2 * m ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, le_of_lt <|
    (add_lt_add_right (mul_lt_mul_of_pos_left D (by positivity)) u).trans <| by
     rw [add_comm]; dsimp only [u]; field_simp; nlinarith⟩
   have J := (chordGap_binary_quad hK F).1; rw [add_sub_cancel_left] at J
   linarith [chordGap_le_spechtNat C F,
    show m * (K ^ 2 * m) - (K ^ 2 * m) ^ 2 / (2 * K ^ 2) = K ^ 2 * m ^ 2 / 2 by field_simp; ring]
 · have N := (chordGap_binary_quad hK
    ⟨(spechtOptU_mem_Ioo C).1.le, (spechtOptU_mem_Ioo C).2.le⟩).2
   rw [chordGap_spechtOptU C] at N; set d := spechtOptU K - u
   linarith [show 0 ≤ (d - (K + 1) ^ 2 * m) ^ 2 / (2 * (K + 1) ^ 2) by positivity,
    show m * d - d ^ 2 / (2 * (K + 1) ^ 2) =
     (K + 1) ^ 2 * m ^ 2 / 2 - (d - (K + 1) ^ 2 * m) ^ 2 / (2 * (K + 1) ^ 2) by field_simp; ring]
private lemma binaryNat_lt_spechtNat {K : ℝ} (hK : 1 ≤ K) : binaryNat K < spechtNat K := by
 have := binarySlope_pos hK
 linarith [(za5 hK).1, show 0 < K ^ 2 * binarySlope K ^ 2 / 2 by positivity]
private lemma za6 {a : ℝ} (ha : 0 < a) :
 2 * chordGap a (1 / 2) = Real.log (1 + 1 / (4 * a * (a + 1))) := by
 unfold chordGap
 rw [show 1 + 1 / (4 * a * (a + 1)) = (a + 1 / 2) ^ 2 / (a * (a + 1)) by field_simp; ring,
  Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_mul ha.ne' (by positivity)]
 push_cast; ring
private lemma binaryNat_gt {K : ℝ} (hK : 1 ≤ K) :
    1 / (2 * (2 * K + 1) ^ 2) < binaryNat K := by
 have F : 0 < K := by positivity
 have G := (log_one_add_inv_series_bounds (show 0 < 4 * K * (K + 1) by positivity)).1
 have S : 1 / (8 * K ^ 2 + 8 * K + 1) < chordGap K (1 / 2) := by
  have : 0 < 2 / (3 * (2 * (4 * K * (K + 1)) + 1) ^ 3) := by positivity
  rw [show 2 * (4 * K * (K + 1)) + 1 = 8 * K ^ 2 + 8 * K + 1 by ring] at G this
  linarith [za6 F, show 2 / (8 * K ^ 2 + 8 * K + 1) = 2 * (1 / (8 * K ^ 2 + 8 * K + 1)) by ring]
 set u := K / (2 * K + 1); set C := binarySlope K; set D := 2 / (2 * K + 1) - Real.log (1 + 1 / K)
 have Y : 1 / 2 - u = 1 / (2 * (2 * K + 1)) := by simp only [u]; field_simp; ring
 have P : 0 < 1 / 2 - u := by rw [Y]; positivity
 have N := za1 (show u ≤ 1 / 2 by linarith)
  (f := fun t => C * (t - u) + (D - C) * (t - u) ^ 2 / (2 * (1 / 2 - u)) - chordGap K t)
  (f' := fun t => C + (D - C) * (t - u) / (1 / 2 - u) - (1 / (K + t) - Real.log (1 + 1 / K)))
  (fun t J => (((((hasDerivAt_id' t).sub_const u).const_mul C).add
   (((((hasDerivAt_id' t).sub_const u).pow 2).const_mul (D - C)).div_const _)).sub
   (hasDerivAt_chordGap F (by linarith [J.1, show 0 < u by positivity]))).congr_deriv
   (by field_simp [P.ne']; ring))
  fun t J => by
   have W : 0 < K + u := by positivity
   have Q : 0 < K + t := by linarith [J.1]
   rw [show C + (D - C) * (t - u) / (1 / 2 - u) - (1 / (K + t) - Real.log (1 + 1 / K)) =
    (t - u) * (1 / 2 - t) / ((K + u) * (K + 1 / 2) * (K + t)) by
    simp only [C, D, binarySlope, u]; field_simp; ring]
   exact div_nonneg (mul_nonneg (by linarith [J.1]) (by linarith [J.2])) (by positivity)
 simp only [sub_self, mul_zero, zero_pow two_ne_zero, zero_div, add_zero] at N
 have V : C * (1 / 2 - u) + (D - C) * (1 / 2 - u) ^ 2 / (2 * (1 / 2 - u)) <
   1 / (4 * (2 * K + 1) ^ 4) := by
  rw [show C * (1 / 2 - u) + (D - C) * (1 / 2 - u) ^ 2 / (2 * (1 / 2 - u)) =
   (C + D) / (4 * (2 * K + 1)) by dsimp only [u]; field_simp; ring]
  have X : C + D < 1 / (2 * K + 1) ^ 3 := by
   linarith [(binarySlope_bounds hK).2.2, (log_one_add_inv_series_bounds F).1,
    show 5 / (3 * (2 * K + 1) ^ 3) - 2 / (3 * (2 * K + 1) ^ 3) = 1 / (2 * K + 1) ^ 3 by
     field_simp; ring]
  exact (div_lt_div_of_pos_right X (by positivity)).trans_eq (by field_simp)
 have Z : 1 / (2 * (2 * K + 1) ^ 2) + 1 / (4 * (2 * K + 1) ^ 4) ≤ 1 / (8 * K ^ 2 + 8 * K + 1) := by
  field_simp; nlinarith [sq_nonneg (K - 1)]
 unfold binaryNat; linarith
private lemma spechtNat_pos {a : ℝ} (ha : 0 < a) : 0 < spechtNat a := by
 rw [← chordGap_spechtOptU ha]
 exact chordGap_pos ha (spechtOptU_mem_Ioo ha).1 (spechtOptU_mem_Ioo ha).2
private lemma spechtNat_lt_inv_eight_sq {a : ℝ} (ha1 : 1 ≤ a) :
    spechtNat a < 1 / (8 * a ^ 2) := by
 have J : 0 < a := by positivity
 obtain ⟨S, G⟩ := log_one_add_inv_series_bounds J; set L := Real.log (1 + 1 / a)
 have C : 2 / (2 * a + 1) < L := by linarith [show 0 < 2 / (3 * (2 * a + 1) ^ 3) by positivity]
 have N : 0 < L := lt_trans (by positivity) C
 have Z := (chordGap_specht_sandwich J ⟨by norm_num, by norm_num⟩ (u := 1 / 2)).2
 have P : chordGap a (1 / 2) < 1 / (8 * a * (a + 1)) := by
  linarith [za6 J, za3 (show 0 < 4 * a * (a + 1) by positivity),
   show 1 / (4 * a * (a + 1)) = 2 * (1 / (8 * a * (a + 1))) by field_simp; ring]
 have D : 1 / 2 - spechtOptU a = ((2 * a + 1) * L - 2) / (2 * L) := by
  unfold spechtOptU; change 1 / 2 - (1 / L - a) = _; field_simp; ring
 have Q : 0 < 1 / 2 - spechtOptU a := by
  rw [D]; refine div_pos (sub_pos.mpr ?_) (by positivity)
  simpa [mul_div_cancel₀ (2 : ℝ) (show 2 * a + 1 ≠ 0 by positivity)] using
   mul_lt_mul_of_pos_left C (show 0 < 2 * a + 1 by positivity)
 have F : 1 / 2 - spechtOptU a < 1 / (2 * (2 * a + 1)) := by
  rw [D, div_lt_div_iff₀ (by positivity) (by positivity)]
  have X := mul_lt_mul_of_pos_left G (show 0 < (2 * a + 1) * (2 * (2 * a + 1)) by positivity)
  have Y : (2 * a + 1) * (2 * (2 * a + 1)) * (2 / (2 * a + 1) + 2 / (3 * (2 * a + 1) ^ 3) +
    2 / (5 * (2 * a + 1) ^ 3 * (4 * a * (a + 1)))) - 2 * (2 * (2 * a + 1)) ≤
    2 * (2 / (2 * a + 1)) := by
   field_simp; nlinarith [show 0 < 2 * a + 1 by positivity]
  linarith
 have V : (1 / 2 - spechtOptU a) ^ 2 / (2 * a ^ 2) ≤ 1 / (8 * a ^ 2 * (a + 1)) := by
  have W : (1 / 2 - spechtOptU a) ^ 2 ≤ 1 / (4 * (a + 1)) := (sq_le_sq' (by linarith) F.le).trans
   (by rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  exact (div_le_div_of_nonneg_right W (by positivity)).trans_eq (by field_simp; ring)
 linarith [show 1 / (8 * a * (a + 1)) + 1 / (8 * a ^ 2 * (a + 1)) = 1 / (8 * a ^ 2) by field_simp]
private lemma za7 {a : ℝ} (ha : 0 < a) :
 HasDerivAt spechtNat
   (-((1 - a * Real.log (1 + 1 / a)) / (a * Real.log (1 + 1 / a))) * parabCoeff a) a := by
 have hτ := za4 ha
 have F : HasDerivAt (fun x : ℝ => 1 + 1 / x) (-(a ^ 2)⁻¹) a := by
  simpa only [one_div] using (hasDerivAt_inv ha.ne').const_add 1
 have D : HasDerivAt (fun x : ℝ => x * Real.log (1 + 1 / x)) (parabCoeff a) a :=
  ((hasDerivAt_id' a).mul (F.log (by positivity))).congr_deriv
   (by unfold parabCoeff; field_simp; ring)
 refine ((D.sub_const 1).sub (D.log hτ.1.ne')).congr_deriv ?_
 change parabCoeff a - parabCoeff a / _ = _
 set G := a * Real.log (1 + 1 / a); have C : G ≠ 0 := hτ.1.ne'; field_simp [C]; ring
private lemma spechtNat_strictAntiOn : StrictAntiOn spechtNat (Set.Ioi 0) :=
 strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun _ ha => (za7 ha).continuousAt.continuousWithinAt)
  fun a ha => by
   rw [interior_Ioi] at ha; rw [(za7 ha).deriv]; rw [neg_mul, neg_lt_zero]
   exact mul_pos (div_pos (sub_pos.mpr (za4 ha).2) (za4 ha).1) (parabCoeff_pos ha)
private lemma spechtNat_step_drop {K : ℝ} (hK : 1 ≤ K) :
    1 / (2 * (K + 2) ^ 2 * (2 * K + 3)) < spechtNat K - spechtNat (K + 1) := by
 set C := 2 * (K + 2) ^ 2 * (2 * K + 3)
 have h := za0 (show K < K + 1 by linarith) (f := fun a => -spechtNat a - (a - K) / C)
  (f' := fun a => (1 - a * Real.log (1 + 1 / a)) / (a * Real.log (1 + 1 / a)) * parabCoeff a -
   1 / C)
  (fun a F => ((za7 (by linarith [F.1])).neg.sub
   (((hasDerivAt_id' a).sub_const K).div_const C)).congr_deriv (by ring))
  fun a F => by
   have J : 1 ≤ a := hK.trans F.1.le; have D : 0 < a := by positivity
   have hτ := za4 D; obtain ⟨N, G⟩ := log_one_add_inv_series_bounds D
   have Q : 1 / ((a + 1) * (2 * a + 1)) < parabCoeff a := by
    unfold parabCoeff; linarith [show 0 < 2 / (3 * (2 * a + 1) ^ 3) by positivity,
     show 2 / (2 * a + 1) - 1 / (a + 1) = 1 / ((a + 1) * (2 * a + 1)) by field_simp; ring]
   have S : 1 / (2 * (a + 1)) < (1 - a * Real.log (1 + 1 / a)) / (a * Real.log (1 + 1 / a)) := by
    refine lt_trans ?_ ((lt_div_iff₀ hτ.1).mpr (mul_lt_of_lt_one_right (by linarith [hτ.2]) hτ.2))
    linarith [mul_lt_mul_of_pos_left G D, show a * (2 / (2 * a + 1) + 2 / (3 * (2 * a + 1) ^ 3) +
      2 / (5 * (2 * a + 1) ^ 3 * (4 * a * (a + 1)))) < 1 - 1 / (2 * (a + 1)) by
      field_simp; nlinarith [sq_nonneg (a - 1)]]
   have V : 1 / C ≤ 1 / (2 * (a + 1) ^ 2 * (2 * a + 1)) :=
    one_div_le_one_div_of_le (by positivity) (by
     refine mul_le_mul (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) (by linarith [F.2]))
      zero_le_two) (by linarith [F.2]) (by positivity) (by positivity))
   have P := mul_lt_mul'' S Q (by positivity) (by positivity)
   rw [show 1 / (2 * (a + 1)) * (1 / ((a + 1) * (2 * a + 1))) =
    1 / (2 * (a + 1) ^ 2 * (2 * a + 1)) by field_simp] at P
   linarith
 simp only [sub_self, zero_div, sub_zero, add_sub_cancel_left] at h; linarith
private lemma spechtNat_step_gt_four_gap {K : ℝ} (hK : 1 ≤ K) :
    4 * (spechtNat K - binaryNat K) < spechtNat K - spechtNat (K + 1) := by
 have C := binarySlope_pos hK; have : 0 < 5 / (3 * (2 * K + 1) ^ 3) := by positivity
 have D : spechtNat K - binaryNat K < (K + 1) ^ 2 * (5 / (3 * (2 * K + 1) ^ 3)) ^ 2 / 2 :=
  (za5 hK).2.trans_lt <| div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
   (sq_lt_sq' (by linarith) (binarySlope_bounds hK).2.2) (by positivity)) two_pos
 have G : 3 * ((K + 1) ^ 2 * (5 / (3 * (2 * K + 1) ^ 3)) ^ 2 / 2) ≤
   1 / (2 * (2 * K + 1) ^ 2) - 1 / (8 * (K + 1) ^ 2) := by
  field_simp; set t := K - 1; have J : 0 ≤ t := by linarith
  have F : 0 < (2 * K + 1) ^ 2 := by positivity
  suffices 200 * (K + 1) ^ 4 ≤ 6 * (4 * K + 3) * (2 * K + 1) ^ 4 by nlinarith
  rw [show K = t + 1 by ring]
  linarith [show 6 * (4 * (t + 1) + 3) * (2 * (t + 1) + 1) ^ 4 - 200 * (t + 1 + 1) ^ 4 =
   384 * t ^ 5 + 2776 * t ^ 4 + 7616 * t ^ 3 + 9456 * t ^ 2 + 4616 * t + 202 by ring,
   show (0 : ℝ) ≤ 384 * t ^ 5 + 2776 * t ^ 4 + 7616 * t ^ 3 + 9456 * t ^ 2 + 4616 * t + 202 by
    positivity]
 linarith [binaryNat_gt hK, spechtNat_lt_inv_eight_sq (show 1 ≤ K + 1 by linarith)]

/-! ## Section 2: Boundary-Chain Duality, Finite-Block Bound, Drift, and Specht Bound -/
private lemma zb0 {M σ : ℕ} (π : Fin M → Fin σ) : ∑ s : Fin σ, spreadFreq π s = M := by
 simpa [spreadFreq] using (Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ)
  (t := Finset.univ) fun _ _ => Finset.mem_univ _).symm
private lemma zb1 {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) {r : ℕ} (hr : M ≤ r) :
 spreadPrefixCount π s r = spreadFreq π s := by
 unfold spreadPrefixCount spreadFreq; congr 1; ext i; simp [i.2.trans_le hr]
private lemma zb2 {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) :
    Monotone (spreadPrefixCount π s) := fun _ _ h =>
 Finset.card_le_card fun _ hi => by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨hi.1.trans_le h, hi.2⟩
private lemma spreadPrefixCount_le_freq {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) (r : ℕ) :
    spreadPrefixCount π s r ≤ spreadFreq π s :=
 zb1 π s (le_max_left M r) ▸ zb2 π s (le_max_right M r)
private lemma zb3 {n r : ℕ} (hr : r ≤ n) :
 (Finset.univ.filter (fun i : Fin n => i.1 < r)).card = r := by
 refine (Finset.card_bij (s := Finset.univ.filter fun i : Fin n => i.1 < r)
  (t := Finset.range r) (fun i _ => i.1)
  (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2) (fun _ _ _ _ => Fin.ext)
  fun j C => ⟨⟨j, (Finset.mem_range.mp C).trans_le hr⟩,
   Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp C⟩, rfl⟩).trans
  (Finset.card_range r)
private lemma spreadPrefixCount_sum {M σ : ℕ} (π : Fin M → Fin σ) {r : ℕ} (hr : r ≤ M) :
    ∑ s : Fin σ, spreadPrefixCount π s r = r := by
 refine (Eq.trans ?_ (Finset.card_eq_sum_card_fiberwise (f := π)
  (s := Finset.univ.filter fun i : Fin M => i.1 < r) (t := Finset.univ)
  fun _ _ => Finset.mem_univ _).symm).trans (zb3 hr)
 exact Finset.sum_congr rfl fun _ _ => by unfold spreadPrefixCount; rw [Finset.filter_filter]
private lemma zb4 {N : ℕ} {P : ℕ → Prop} [DecidablePred P] (hd : ∀ i j, i ≤ j → P j → P i) :
    (Finset.range N).filter P = Finset.range ((Finset.range N).filter P).card :=
 Finset.eq_of_subset_of_card_le (fun j hj => by
  obtain ⟨hjN, hP⟩ := Finset.mem_filter.mp hj; rw [Finset.mem_range] at hjN ⊢
  have := Finset.card_le_card (s := Finset.range (j + 1)) (t := (Finset.range N).filter P)
   fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (by have := Finset.mem_range.mp hi; omega),
    hd i j (by have := Finset.mem_range.mp hi; omega) hP⟩
  rw [Finset.card_range] at this; exact this) (by rw [Finset.card_range])
private lemma zb5 {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) {t : ℕ}
 (ht : t < spreadFreq π s) : spreadSlot π s t < M := by
 have C : 0 < M := Nat.pos_of_ne_zero fun h => by subst h; simp [spreadFreq] at ht
 simpa [spreadSlot] using Finset.card_lt_card (Finset.ssubset_iff_of_subset
  (Finset.filter_subset _ _) |>.mpr ⟨M - 1, Finset.mem_range.mpr (by omega), by
   simp [Nat.sub_add_cancel C, zb1 π s le_rfl, ht]⟩)
private lemma zb6 {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) {t r : ℕ} (hr : r ≤ M) :
 r ≤ spreadSlot π s t ↔ spreadPrefixCount π s r ≤ t := by
 rcases r with _ | r
 · simp [spreadPrefixCount]
 · have C : (Finset.range M).filter (fun j => spreadPrefixCount π s (j + 1) ≤ t) =
     Finset.range (spreadSlot π s t) :=
    zb4 fun i j h => (zb2 π s (Nat.add_le_add_right h 1)).trans
   have : r ∈ Finset.range (spreadSlot π s t) ↔
     r ∈ (Finset.range M).filter (fun j => spreadPrefixCount π s (j + 1) ≤ t) := by rw [C]
   simp only [Finset.mem_range, Finset.mem_filter, show r < M by omega, true_and] at this
   exact ⟨fun h => this.mp (by omega), fun h => by have := this.mpr h; omega⟩
private lemma zb7 {M σ : ℕ} {π : Fin M → Fin σ} (hM : 0 < M) (s : Fin σ)
 (hfs : 0 < spreadFreq π s) (z y : ℕ) :
 y ≤ spreadCoding π s z ↔ boundaryPre π s y ≤ z := by
 set f := spreadFreq π s
 have J := zb5 π s (Nat.mod_lt z hfs); have C := Nat.mod_lt y hM; have G := Nat.mod_lt z hfs
 have N := spreadPrefixCount_le_freq π s (y % M)
 have P := (Nat.div_add_mod' y M).symm; have Q := (Nat.div_add_mod' z f).symm
 change y ≤ z / f * M + spreadSlot π s (z % f) ↔ y / M * f + spreadPrefixCount π s (y % M) ≤ z
 rcases lt_trichotomy (y / M) (z / f) with h | h | h
 · have D : (y / M + 1) * M ≤ z / f * M := Nat.mul_le_mul_right M h
   have F : (y / M + 1) * f ≤ z / f * f := Nat.mul_le_mul_right f h
   rw [add_mul, one_mul] at D F; exact iff_of_true (by omega) (by omega)
 · rw [show y ≤ z / f * M + spreadSlot π s (z % f) ↔ y % M ≤ spreadSlot π s (z % f) by
    rw [← h]; omega, show y / M * f + spreadPrefixCount π s (y % M) ≤ z ↔
    spreadPrefixCount π s (y % M) ≤ z % f by rw [h]; omega]
   exact zb6 π s C.le
 · have D : (z / f + 1) * M ≤ y / M * M := Nat.mul_le_mul_right M h
   have F : (z / f + 1) * f ≤ y / M * f := Nat.mul_le_mul_right f h
   rw [add_mul, one_mul] at D F; change spreadSlot π s (z % f) < M at J
   exact iff_of_false (by omega) (by omega)
private lemma zb8 {M σ b K : ℕ} {π : Fin M → Fin σ} (hv : ValidPeriodSpread b K M σ π)
 (s : Fin σ) {x : ℕ} (hx : x ∈ Finset.Ico (K * M) (b * (K * M))) :
 b ^ spreadEmitCount b K π s x * (K * spreadFreq π s) ≤ x ∧
 x < b ^ (spreadEmitCount b K π s x + 1) * (K * spreadFreq π s) := by
 obtain ⟨N, G, _, _, F⟩ := hv
 have D : spreadFreq π s ≤ M := (Finset.single_le_sum (f := spreadFreq π)
  (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans_eq (zb0 π)
 have C : 0 < K * spreadFreq π s := Nat.mul_pos G (F s)
 have J : 0 < x / (K * spreadFreq π s) :=
  Nat.div_pos ((Nat.mul_le_mul_left K D).trans (Finset.mem_Ico.mp hx).1) C
 exact ⟨(Nat.le_div_iff_mul_le C).mp (Nat.pow_log_le_self b J.ne'),
  (Nat.div_lt_iff_lt_mul C).mp (Nat.lt_pow_succ_log_self (by omega) _)⟩
private lemma zb9 {M σ b K : ℕ} {π : Fin M → Fin σ} (hv : ValidPeriodSpread b K M σ π)
 (s : Fin σ) {x : ℕ} (hx : x ∈ Finset.Ico (K * M) (b * (K * M))) :
 spreadStep b K π s x ∈ Finset.Ico (K * M) (b * (K * M)) := by
 have ⟨hb, _, _, _, hfp⟩ := hv; obtain ⟨F, D⟩ := zb8 hv s hx
 set k := spreadEmitCount b K π s x; set z := x / b ^ k
 have C : 0 < b ^ k := Nat.pow_pos (by omega)
 have G : K ≤ z / spreadFreq π s := (Nat.le_div_iff_mul_le (hfp s)).mpr
  ((Nat.le_div_iff_mul_le C).mpr (by rwa [mul_comm]))
 have J : (z / spreadFreq π s + 1) * M ≤ b * K * M := Nat.mul_le_mul_right M <|
  (Nat.div_lt_iff_lt_mul (hfp s)).mpr <| by
   have : z < b * (K * spreadFreq π s) := (Nat.div_lt_iff_lt_mul C).mpr
    (by rw [pow_succ'] at D; linarith)
   linarith
 have N := zb5 π s (Nat.mod_lt z (hfp s))
 exact Finset.mem_Ico.mpr ⟨(Nat.mul_le_mul_right M G).trans (Nat.le_add_right _ _),
  by change z / spreadFreq π s * M + _ < _; linarith⟩
private lemma boundaryPre_sum {M σ : ℕ} (π : Fin M → Fin σ) (hM : 0 < M) (y : ℕ) :
    ∑ s : Fin σ, boundaryPre π s y = y := by
 simp only [boundaryPre, Finset.sum_add_distrib, ← Finset.mul_sum, zb0,
  spreadPrefixCount_sum π (Nat.mod_lt y hM).le, mul_comm (y / M) M, Nat.div_add_mod]
private lemma boundaryPre_bounds {M σ b K : ℕ} {π : Fin M → Fin σ}
    (hv : ValidPeriodSpread b K M σ π) (s : Fin σ) {y : ℕ}
    (hy : y ∈ Finset.Ico (K * M) (b * (K * M))) :
    K * spreadFreq π s ≤ boundaryPre π s y ∧
    boundaryPre π s y ≤ b * (K * spreadFreq π s) ∧
    boundaryPre π s y ≤ y ∧
    boundaryPre π s y < b * (K * M) := by
 have D := hv.2.2.1; rw [Finset.mem_Ico] at hy
 have F : K ≤ y / M := (Nat.le_div_iff_mul_le D).mpr hy.1
 have G := Nat.mul_le_mul_right (spreadFreq π s)
  ((Nat.div_lt_iff_lt_mul D).mpr (show y < b * K * M by linarith))
 have J := spreadPrefixCount_le_freq π s (y % M)
 have C : boundaryPre π s y ≤ y := (Finset.single_le_sum (f := fun t => boundaryPre π t y)
  (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans_eq (boundaryPre_sum π D y)
 exact ⟨(Nat.mul_le_mul_right _ F).trans (Nat.le_add_right _ _),
  by unfold boundaryPre; linarith, C, C.trans_lt hy.2⟩
private lemma boundaryNext_spec {M σ b K : ℕ} {π : Fin M → Fin σ}
    (hv : ValidPeriodSpread b K M σ π) (s : Fin σ) {y : ℕ}
    (hy : y ∈ Finset.Ico (K * M) (b * (K * M))) :
    boundaryNext b K π s y ∈ Finset.Ico (K * M) (b * (K * M)) ∧
    (∀ j : ℕ, j < boundaryShift b K π s y → b ^ j * boundaryPre π s y < K * M) := by
 have ⟨hb, hK, hM, _, hfp⟩ := hv; obtain ⟨N, _, _, J⟩ := boundaryPre_bounds hv s hy
 set L := K * M; set z := boundaryPre π s y; set C := boundaryShift b K π s y
 have P : 0 < z := (Nat.mul_pos hK (hfp s)).trans_le N; have S : 0 < L := Nat.mul_pos hK hM
 have Q : (Finset.range L).filter (fun j => b ^ j * z < L) = Finset.range C :=
  zb4 fun i j h => lt_of_le_of_lt (Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by omega) h))
 have D : ∀ j < C, b ^ j * z < L := fun j W => by
  have := Finset.mem_range.mpr W; rw [← Q, Finset.mem_filter] at this; exact this.2
 have G : C < L := by
  by_contra h; have Y := D (L - 1) (by omega)
  have X : L ≤ b ^ (L - 1) * z := le_trans (by have := @Nat.lt_two_pow_self (L - 1); omega)
   ((Nat.pow_le_pow_left hb _).trans (Nat.le_mul_of_pos_right _ P))
  omega
 have F : L ≤ b ^ C * z := by
  by_contra h
  have : C ∈ (Finset.range L).filter (fun j => b ^ j * z < L) :=
   Finset.mem_filter.mpr ⟨Finset.mem_range.mpr G, by omega⟩
  rw [Q, Finset.mem_range] at this; omega
 refine ⟨Finset.mem_Ico.mpr ⟨F, ?_⟩, D⟩
 change b ^ C * z < b * L
 rcases eq_or_lt_of_le (Nat.zero_le C) with V | Z
 · simpa [← V] using J
 · rw [show C = C - 1 + 1 by omega, pow_succ', mul_assoc]
   exact Nat.mul_lt_mul_of_pos_left (D (C - 1) (by omega)) (by omega)
private lemma zba {M σ b K : ℕ} {π : Fin M → Fin σ} (hv : ValidPeriodSpread b K M σ π)
 (s : Fin σ) {x y : ℕ} (hx : x ∈ Finset.Ico (K * M) (b * (K * M)))
 (hy : y ∈ Finset.Ico (K * M) (b * (K * M))) :
 spreadEmitCount b K π s x + (if y ≤ spreadStep b K π s x then 1 else 0) =
   boundaryShift b K π s y + (if boundaryNext b K π s y ≤ x then 1 else 0) := by
 have ⟨hb, _, hM, _, hfp⟩ := hv; obtain ⟨G, X⟩ := zb8 hv s hx
 obtain ⟨J, Q, _, _⟩ := boundaryPre_bounds hv s hy; obtain ⟨D, F⟩ := boundaryNext_spec hv s hy
 rw [Finset.mem_Ico] at hx hy D
 set k := spreadEmitCount b K π s x; set j := boundaryShift b K π s y
 set z := boundaryPre π s y; set Ls := K * spreadFreq π s
 have S : y ≤ spreadStep b K π s x ↔ b ^ k * z ≤ x := by
  rw [spreadStep, zb7 hM s (hfp s), Nat.le_div_iff_mul_le (Nat.pow_pos (by omega)), mul_comm]
 have W : j ≤ k + 1 := by
  by_contra h; have := F (k + 1) (by omega); have := Nat.mul_le_mul_left (b ^ (k + 1)) J; omega
 have C : b ^ j * z ≤ b ^ (j + 1) * Ls := by
  simpa [pow_succ', mul_assoc, mul_left_comm] using Nat.mul_le_mul_left (b ^ j) Q
 have P : k ≤ j + 1 := by
  by_contra h
  have V := (Nat.mul_le_mul_right Ls (Nat.pow_le_pow_right (by omega) (show j + 2 ≤ k by omega)))
   |>.trans G
  have c : b * (K * M) ≤ b ^ (j + 2) * Ls := by
   simpa [pow_succ', mul_assoc] using Nat.mul_le_mul_left b (D.1.trans C)
  omega
 change k + _ = j + (if b ^ j * z ≤ x then 1 else 0)
 rcases eq_or_lt_of_le P with N | V
 · rw [if_neg (mt S.mp (by
    rw [N, pow_succ', mul_assoc]
    exact not_le_of_gt (hx.2.trans_le (Nat.mul_le_mul_left b D.1)))),
    if_pos (by rw [← N] at C; exact C.trans G), N]
 · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp V) with N | Z
   · by_cases h : b ^ j * z ≤ x <;> simp [S, N, h]
   · have Y : j = k + 1 := by omega
     rw [if_pos (S.mpr ((F k (by omega)).trans_le hx.1).le), Y,
      if_neg (by have := Nat.mul_le_mul_left (b ^ (k + 1)) J; omega)]

/-- Existence of a stationary distribution `nu` of the boundary Markov chain on `[K M, b K M)` via
Cesaro averaging and sequential compactness of `[0, 1] ^ S`. -/
theorem exists_boundaryStationary {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (q : Fin σ → ℝ)
    (hv : ValidPeriodSpread b K M σ π) (hq : ValidSource q) :
    ∃ ν : ℕ → ℝ, IsBoundaryStationary b K π q ν := by
 set L := K * M; set S := Finset.Ico L (b * L)
 have Q : L ∈ S := Finset.mem_Ico.mpr ⟨le_rfl, by
  have : 0 < L := Nat.mul_pos hv.2.1 hv.2.2.1; nlinarith [hv.1]⟩
 let W : ℕ → ℕ → ℝ := fun y y' =>
  ∑ s ∈ Finset.univ.filter (fun s => boundaryNext b K π s y = y'), q s
 have V : ∀ y y', 0 ≤ W y y' := fun _ _ => Finset.sum_nonneg fun s _ => (hq.1 s).le
 have X : ∀ y ∈ S, ∑ y' ∈ S, W y y' = 1 := fun y F =>
  (Finset.sum_fiberwise_of_maps_to (fun s _ => (boundaryNext_spec hv s F).1) q).trans hq.2
 let D : ℕ → ℕ → ℝ := Nat.rec (fun y => if y = L then 1 else 0)
  fun _ m y' => if y' ∈ S then ∑ y ∈ S, m y * W y y' else 0
 have hμ : ∀ t, (∀ y ∈ S, 0 ≤ D t y) ∧ ∑ y ∈ S, D t y = 1 := fun t => by
  induction t with
  | zero => exact ⟨fun _ _ => by dsimp [D]; split_ifs <;> norm_num, by simp [D, Q]⟩
  | succ t ih =>
   refine ⟨fun y' C => by
    change 0 ≤ if y' ∈ S then _ else 0; rw [if_pos C]
    exact Finset.sum_nonneg fun y F => mul_nonneg (ih.1 y F) (V y y'), ?_⟩
   rw [Finset.sum_congr rfl fun y' C => (if_pos C : D (t + 1) y' = _), Finset.sum_comm]
   simp_rw [← Finset.mul_sum]; rw [Finset.sum_congr rfl fun y F => by rw [X y F, mul_one], ih.2]
 have hμ1 : ∀ t, ∀ y ∈ S, D t y ≤ 1 := fun t y F =>
  (hμ t).2 ▸ Finset.single_le_sum (fun z c => (hμ t).1 z c) F
 let A : ℕ → S → ℝ := fun N z => ((N : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (N + 1), D t z.1
 obtain ⟨G, hνm, J, hφ, g⟩ := (isCompact_univ_pi fun _ : S => isCompact_Icc).tendsto_subseq
  (x := A) fun N z _ => ⟨mul_nonneg (by positivity)
   (Finset.sum_nonneg fun t _ => (hμ t).1 z.1 z.2), (inv_mul_le_iff₀ (by positivity)).mpr <| by
    rw [mul_one]; exact (Finset.sum_le_sum fun t _ => hμ1 t z.1 z.2).trans_eq (by simp)⟩
 let ν : ℕ → ℝ := fun y => if F : y ∈ S then G ⟨y, F⟩ else 0
 have Z : ∀ y (F : y ∈ S), Filter.Tendsto (fun k => A (J k) ⟨y, F⟩) Filter.atTop (nhds (ν y)) :=
  fun y F => by
   simp only [ν, dif_pos F]; exact ((continuous_apply ⟨y, F⟩).continuousAt.tendsto).comp g
 refine ⟨ν, fun y => by
   by_cases h : y ∈ S; · simpa [ν, h] using (hνm ⟨y, h⟩ trivial).1
   · simp [ν, h], fun _ h => dif_neg h, ?_, fun y' C => ?_⟩
 · rw [← Finset.sum_attach S ν]
   refine tendsto_nhds_unique (tendsto_finsetSum _ fun y _ => Z y.1 y.2)
    (tendsto_const_nhds.congr' <| Filter.Eventually.of_forall fun k => (?_ : _ = (1 : ℝ)).symm)
   simp only [A, ← Finset.mul_sum]; rw [Finset.sum_comm]
   simp_rw [Finset.sum_attach S, (hμ _).2]
   simp [inv_mul_cancel₀ (by positivity : (J k : ℝ) + 1 ≠ 0)]
 · have Y : ∀ N, (∑ y ∈ S.attach, A N y * W y.1 y') - A N ⟨y', C⟩ =
     (D (N + 1) y' - D 0 y') / ((N : ℝ) + 1) := fun N => by
    have : ∑ y ∈ S.attach, A N y * W y.1 y' =
      ((N : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (N + 1), D (t + 1) y' := by
     simp only [A, mul_assoc, ← Finset.mul_sum]; congr 1; simp_rw [Finset.sum_mul]
     rw [Finset.sum_comm]
     exact Finset.sum_congr rfl fun t _ =>
      (Finset.sum_attach S fun y => D t y * W y y').trans (if_pos C).symm
    rw [this, div_eq_inv_mul, ← mul_sub]; congr 1
    linarith [Finset.sum_range_succ' (fun t => D t y') (N + 1),
     Finset.sum_range_succ (fun t => D t y') (N + 1)]
   have c : Filter.Tendsto (fun k => (D (J k + 1) y' - D 0 y') / ((J k : ℝ) + 1))
     Filter.atTop (nhds 0) := squeeze_zero_norm (fun k => by
    have P : (0 : ℝ) < (J k : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos P]
    have l := (hμ (J k + 1)).1 y' C; have o := hμ1 (J k + 1) y' C
    have v := (hμ 0).1 y' C; have h4 := hμ1 0 y' C
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) P.le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
   have e := tendsto_nhds_unique ((tendsto_finsetSum S.attach fun y _ =>
    (Z y.1 y.2).mul_const (W y.1 y')).sub (Z y' C)) (by simpa only [Y] using c)
   rw [Finset.sum_attach S (fun y => ν y * W y y')] at e; linarith
private lemma boundaryStationary_expect {M σ b K : ℕ} {π : Fin M → Fin σ} {q : Fin σ → ℝ}
    {ν : ℕ → ℝ} (hv : ValidPeriodSpread b K M σ π)
    (hν : IsBoundaryStationary b K π q ν) (F : ℕ → ℝ) :
    ∑ y ∈ Finset.Ico (K * M) (b * (K * M)), ν y * ∑ s : Fin σ, q s * F (boundaryNext b K π s y) =
      ∑ y ∈ Finset.Ico (K * M) (b * (K * M)), ν y * F y := by
 set S := Finset.Ico (K * M) (b * (K * M))
 trans ∑ y ∈ S, ∑ y' ∈ S,
  ν y * (∑ s ∈ Finset.univ.filter (fun s => boundaryNext b K π s y = y'), q s) * F y'
 · refine Finset.sum_congr rfl fun y G => ?_
   rw [← Finset.sum_fiberwise_of_maps_to (fun s _ => (boundaryNext_spec hv s G).1)
    (fun s => q s * F (boundaryNext b K π s y)), Finset.mul_sum]
   refine Finset.sum_congr rfl fun y' _ => ?_
   rw [mul_assoc, Finset.sum_mul]; congr 1
   exact Finset.sum_congr rfl fun s D => by rw [(Finset.mem_filter.mp D).2]
 · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y' C => ?_
   rw [← Finset.sum_mul, hν.2.2.2 y' C]

/-- Exact boundary-drift rate identity: for every stationary distribution `nu` of the boundary
chain, `(log_2 b) * sum_y nu(y) sum_s q_s j_s(y) = H(q) + sum_y nu(y) D_KL(q || r(y))`. -/
theorem boundary_drift_rate_identity {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (q : Fin σ → ℝ)
    (ν : ℕ → ℝ) (hv : ValidPeriodSpread b K M σ π) (hq : ValidSource q)
    (hν : IsBoundaryStationary b K π q ν) :
    Real.log (b : ℝ) / Real.log 2 *
        (∑ y ∈ Finset.Ico (K * M) (b * (K * M)),
          ν y * ∑ s : Fin σ, q s * (boundaryShift b K π s y : ℝ)) =
      sourceEntropy q +
        ∑ y ∈ Finset.Ico (K * M) (b * (K * M)), ν y * boundaryLocalKL π q y := by
 set S := Finset.Ico (K * M) (b * (K * M))
 have V : (0 : ℝ) < b := Nat.cast_pos.mpr (by have := hv.1; omega)
 have C := log_two_ne_zero; rw [div_mul_eq_mul_div, div_eq_iff C, Finset.mul_sum]
 have G : ∀ y ∈ S, Real.log b * (ν y * ∑ s, q s * (boundaryShift b K π s y : ℝ)) =
   ν y * (∑ s, q s * Real.log (boundaryNext b K π s y : ℝ)) - ν y * Real.log y +
    ν y * (-(∑ s, q s * Real.log (q s)) + Real.log 2 * boundaryLocalKL π q y) := fun y N => by
  have J : (0 : ℝ) < y := Nat.cast_pos.mpr
   ((Nat.mul_pos hv.2.1 hv.2.2.1).trans_le (Finset.mem_Ico.mp N).1)
  have Q : ∀ s, q s * (Real.log b * (boundaryShift b K π s y : ℝ)) =
    q s * Real.log (boundaryNext b K π s y : ℝ) - q s * Real.log y - q s * Real.log (q s) +
     q s * Real.log (q s / ((boundaryPre π s y : ℝ) / y)) := fun s => by
   have D : (0 : ℝ) < boundaryPre π s y := Nat.cast_pos.mpr
    ((Nat.mul_pos hv.2.1 (hv.2.2.2.2 s)).trans_le (boundaryPre_bounds hv s N).1)
   have P : (boundaryNext b K π s y : ℝ) = (b : ℝ) ^ boundaryShift b K π s y * boundaryPre π s y :=
    by unfold boundaryNext; push_cast; rfl
   rw [P, Real.log_mul (by positivity) D.ne', Real.log_pow, Real.log_div (hq.1 s).ne'
    (by positivity), Real.log_div D.ne' J.ne']; ring
  rw [← mul_assoc, mul_comm (Real.log b), mul_assoc, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun s _ => by
   rw [← mul_assoc, mul_comm (Real.log b), mul_assoc, Q s]]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
  unfold boundaryLocalKL; rw [mul_div_cancel₀ _ C]; ring
 rw [Finset.sum_congr rfl G, Finset.sum_add_distrib, Finset.sum_sub_distrib,
  boundaryStationary_expect hv hν fun y => Real.log (y : ℝ), sub_self, zero_add]
 have F : ∑ y ∈ S, ν y = 1 := hν.2.2.1
 simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, F, one_mul]
 unfold sourceEntropy; rw [add_mul, div_mul_cancel₀ _ C, Finset.sum_mul]
 congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
private noncomputable def zbb {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (q : Fin σ → ℝ) :
    ℕ → ℕ → ℕ → ℝ
  | 0, x, y => if y ≤ x then 1 else 0
  | n + 1, x, y => ∑ s, q s * zbb b K π q n (spreadStep b K π s x) y
private lemma zbc {M σ b K : ℕ} (π : Fin M → Fin σ) {q : Fin σ → ℝ} (hq : ValidSource q)
 (n x y : ℕ) : 0 ≤ zbb b K π q n x y ∧ zbb b K π q n x y ≤ 1 := by
 induction n generalizing x with
 | zero => unfold zbb; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
 | succ n ih => exact ⟨Finset.sum_nonneg fun s _ => mul_nonneg (hq.1 s).le (ih _).1,
   (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ih _).2 (hq.1 s).le).trans
    (by simp [hq.2])⟩
private lemma boundaryLocalKL_nonneg {M σ b K : ℕ} {π : Fin M → Fin σ} {q : Fin σ → ℝ}
    (hv : ValidPeriodSpread b K M σ π) (hq : ValidSource q)
    {y : ℕ} (hy : y ∈ Finset.Ico (K * M) (b * (K * M))) :
    0 ≤ boundaryLocalKL π q y := by
 have D : (0 : ℝ) < y := Nat.cast_pos.mpr
  ((Nat.mul_pos hv.2.1 hv.2.2.1).trans_le (Finset.mem_Ico.mp hy).1)
 refine div_nonneg (le_trans (b := ∑ s, (q s - (boundaryPre π s y : ℝ) / y)) ?_
  (Finset.sum_le_sum fun s _ => ?_)) log_two_pos.le
 · simp_rw [Finset.sum_sub_distrib, hq.2, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum,
    boundaryPre_sum π hv.2.2.1 y, mul_inv_cancel₀ D.ne', sub_self, le_rfl]
 · have C := hq.1 s
   have F : (0 : ℝ) < (boundaryPre π s y : ℝ) / y := div_pos (Nat.cast_pos.mpr
    ((Nat.mul_pos hv.2.1 (hv.2.2.2.2 s)).trans_le (boundaryPre_bounds hv s hy).1)) D
   have G := Real.log_le_sub_one_of_pos (div_pos F C)
   rw [Real.log_div F.ne' C.ne'] at G; rw [Real.log_div C.ne' F.ne']
   have J := mul_le_mul_of_nonneg_left (by linarith only [G] :
    1 - ((boundaryPre π s y : ℝ) / y) / q s ≤
     Real.log (q s) - Real.log ((boundaryPre π s y : ℝ) / y)) C.le
   rwa [mul_sub, mul_one, mul_div_cancel₀ _ C.ne'] at J

/-- Boundary-chain finite-block sandwich and asymptotic duality (Szewczyk 2026, Section III,
Theorem 2, p. 4): for any valid period-`M` spread `pi`, positive source `q`, and stationary
boundary distribution `nu`, setting `R = sum_y nu(y) D_KL(q || r(y))`, every initial state
`x in [K M, b K M)` and every block length `n : Nat` satisfy
`|(log_2 b) * E_n(x) - n * (H(q) + R)| <= log_2 b`, hence `HasSpreadRedundancy b K pi q R` with
`0 <= R`, independent of both `x` and the choice of stationary distribution `nu`. -/
theorem boundary_chain_duality {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (q : Fin σ → ℝ)
    (ν : ℕ → ℝ) (hv : ValidPeriodSpread b K M σ π) (hq : ValidSource q)
    (hν : IsBoundaryStationary b K π q ν) :
    (∀ x ∈ Finset.Ico (K * M) (b * (K * M)), ∀ n : ℕ,
      |Real.log (b : ℝ) / Real.log 2 * spreadExpectedWords b K π q n x -
        (n : ℝ) * (sourceEntropy q +
          ∑ y ∈ Finset.Ico (K * M) (b * (K * M)), ν y * boundaryLocalKL π q y)| ≤
        Real.log (b : ℝ) / Real.log 2) ∧
    HasSpreadRedundancy b K π q
      (∑ y ∈ Finset.Ico (K * M) (b * (K * M)), ν y * boundaryLocalKL π q y) ∧
    0 ≤ ∑ y ∈ Finset.Ico (K * M) (b * (K * M)), ν y * boundaryLocalKL π q y := by
 set S := Finset.Ico (K * M) (b * (K * M))
 set D : ℝ := ∑ y ∈ S, ν y * ∑ s, q s * (boundaryShift b K π s y : ℝ)
 set R : ℝ := ∑ y ∈ S, ν y * boundaryLocalKL π q y
 have P : ∀ g : Fin σ → ℕ → ℝ,
   ∑ y ∈ S, ν y * ∑ s, q s * g s y = ∑ s, q s * ∑ y ∈ S, ν y * g s y := fun g => by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
 have Q : ∀ n, ∀ x ∈ S, spreadExpectedWords b K π q n x + ∑ y ∈ S, ν y * zbb b K π q n x y =
   (n : ℝ) * D + ∑ y ∈ S, ν y * zbb b K π q 0 x y := fun n => by
  induction n with
  | zero => intro _ _; simp [spreadExpectedWords]
  | succ n ih =>
   intro x G; unfold spreadExpectedWords zbb; rw [P]
   have Y : (∑ s, q s * ((spreadEmitCount b K π s x : ℝ) +
      spreadExpectedWords b K π q n (spreadStep b K π s x))) +
     ∑ s, q s * ∑ y ∈ S, ν y * zbb b K π q n (spreadStep b K π s x) y =
     (∑ s, q s * (spreadEmitCount b K π s x : ℝ)) + (n : ℝ) * D +
      ∑ y ∈ S, ν y * ∑ s, q s * (if y ≤ spreadStep b K π s x then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← mul_add, add_assoc, ih _ (zb9 hv _ G), mul_add, Finset.sum_add_distrib,
     ← Finset.sum_mul, hq.2, one_mul, P]; rfl
   have e : (∑ s, q s * (spreadEmitCount b K π s x : ℝ)) +
     ∑ y ∈ S, ν y * ∑ s, q s * (if y ≤ spreadStep b K π s x then (1 : ℝ) else 0) =
     D + ∑ y ∈ S, ν y * (if y ≤ x then (1 : ℝ) else 0) := by
    conv_lhs => arg 1; rw [← one_mul (∑ s, _), ← hν.2.2.1, Finset.sum_mul]
    rw [← Finset.sum_add_distrib, ← boundaryStationary_expect hv hν fun y =>
     if y ≤ x then (1 : ℝ) else 0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y W => ?_
    simp_rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_add, ← mul_add]; congr 1
    exact_mod_cast zba hv s G W
   rw [Y]; push_cast; linarith
 have V : 0 < Real.log (b : ℝ) / Real.log 2 :=
  div_pos (Real.log_pos (by exact_mod_cast (show 1 < b by have := hv.1; omega))) log_two_pos
 have C : ∀ n x, 0 ≤ ∑ y ∈ S, ν y * zbb b K π q n x y ∧ ∑ y ∈ S, ν y * zbb b K π q n x y ≤ 1 :=
  fun n x => ⟨Finset.sum_nonneg fun y _ => mul_nonneg (hν.1 y) (zbc π hq n x y).1,
   (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (zbc π hq n x y).2 (hν.1 y)).trans
    (by simpa using hν.2.2.1.le)⟩
 have J : ∀ x ∈ S, ∀ n : ℕ,
   |Real.log (b : ℝ) / Real.log 2 * spreadExpectedWords b K π q n x -
    (n : ℝ) * (sourceEntropy q + R)| ≤ Real.log (b : ℝ) / Real.log 2 := fun x G n => by
  rw [← boundary_drift_rate_identity b K π q ν hv hq hν,
   show Real.log (b : ℝ) / Real.log 2 * spreadExpectedWords b K π q n x -
    (n : ℝ) * (Real.log (b : ℝ) / Real.log 2 * D) = Real.log (b : ℝ) / Real.log 2 *
    (spreadExpectedWords b K π q n x - (n : ℝ) * D) by ring, abs_mul, abs_of_pos V]
  exact mul_le_of_le_one_right V.le (abs_le.mpr
   ⟨by linarith [Q n x G, (C 0 x).1, (C n x).2], by linarith [Q n x G, (C 0 x).2, (C n x).1]⟩)
 refine ⟨J, fun x G => Metric.tendsto_atTop.mpr fun c hε => ?_,
  Finset.sum_nonneg fun y W => mul_nonneg (hν.1 y) (boundaryLocalKL_nonneg hv hq W)⟩
 obtain ⟨N, Z⟩ := exists_nat_gt (Real.log (b : ℝ) / Real.log 2 / c); refine ⟨max N 1, fun n X => ?_⟩
 have F : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N 1).trans X)
 rw [Real.dist_eq, show Real.log (b : ℝ) / Real.log 2 * spreadExpectedWords b K π q n x / n -
  sourceEntropy q - R = (Real.log (b : ℝ) / Real.log 2 * spreadExpectedWords b K π q n x -
   n * (sourceEntropy q + R)) / n by field_simp; ring, abs_div, abs_of_pos F]
 exact (div_le_div_of_nonneg_right (J x G n) F.le).trans_lt <| (div_lt_iff₀ F).mpr <| by
  have := (div_lt_iff₀ hε).mp (Z.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans X))); linarith
private lemma hasSpreadRedundancy_unique {M σ b K : ℕ} {π : Fin M → Fin σ} {q : Fin σ → ℝ}
    (hv : ValidPeriodSpread b K M σ π) {R₁ R₂ : ℝ}
    (h₁ : HasSpreadRedundancy b K π q R₁) (h₂ : HasSpreadRedundancy b K π q R₂) :
    R₁ = R₂ :=
 have hm : K * M ∈ Finset.Ico (K * M) (b * (K * M)) := Finset.mem_Ico.mpr
  ⟨le_rfl, by have := Nat.mul_pos hv.2.1 hv.2.2.1; nlinarith [hv.1]⟩
 tendsto_nhds_unique (h₁ _ hm) (h₂ _ hm)
private lemma matchedSource_valid {M σ : ℕ} {π : Fin M → Fin σ} (hM : 0 < M)
    (hfp : ∀ s : Fin σ, 0 < spreadFreq π s) : ValidSource (matchedSource π) :=
 ⟨fun s => div_pos (Nat.cast_pos.mpr (hfp s)) (Nat.cast_pos.mpr hM), by
  simp_rw [matchedSource, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, zb0, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')]⟩
private def ransSpread (M : ℕ) {σ : ℕ} (hσ : 1 ≤ σ) (f : Fin σ → ℕ) (r : Fin M) : Fin σ :=
  ⟨((Finset.univ.filter (fun s : Fin σ => cumFreq f s + f s ≤ r.1)).card) % σ,
    Nat.mod_lt _ (by omega)⟩
private lemma cumFreq_add_freq_le_sum {σ : ℕ} (f : Fin σ → ℕ) (s : Fin σ) :
    cumFreq f s + f s = ∑ t ∈ Finset.univ.filter (fun t : Fin σ => t ≤ s), f t := by
 rw [cumFreq, show Finset.univ.filter (fun t : Fin σ => t ≤ s) =
  insert s (Finset.univ.filter (fun t => t < s)) by ext t; simp [le_iff_lt_or_eq, or_comm],
  Finset.sum_insert (by simp), add_comm]
private lemma zbd {σ : ℕ} (f : Fin σ → ℕ) {a b : Fin σ} (h : a < b) :
 cumFreq f a + f a ≤ cumFreq f b := by
 rw [cumFreq_add_freq_le_sum, cumFreq]; exact Finset.sum_le_sum_of_subset fun t C =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp C).2.trans_lt h⟩
private lemma zbe {M σ : ℕ} {f : Fin σ → ℕ} (hs : ∑ s : Fin σ, f s = M) (r : ℕ) (hr : r < M) :
 ∃ s : Fin σ, cumFreq f s ≤ r ∧ r < cumFreq f s + f s := by
 have C : (Finset.univ.filter (fun s : Fin σ => r < cumFreq f s + f s)).Nonempty := by
  have hσ : 0 < σ := Nat.pos_of_ne_zero fun h => by subst h; simp at hs; omega
  refine ⟨⟨σ - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rwa [cumFreq_add_freq_le_sum, show Finset.univ.filter (fun t : Fin σ => t ≤ ⟨σ - 1, _⟩) =
   Finset.univ by ext t; simp [Fin.le_iff_val_le_val]; omega, hs]
 let s := (Finset.univ.filter (fun s : Fin σ => r < cumFreq f s + f s)).min' C
 refine ⟨s, ?_, (Finset.mem_filter.mp (Finset.min'_mem _ C)).2⟩
 rcases eq_or_lt_of_le (Nat.zero_le s.1) with G | D
 · rw [cumFreq, Finset.sum_eq_zero fun t F => by
    have := Fin.lt_def.mp (Finset.mem_filter.mp F).2; omega]; exact Nat.zero_le _
 · let p : Fin σ := ⟨s.1 - 1, by omega⟩
   have J : ¬ r < cumFreq f p + f p := fun h => not_lt_of_ge
    (Finset.min'_le _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    (Fin.lt_def.mpr (Nat.sub_lt D zero_lt_one))
   rw [show cumFreq f s = cumFreq f p + f p by
    rw [cumFreq_add_freq_le_sum, cumFreq]; congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, p]; omega]
   omega
private lemma ransSpread_isContiguous {M σ : ℕ} (hσ : 1 ≤ σ) {f : Fin σ → ℕ}
    (hf_pos : ∀ s : Fin σ, 0 < f s) (hf_sum : ∑ s : Fin σ, f s = M) :
    IsContiguousRansSpread f (ransSpread M hσ f) := by
 refine ⟨hf_pos, hf_sum, fun r s ⟨hlo, hhi⟩ => Fin.ext ?_⟩
 have D : Finset.univ.filter (fun t : Fin σ => cumFreq f t + f t ≤ r.1) =
   Finset.univ.filter (fun t : Fin σ => t.1 < s.1) := by
  ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Fin.lt_def]
  refine ⟨fun h => lt_of_not_ge fun F => ?_, fun h => (zbd f h).trans hlo⟩
  rcases eq_or_lt_of_le F with rfl | C
  · omega
  · have := zbd f C; have := hf_pos t; omega
 simp only [ransSpread, D, zb3 s.2.le, Nat.mod_eq_of_lt s.2]
private lemma zbf {M σ : ℕ} {f : Fin σ → ℕ} {π : Fin M → Fin σ}
    (hc : IsContiguousRansSpread f π) (r : Fin M) (s : Fin σ) :
    π r = s ↔ cumFreq f s ≤ r.1 ∧ r.1 < cumFreq f s + f s :=
 ⟨fun h => by obtain ⟨s', hs'⟩ := zbe hc.2.1 r.1 r.2; rwa [h.symm.trans (hc.2.2 r s' hs')],
  hc.2.2 r s⟩
private lemma zbg {M σ : ℕ} {f : Fin σ → ℕ} {π : Fin M → Fin σ}
 (hc : IsContiguousRansSpread f π) (s : Fin σ) : cumFreq f s + f s ≤ M := by
 rw [cumFreq_add_freq_le_sum, ← hc.2.1]
 exact Finset.sum_le_sum_of_subset fun _ _ => Finset.mem_univ _
private lemma contiguous_prefixCount {M σ : ℕ} {f : Fin σ → ℕ} {π : Fin M → Fin σ}
    (hc : IsContiguousRansSpread f π) (s : Fin σ) (r : ℕ) :
    spreadPrefixCount π s r = min (r - cumFreq f s) (f s) := by
 have F := zbg hc s; rw [spreadPrefixCount, ← Finset.card_range (min (r - cumFreq f s) (f s))]
 refine Finset.card_bij (fun i _ => i.1 - cumFreq f s) ?_ ?_ ?_
 · intro i C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, zbf hc] at C
   rw [Finset.mem_range]; omega
 · intro i C j D h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, zbf hc] at C D
   exact Fin.ext (by omega)
 · intro j D; rw [Finset.mem_range] at D
   exact ⟨⟨cumFreq f s + j, by omega⟩, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zbf hc]; omega, by dsimp; omega⟩
private lemma contiguous_freq {M σ : ℕ} {f : Fin σ → ℕ} {π : Fin M → Fin σ}
    (hc : IsContiguousRansSpread f π) (s : Fin σ) : spreadFreq π s = f s := by
 have := zbg hc s; rw [← zb1 π s le_rfl, contiguous_prefixCount hc]; omega
private lemma contiguous_hasRansRedundancy_iff {w κ m σ : ℕ} {f : Fin σ → ℕ}
    (hm : ValidRansModel w m σ f) (R : ℝ) :
    HasRansRedundancy w κ m f R ↔
      HasSpreadRedundancy (2 ^ w) (2 ^ κ) (ransSpread (2 ^ m) hm.2.1 f)
        (matchedSource (ransSpread (2 ^ m) hm.2.1 f)) R := by
 set π := ransSpread (2 ^ m) hm.2.1 f; have F := ransSpread_isContiguous hm.2.1 hm.2.2.1 hm.2.2.2
 have C : ∀ s, spreadFreq π s = f s := contiguous_freq F
 have P : ∀ s, ∀ t < f s, spreadSlot π s t = cumFreq f s + t := fun s t S => by
  have := zbg F s; refine le_antisymm (not_lt.mp fun h => ?_) ?_
  · have := (zb6 π s (r := cumFreq f s + t + 1) (by omega)).mp h
    rw [contiguous_prefixCount F] at this; omega
  · rw [zb6 π s (by omega), contiguous_prefixCount F]; omega
 have J : ∀ s z, spreadCoding π s z = ransCoding (2 ^ m) f s z := fun s z => by
  simp only [spreadCoding, ransCoding, C, P s _ (Nat.mod_lt z (hm.2.2.1 s)), add_assoc]
 have D : ∀ s x, spreadEmitCount (2 ^ w) (2 ^ κ) π s x = ransEmitCount (2 ^ w) (2 ^ κ) f s x :=
  fun s x => by simp [spreadEmitCount, ransEmitCount, C]
 have Q : ∀ s x, spreadStep (2 ^ w) (2 ^ κ) π s x = ransStep (2 ^ w) (2 ^ κ) (2 ^ m) f s x :=
  fun s x => by simp [spreadStep, ransStep, D, J]
 have G : ∀ n x, ransExpectedBits w (2 ^ κ) (2 ^ m) f n x =
   w * spreadExpectedWords (2 ^ w) (2 ^ κ) π (matchedSource π) n x := fun n => by
  induction n with
  | zero => intro _; simp [ransExpectedBits, spreadExpectedWords]
  | succ n ih =>
   intro x; simp only [ransExpectedBits, spreadExpectedWords, matchedSource, C, D, Q,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [ih]; push_cast; ring
 have N : Real.log ((2 ^ w : ℕ) : ℝ) / Real.log 2 = w := by
  push_cast; rw [Real.log_pow, mul_div_cancel_right₀ _ log_two_ne_zero]
 simp only [HasRansRedundancy, HasSpreadRedundancy, G, N, modelEntropy, sourceEntropy,
  matchedSource, C]
private lemma validRans_to_validSpread {w m σ : ℕ} (κ : ℕ) {f : Fin σ → ℕ}
    (hm : ValidRansModel w m σ f) :
    ValidPeriodSpread (2 ^ w) (2 ^ κ) (2 ^ m) σ (ransSpread (2 ^ m) hm.2.1 f) :=
 ⟨le_self_pow₀ (by norm_num) (by have := hm.1; omega), Nat.one_le_two_pow, Nat.one_le_two_pow,
  hm.2.1, fun s => (contiguous_freq (ransSpread_isContiguous hm.2.1 hm.2.2.1 hm.2.2.2) s).symm ▸
   hm.2.2.1 s⟩
private lemma boundaryLocalKL_residual_identity {M σ : ℕ} (π : Fin M → Fin σ)
    (hM : 0 < M) (hfp : ∀ s : Fin σ, 0 < spreadFreq π s) {y : ℕ} (hy : M ≤ y) :
    Real.log 2 * boundaryLocalKL π (matchedSource π) y =
      chordGap ((y / M : ℕ) : ℝ) (((y % M : ℕ) : ℝ) / (M : ℝ)) -
        ∑ s : Fin σ, matchedSource π s *
          chordGap ((y / M : ℕ) : ℝ)
            ((spreadPrefixCount π s (y % M) : ℝ) / (spreadFreq π s : ℝ)) := by
 set a := y / M; set r := y % M; set u : ℝ := (r : ℝ) / M
 have P : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.div_pos hy hM)
 have N : (0 : ℝ) < M := Nat.cast_pos.mpr hM
 have D : (a : ℝ) + u = (y : ℝ) / M := by
  have : (a : ℝ) * M + r = y := by exact_mod_cast (mul_comm M a ▸ Nat.div_add_mod y M)
  simp only [u]; field_simp; linarith
 have C := (matchedSource_valid hM hfp).2
 have J : ∑ s, matchedSource π s * ((spreadPrefixCount π s r : ℝ) / spreadFreq π s) = u := by
  have : ∀ s, matchedSource π s * ((spreadPrefixCount π s r : ℝ) / spreadFreq π s) =
    (spreadPrefixCount π s r : ℝ) / M := fun s => by
   have : (spreadFreq π s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hfp s).ne'
   unfold matchedSource; field_simp
  simp_rw [this, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, ← Nat.cast_sum,
   spreadPrefixCount_sum π (Nat.mod_lt y hM).le]
 unfold boundaryLocalKL; rw [mul_div_cancel₀ _ log_two_ne_zero]
 have G : ∀ s, matchedSource π s * Real.log (matchedSource π s / ((boundaryPre π s y : ℝ) / y)) =
   matchedSource π s * Real.log (a + u) -
    matchedSource π s * Real.log (a + (spreadPrefixCount π s r : ℝ) / spreadFreq π s) := fun s => by
  have Q : (0 : ℝ) < spreadFreq π s := Nat.cast_pos.mpr (hfp s)
  have F : (boundaryPre π s y : ℝ) = (a : ℝ) * spreadFreq π s + spreadPrefixCount π s r := by
   unfold boundaryPre; push_cast; rfl
  rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]; congr 2
  rw [D, F, matchedSource]; field_simp
 simp_rw [G, chordGap, Finset.sum_sub_distrib, ← Finset.sum_mul, C, one_mul]
 have : ∀ s, matchedSource π s * (Real.log (a + (spreadPrefixCount π s r : ℝ) / spreadFreq π s) -
   (1 - (spreadPrefixCount π s r : ℝ) / spreadFreq π s) * Real.log a -
   (spreadPrefixCount π s r : ℝ) / spreadFreq π s * Real.log (a + 1)) =
   matchedSource π s * Real.log (a + (spreadPrefixCount π s r : ℝ) / spreadFreq π s) -
   matchedSource π s * Real.log a + matchedSource π s *
   ((spreadPrefixCount π s r : ℝ) / spreadFreq π s) * (Real.log a - Real.log (a + 1)) :=
  fun _ => by ring
 simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, C, J]; ring
private lemma boundaryLocalKL_le_chordGap {M σ b K : ℕ} {π : Fin M → Fin σ}
    (hv : ValidPeriodSpread b K M σ π) {y : ℕ} (hy : y ∈ Finset.Ico (K * M) (b * (K * M))) :
    Real.log 2 * boundaryLocalKL π (matchedSource π) y ≤
      chordGap ((y / M : ℕ) : ℝ) (((y % M : ℕ) : ℝ) / (M : ℝ)) ∧
    chordGap ((y / M : ℕ) : ℝ) (((y % M : ℕ) : ℝ) / (M : ℝ)) ≤ spechtNat ((y / M : ℕ) : ℝ) ∧
    spechtNat ((y / M : ℕ) : ℝ) ≤ spechtNat (K : ℝ) := by
 have D : K ≤ y / M := (Nat.le_div_iff_mul_le hv.2.2.1).mpr (Finset.mem_Ico.mp hy).1
 have C : (0 : ℝ) < (y / M : ℕ) := Nat.cast_pos.mpr (hv.2.1.trans D)
 have G := boundaryLocalKL_residual_identity π hv.2.2.1 hv.2.2.2.2
  ((Nat.le_mul_of_pos_left M hv.2.1).trans (Finset.mem_Ico.mp hy).1)
 have F : 0 ≤ ∑ s, matchedSource π s *
   chordGap (y / M : ℕ) ((spreadPrefixCount π s (y % M) : ℝ) / spreadFreq π s) :=
  Finset.sum_nonneg fun s _ => mul_nonneg (by unfold matchedSource; positivity)
   (chordGap_nonneg C ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (hv.2.2.2.2 s))).mpr
    (Nat.cast_le.mpr (spreadPrefixCount_le_freq π s _))⟩)
 refine ⟨by linarith,
  chordGap_le_spechtNat C ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hv.2.2.1)).mpr
   (Nat.cast_le.mpr (Nat.mod_lt y hv.2.2.1).le)⟩,
  spechtNat_strictAntiOn.antitoneOn (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hv.2.1))
   (Set.mem_Ioi.mpr C) (Nat.cast_le.mpr D)⟩
private lemma zbh {M σ b K : ℕ} {π : Fin M → Fin σ} (hv : ValidPeriodSpread b K M σ π) :
 ∃ ν, IsBoundaryStationary b K π (matchedSource π) ν ∧ HasSpreadRedundancy b K π
  (matchedSource π) (∑ y ∈ Finset.Ico (K * M) (b * (K * M)),
   ν y * boundaryLocalKL π (matchedSource π) y) := by
 have C := matchedSource_valid hv.2.2.1 hv.2.2.2.2
 obtain ⟨ν, hν⟩ := exists_boundaryStationary b K π _ hv C
 exact ⟨ν, hν, (boundary_chain_duality b K π _ ν hv C hν).2.1⟩

theorem spread_matched_le_specht {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (R : ℝ)
    (hv : ValidPeriodSpread b K M σ π)
    (hR : HasSpreadRedundancy b K π (matchedSource π) R) :
    0 ≤ R ∧ R ≤ spechtRedundancy K := by
 obtain ⟨ν, hν, C⟩ := zbh hv; rw [hasSpreadRedundancy_unique hv hR C, spechtRedundancy_eq]
 exact ⟨Finset.sum_nonneg fun y D => mul_nonneg (hν.1 y)
   (boundaryLocalKL_nonneg hv (matchedSource_valid hv.2.2.1 hv.2.2.2.2) D),
  (Finset.sum_le_sum fun y D => mul_le_mul_of_nonneg_left ((le_div_iff₀ log_two_pos).mpr <| by
   have h := boundaryLocalKL_le_chordGap hv D; linarith [h.1, h.2.1, h.2.2]) (hν.1 y)).trans
   (by rw [← Finset.sum_mul, hν.2.2.1, one_mul])⟩

/-- Well-posedness, unique model redundancy, singleton vanishing `r_b(K; 1) = 0`, and universal
Specht upper bound `0 <= r_b(K; sigma) <= r_b^<=(K; sigma) <= U(K)` for all `w >= 1`, `kappa : Nat`,
and `sigma >= 1`. -/
theorem rans_redundancy_wellposed (w κ σ : ℕ) (hw : 1 ≤ w) (hσ : 1 ≤ σ) :
    (∀ m : ℕ, ∀ f : Fin σ → ℕ, ValidRansModel w m σ f →
      ∃! R : ℝ, HasRansRedundancy w κ m f R) ∧
    IsLUB (ransRedundancySet w κ σ) (worstCaseRedundancy w κ σ) ∧
    IsLUB (cumRansRedundancySet w κ σ) (cumWorstCaseRedundancy w κ σ) ∧
    0 ≤ worstCaseRedundancy w κ σ ∧
    worstCaseRedundancy w κ σ ≤ cumWorstCaseRedundancy w κ σ ∧
    cumWorstCaseRedundancy w κ σ ≤ spechtRedundancy (2 ^ κ) := by
 have Q : ∀ {σ'} m (f : Fin σ' → ℕ), ValidRansModel w m σ' f →
   ∃! R, HasRansRedundancy w κ m f R := fun m f F => by
  obtain ⟨_, _, J⟩ := zbh (validRans_to_validSpread κ F)
  exact ⟨_, (contiguous_hasRansRedundancy_iff F _).mpr J, fun _ h =>
   hasSpreadRedundancy_unique (validRans_to_validSpread κ F)
    ((contiguous_hasRansRedundancy_iff F _).mp h) J⟩
 have G : ∀ {σ'}, ∀ R ∈ ransRedundancySet w κ σ', 0 ≤ R ∧ R ≤ spechtRedundancy (2 ^ κ) := by
  rintro _ R ⟨m, f, F, J⟩
  exact spread_matched_le_specht _ _ _ R (validRans_to_validSpread κ F)
   ((contiguous_hasRansRedundancy_iff F R).mp J)
 have D : (ransRedundancySet w κ σ).Nonempty := by
  have W := (@Nat.lt_two_pow_self σ).le
  let f : Fin σ → ℕ := fun s => if s.1 = 0 then 2 ^ σ - (σ - 1) else 1
  have F : ValidRansModel w σ σ f := ⟨hw, hσ, fun s => by dsimp [f]; split_ifs <;> omega, by
   let S : Fin σ := ⟨0, hσ⟩; rw [← Finset.add_sum_erase _ f (Finset.mem_univ S)]
   rw [Finset.sum_congr rfl fun x V => (if_neg fun h => (Finset.mem_erase.mp V).1 (Fin.ext h) :
    f x = 1)]; simp [f, S]; omega⟩
  obtain ⟨R, J, _⟩ := Q σ f F; exact ⟨R, σ, f, F, J⟩
 have C : ransRedundancySet w κ σ ⊆ cumRansRedundancySet w κ σ :=
  fun _ h => ⟨σ, Finset.mem_Icc.mpr ⟨hσ, le_rfl⟩, h⟩
 have N : BddAbove (ransRedundancySet w κ σ) := ⟨_, fun _ h => (G _ h).2⟩
 have P : BddAbove (cumRansRedundancySet w κ σ) := ⟨_, fun _ ⟨_, _, h⟩ => (G _ h).2⟩
 have ⟨R₀, hR₀⟩ := D
 exact ⟨Q, isLUB_csSup D N, isLUB_csSup (D.mono C) P,
  (G R₀ hR₀).1.trans (le_csSup N hR₀), csSup_le_csSup P D C,
  csSup_le (D.mono C) fun _ ⟨_, _, h⟩ => (G _ h).2⟩

/-- Every singleton-alphabet (`sigma = 1`) matched streaming rANS model has zero redundancy, hence
`worstCaseRedundancy w kappa 1 = 0` for all `w >= 1` and `kappa : Nat`. -/
theorem worstCaseRedundancy_one (w κ : ℕ) (hw : 1 ≤ w) :
    worstCaseRedundancy w κ 1 = 0 := by
 obtain ⟨_, N, _, P, _, _⟩ := rans_redundancy_wellposed w κ 1 hw le_rfl
 refine le_antisymm ((isLUB_le_iff N).mpr ?_) P; rintro R ⟨m, f, hm, hR⟩
 have F := validRans_to_validSpread κ hm; obtain ⟨ν, _, G⟩ := zbh F
 rw [hasSpreadRedundancy_unique F ((contiguous_hasRansRedundancy_iff hm R).mp hR) G,
  Finset.sum_eq_zero fun y Q => ?_]
 have C := zb0 (ransSpread (2 ^ m) hm.2.1 f); rw [Fin.sum_univ_one] at C
 have D := boundaryPre_sum (ransSpread (2 ^ m) hm.2.1 f) F.2.2.1 y; rw [Fin.sum_univ_one] at D
 have J : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
  ((Nat.mul_pos F.2.1 F.2.2.1).trans_le (Finset.mem_Ico.mp Q).1).ne'
 simp [boundaryLocalKL, matchedSource, C, D, J]

/-! ## Section 3: Exact All-`K` Binary Radix-`2` Supremum and Universal Period-`M` Rigidity -/
private lemma zc0 {M σ b K : ℕ} {π : Fin M → Fin σ} (hv : ValidPeriodSpread b K M σ π)
 (s : Fin σ) {y : ℕ} (hy : y ∈ Finset.Ico (K * M) (b * (K * M))) {j : ℕ}
 (hlo : K * M ≤ b ^ j * boundaryPre π s y) (hhi : b ^ j * boundaryPre π s y < b * (K * M)) :
 boundaryNext b K π s y = b ^ j * boundaryPre π s y := by
 obtain ⟨D, C⟩ := boundaryNext_spec hv s hy; rw [Finset.mem_Ico, boundaryNext] at D
 suffices boundaryShift b K π s y = j by rw [boundaryNext, this]
 rcases lt_trichotomy (boundaryShift b K π s y) j with h | h | h
 · have := (Nat.mul_le_mul_right (boundaryPre π s y) (Nat.pow_le_pow_right (by have := hv.1; omega)
    (show boundaryShift b K π s y + 1 ≤ j by omega))).trans_lt hhi
   rw [pow_succ', mul_assoc] at this; have := Nat.mul_le_mul_left b D.1; omega
 · exact h
 · have := C j h; omega

/-- For every `w >= 1`, `kappa : Nat`, and `m : Nat` with `2 * (2 ^ w * 2 ^ kappa + 1) <= 2 ^ m`,
the binary streaming rANS model `f = ![f_0, 2 ^ m - f_0]` with
`f_0 = ceil(2 ^ (w - 1) * 2 ^ kappa * 2 ^ m / (2 ^ w * 2 ^ kappa + 1))` admits a deterministic
boundary `w`-cycle `y_i = 2 ^ (i + 1) * 2 ^ kappa * f_1` (`0 <= i < w`) on which `r_0 = r_1 = 1 / 2`
identically, achieving exact asymptotic mean redundancy `1 - h_2(f_0 / 2 ^ m)`. At `w = 1` this is a
single boundary fixed point `y_0 = 2 * K * f_1` converging to `T(K) = 1 - h_2(K / (2 K + 1))`. -/
theorem binary_wcycle_family_redundancy (w κ m : ℕ) (hw : 1 ≤ w)
    (hm : 2 * (2 ^ w * 2 ^ κ + 1) ≤ 2 ^ m) :
    let K := 2 ^ κ
    let M := 2 ^ m
    let D := 2 ^ w * K + 1
    let f₀ := (2 ^ (w - 1) * K * M + D - 1) / D
    let f : Fin 2 → ℕ := ![f₀, M - f₀]
    ValidRansModel w m 2 f ∧
      HasRansRedundancy w κ m f (1 - binaryEntropy ((f₀ : ℝ) / (M : ℝ))) := by
 intro K M D f₀ f; have a8 : 0 < K := by positivity
 have a1 : 0 < M := by positivity
 have a7 : 0 < 2 ^ (w - 1) := by positivity
 have a0 : 0 < D := by positivity
 have Q : 2 * 2 ^ (w - 1) = 2 ^ w := by conv_rhs => rw [show w = w - 1 + 1 by omega, pow_succ']
 have ab : 2 ^ (w - 1) * K * M ≤ D * f₀ := by
  have := Nat.div_add_mod (2 ^ (w - 1) * K * M + D - 1) D
  have := Nat.mod_lt (2 ^ (w - 1) * K * M + D - 1) a0; change _ ≤ D * (_ / D); omega
 have ah : D * f₀ ≤ 2 ^ (w - 1) * K * M + D - 1 := by
  have := Nat.div_add_mod (2 ^ (w - 1) * K * M + D - 1) D; change D * (_ / D) ≤ _; omega
 have af : 0 < f₀ := Nat.pos_of_ne_zero fun h => by
  have : 0 < 2 ^ (w - 1) * K * M := by positivity
  rw [h, mul_zero] at ab; omega
 have ag : 2 * f₀ ≤ M := le_of_mul_le_mul_left (a := D) (by
  have h1 : D * (2 * f₀) ≤ 2 ^ w * K * M + 2 * (D - 1) :=
   (show D * (2 * f₀) = 2 * (D * f₀) by ring).trans_le
    ((Nat.mul_le_mul_left 2 (show D * f₀ ≤ 2 ^ (w - 1) * K * M + (D - 1) by omega)).trans_eq
     (by rw [← Q]; ring))
  have h2 : D * M = 2 ^ w * K * M + M := by simp only [D]; ring
  have h3 : 2 * (2 ^ w * K + 1) ≤ M := hm; have h4 : D = 2 ^ w * K + 1 := rfl; omega) a0
 set C := M - f₀
 have N : ValidRansModel w m 2 f :=
  ⟨hw, by omega, fun s => by fin_cases s <;> dsimp [f] <;> omega,
  by simp [Fin.sum_univ_two, f]; omega⟩
 refine ⟨N, (contiguous_hasRansRedundancy_iff N _).mpr ?_⟩
 set J := 2 * K * C - K * M
 have a6 : K * M + J = 2 * K * C := Nat.add_sub_of_le <|
  (Nat.mul_le_mul_left K (by omega : M ≤ 2 * C)).trans_eq (by ring)
 have ae : 2 ^ (w - 1) * J ≤ f₀ := by
  have h1 : 2 ^ (w - 1) * K * M + 2 ^ (w - 1) * J = 2 ^ w * K * C := by
   rw [mul_assoc, ← mul_add, a6, ← Q]; ring
  have h2 : 2 ^ w * K * C + 2 ^ w * K * f₀ = 2 * (2 ^ (w - 1) * K * M) := by
   rw [← mul_add, show C + f₀ = M by omega, ← Q]; ring
  have h3 : D * f₀ = 2 ^ w * K * f₀ + f₀ := by simp only [D]; ring
  omega
 set π := ransSpread M N.2.1 f; have hc := ransSpread_isContiguous N.2.1 N.2.2.1 N.2.2.2
 have hv : ValidPeriodSpread (2 ^ w) K M 2 π := validRans_to_validSpread κ N
 have hq := matchedSource_valid hv.2.2.1 hv.2.2.2.2
 let F : ℕ → ℕ := fun i => 2 ^ i * (2 * K * C)
 have Y : ∀ i < w, F i ∈ Finset.Ico (K * M) (2 ^ w * (K * M)) := fun i P =>
  Finset.mem_Ico.mpr ⟨by simpa using Nat.mul_le_mul (@Nat.one_le_two_pow i) (show K * M ≤ 2 * K * C
   by omega), (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (show i ≤ w - 1 by omega)))
   |>.trans_lt (by
    rw [← Q, show 2 * 2 ^ (w - 1) * (K * M) = 2 ^ (w - 1) * (2 * K * M) by ring]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)) a7)⟩
 have e : ∀ i j, F i = F j → i = j := fun i j h => Nat.pow_right_injective le_rfl
  (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (mul_pos two_pos a8) (by omega)) h)
 have k : ∀ i < w, ∀ s, boundaryPre π s (F i) = 2 ^ i * (K * C) := fun i P s => by
  have ai : 2 ^ i * J ≤ f₀ :=
   (Nat.mul_le_mul_right J (Nat.pow_le_pow_right (by omega) (by omega))).trans ae
  have a5 : 2 ^ i * J < M := by omega
  have hd : F i = M * (2 ^ i * K) + 2 ^ i * J := by dsimp [F]; rw [← a6]; ring
  have a9 : cumFreq f 1 = f₀ := by
   rw [cumFreq, show Finset.univ.filter (fun t : Fin 2 => t < 1) = {0} by
    ext t; fin_cases t <;> rfl]
   rfl
  have X : boundaryPre π 1 (F i) = 2 ^ i * (K * C) := by
   rw [boundaryPre, hd, Nat.mul_add_div a1, Nat.div_eq_zero_iff.mpr (Or.inr a5), add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt a5, contiguous_freq hc 1, contiguous_prefixCount hc 1, a9,
    show 2 ^ i * J - f₀ = 0 by omega, min_eq_left (Nat.zero_le _), add_zero]
   simp only [f, C, Matrix.cons_val_one, Matrix.cons_val_zero, mul_assoc]
  fin_cases s
  · have hs := boundaryPre_sum π a1 (F i); rw [Fin.sum_univ_two, X] at hs
    change boundaryPre π 0 (F i) = _; dsimp [F] at hs; linarith
  · exact X
 have g : ∀ i < w, ∀ s, boundaryNext (2 ^ w) K π s (F i) = F ((i + w - 1) % w) :=
  fun i P s => by
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | V
  · have l : (2 ^ w) ^ 1 * boundaryPre π s (F 0) = F (w - 1) := by
     rw [k 0 P s, pow_one, pow_zero, one_mul, ← Q]; dsimp [F]; ring
    have W := Finset.mem_Ico.mp (Y (w - 1) (by omega))
    rw [zero_add, Nat.mod_eq_of_lt (by omega : w - 1 < w), zc0 hv s (Y 0 P) (l ▸ W.1) (l ▸ W.2), l]
  · have l : (2 ^ w) ^ 0 * boundaryPre π s (F i) = F (i - 1) := by
     rw [k i P s, pow_zero, one_mul]; dsimp [F]
     conv_lhs => rw [show i = i - 1 + 1 by omega, pow_succ']
     ring
    have W := Finset.mem_Ico.mp (Y (i - 1) (by omega))
    rw [show (i + w - 1) % w = i - 1 by
     rw [show i + w - 1 = (i - 1) + w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
     zc0 hv s (Y i P) (l ▸ W.1) (l ▸ W.2), l]
 let S := (Finset.range w).image F
 have Z : S ⊆ Finset.Ico (K * M) (2 ^ w * (K * M)) := fun _ h => by
  obtain ⟨i, P, rfl⟩ := Finset.mem_image.mp h; exact Y i (Finset.mem_range.mp P)
 have a2 : S.card = w := by rw [Finset.card_image_of_injOn fun _ _ _ _ => e _ _, Finset.card_range]
 let ν : ℕ → ℝ := fun y => if y ∈ S then 1 / (w : ℝ) else 0
 have hν : IsBoundaryStationary (2 ^ w) K π (matchedSource π) ν := by
  refine ⟨fun _ => by dsimp [ν]; split_ifs <;> positivity, fun _ h => if_neg (mt (Z ·) h), ?_,
   fun y' _ => ?_⟩
  · rw [← Finset.sum_subset Z fun _ _ h => if_neg h, Finset.sum_congr rfl fun _ h => if_pos h,
     Finset.sum_const, a2, nsmul_eq_mul, mul_one_div_cancel (by positivity)]
  · rw [← Finset.sum_subset Z fun _ _ h => by simp [ν, h], Finset.sum_image fun _ _ _ _ => e _ _]
    by_cases c : y' ∈ S
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp c; rw [Finset.mem_range] at hj
      let ip := (j + 1) % w
      have V : ip < w := Nat.mod_lt _ (by omega)
      have a4 : ∀ i < w, (i + w - 1) % w = j ↔ i = ip := fun i P => by
       have hl : (i + w - 1) % w = if i = 0 then w - 1 else i - 1 := by
        split_ifs with h0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        · rw [show i + w - 1 = (i - 1) + w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
       have hr : ip = if j + 1 = w then 0 else j + 1 := by
        dsimp [ip]; split_ifs with h; · rw [h, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
       rw [hl, hr]; split_ifs <;> omega
      rw [Finset.sum_eq_single ip (fun i P ac => ?_) fun h => absurd (Finset.mem_range.mpr V) h]
      · have aa : Finset.univ.filter (fun s => boundaryNext (2 ^ w) K π s (F ip) = F j) =
          Finset.univ := by ext s; simp [g ip V s, (a4 ip V).mpr rfl]
        dsimp only [ν]
        rw [if_pos c, if_pos (Finset.mem_image_of_mem F (Finset.mem_range.mpr V)),
         aa, hq.2, mul_one]
      · have a3 := Finset.mem_range.mp P
        rw [show Finset.univ.filter (fun s => boundaryNext (2 ^ w) K π s (F i) = F j) = ∅ by
         ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, g i a3 s]; exact fun h => ac ((a4 i a3).mp (e _ _ h)),
         Finset.sum_empty, mul_zero]
    · dsimp only [ν]; rw [if_neg c]; refine Finset.sum_eq_zero fun i P => ?_
      rw [show Finset.univ.filter (fun s => boundaryNext (2 ^ w) K π s (F i) = y') = ∅ by
       ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, g i (Finset.mem_range.mp P) s]; rintro rfl
       exact c (Finset.mem_image_of_mem F (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))),
       Finset.sum_empty, mul_zero]
 convert (boundary_chain_duality (2 ^ w) K π _ ν hv hq hν).2.1 using 1
 symm; rw [← Finset.sum_subset Z fun _ _ h => by simp [ν, h]]
 trans ∑ _y ∈ S, 1 / (w : ℝ) * (1 - binaryEntropy ((f₀ : ℝ) / M))
 · refine Finset.sum_congr rfl fun y hy => ?_
   obtain ⟨i, P, rfl⟩ := Finset.mem_image.mp hy; dsimp only [ν]; rw [if_pos hy]; congr 1
   have hr : ∀ s, (boundaryPre π s (F i) : ℝ) / F i = 1 / 2 := fun s => by
    rw [k i (Finset.mem_range.mp P) s, show (F i : ℝ) = 2 * ((2 ^ i * (K * C) : ℕ) : ℝ) by
     dsimp [F]; push_cast; ring]
    have o : 0 < C := by omega
    have : (0 : ℝ) < ((2 ^ i * (K * C) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    field_simp
   have o : 0 < C := by omega
   set G : ℝ := (f₀ : ℝ) / M; have ad : 0 < G := by positivity
   have X : 1 - G = (C : ℝ) / M := by
    have : (f₀ : ℝ) + C = M := by exact_mod_cast (show f₀ + C = M by omega)
    simp only [G]; field_simp; linarith
   have v : 0 < 1 - G := by rw [X]; positivity
   unfold boundaryLocalKL binaryEntropy
   rw [Fin.sum_univ_two, hr 0, hr 1, show matchedSource π 0 = G by
    rw [matchedSource, contiguous_freq hc 0]; rfl, show matchedSource π 1 = 1 - G by
    rw [matchedSource, contiguous_freq hc 1, X]; rfl, div_div_eq_mul_div, div_one,
    div_div_eq_mul_div, div_one, mul_comm G 2, mul_comm (1 - G) 2,
    Real.log_mul two_ne_zero ad.ne', Real.log_mul two_ne_zero v.ne']
   have := log_two_ne_zero; field_simp; ring
 · rw [Finset.sum_const, a2, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]

/-- Deterministic `w`-cycle binary lower bound for every word length `w >= 1` and precision
exponent `kappa : Nat`:
`1 - h_2(2 ^ (w - 1) * 2 ^ kappa / (2 ^ w * 2 ^ kappa + 1)) <= worstCaseRedundancy w kappa 2`.
At `w = 1` this gives `binarySupremum (2 ^ kappa) <= worstCaseRedundancy 1 kappa 2`. -/
theorem multiword_binary_cycle_lower_bound (w κ : ℕ) (hw : 1 ≤ w) :
    1 - binaryEntropy
        ((2 ^ (w - 1) : ℝ) * (2 ^ κ : ℝ) / ((2 ^ w : ℝ) * (2 ^ κ : ℝ) + 1)) ≤
      worstCaseRedundancy w κ 2 := by
 set K := 2 ^ κ; set D := 2 ^ w * K + 1; set F : ℝ := (2 ^ (w - 1) : ℝ) * K / ((2 ^ w : ℝ) * K + 1)
 have N : (0 : ℝ) < D := by positivity
 have G : (D : ℝ) = (2 ^ w : ℝ) * K + 1 := by simp only [D]; push_cast; rfl
 have Q : 0 < F := by positivity
 have V : F < 1 := (div_lt_one (by positivity)).mpr <| by
  have : (2 : ℝ) * 2 ^ (w - 1) = 2 ^ w := by conv_rhs => rw [show w = w - 1 + 1 by omega, pow_succ']
  nlinarith [show (0 : ℝ) < (2 ^ (w - 1) : ℝ) * K by positivity]
 let C : ℕ → ℕ := fun m => (2 ^ (w - 1) * K * 2 ^ m + D - 1) / D
 let J : ℕ → ℝ := fun m => (C m : ℝ) / 2 ^ m
 have S : Filter.Tendsto J Filter.atTop (nhds F) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
   (by have W : Filter.Tendsto (fun m : ℕ => ((1 / 2 : ℝ)) ^ m) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
       simpa using tendsto_const_nhds.add W)
   (fun m => by
    have := Nat.div_add_mod (2 ^ (w - 1) * K * 2 ^ m + D - 1) D
    have := Nat.mod_lt (2 ^ (w - 1) * K * 2 ^ m + D - 1) (by positivity : 0 < D)
    have c : (2 ^ (w - 1) : ℝ) * K * 2 ^ m ≤ D * C m := by exact_mod_cast (by dsimp [C]; omega)
    simp only [F, J, ← G]; rw [div_le_div_iff₀ N (by positivity)]; linarith)
   fun m => by
    have := Nat.div_add_mod (2 ^ (w - 1) * K * 2 ^ m + D - 1) D
    have c : (D : ℝ) * C m ≤ (2 ^ (w - 1) : ℝ) * K * 2 ^ m + D := by
     exact_mod_cast (by dsimp [C]; omega)
    simp only [F, J, ← G]
    rw [show (2 ^ (w - 1) : ℝ) * K / D + ((2 : ℝ) ^ m)⁻¹ =
      ((2 ^ (w - 1) : ℝ) * K * 2 ^ m + D) / (D * 2 ^ m) by field_simp,
     div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
 have P : ContinuousAt (fun x => 1 - binaryEntropy x) F := continuousAt_const.sub <|
  (((continuousAt_id.neg.mul (Real.continuousAt_log Q.ne')).sub
   ((continuousAt_const.sub continuousAt_id).mul
    ((Real.continuousAt_log (show 1 - F ≠ 0 by linarith)).comp
     (continuousAt_const.sub continuousAt_id)))).div_const _)
 obtain ⟨_, Y, _, _, _, _⟩ := rans_redundancy_wellposed w κ 2 hw (by omega)
 rw [show (2 ^ (w - 1) : ℝ) * 2 ^ κ / (2 ^ w * 2 ^ κ + 1) = F by simp [F, K]]
 exact le_of_tendsto_of_tendsto (P.tendsto.comp S) tendsto_const_nhds
  (Filter.eventually_atTop.mpr ⟨2 * D, fun m Z => by
   obtain ⟨e, X⟩ := binary_wcycle_family_redundancy w κ m hw (Z.trans Nat.lt_two_pow_self.le)
   exact Y.1 ⟨m, _, e, by
    simpa only [Function.comp_apply, J, C, D, K, Nat.cast_pow, Nat.cast_ofNat] using X⟩⟩)

/-- Comparison with Szewczyk (2026, Section IV-B, Corollary 1, p. 6): for every `kappa >= 1`
(`K = 2 ^ kappa >= 2`), our single-parameter ceiling family `f_0(m) = ceil(K * 2 ^ m / (2 K + 1))`
coincides identically with Corollary 1's table `2 ^ m / 2 - (K - 1)` at `m = 2 * kappa + 2`
(`M = 4 K ^ 2`), and achieves strictly larger asymptotic mean redundancy than Corollary 1's
`M = 4 K ^ 2` bound for every dyadic table size `M = 2 ^ m >= 8 K ^ 2` (`m >= 2 * kappa + 3`).
-/
theorem binary_family_improves_szewczyk_corollary1 (κ : ℕ) (hκ : 1 ≤ κ) :
    let K := 2 ^ κ
    let D := 2 * K + 1
    let f₀ : ℕ → ℕ := fun m => (K * 2 ^ m + D - 1) / D
    f₀ (2 * κ + 2) = 2 ^ (2 * κ + 2) / 2 - (K - 1) ∧
    ∀ m : ℕ, 2 * κ + 3 ≤ m →
      1 - binaryEntropy ((f₀ (2 * κ + 2) : ℝ) / (2 ^ (2 * κ + 2) : ℝ)) <
        1 - binaryEntropy ((f₀ m : ℝ) / (2 ^ m : ℝ)) := by
 intro K D f₀; have Q : 2 ≤ K := le_self_pow₀ (by norm_num) (by omega)
 have N : 0 < D := by positivity
 have F : 2 ^ (2 * κ + 2) = 4 * K * K := by dsimp [K]; rw [pow_add, two_mul, pow_add]; ring
 have P : f₀ (2 * κ + 2) = 2 * K * K - K + 1 := by
  dsimp [f₀]; rw [F, show K * (4 * K * K) + D - 1 = K - 1 + (2 * K * K - K + 1) * D by
   dsimp [D]; zify [show K ≤ 2 * K * K by nlinarith, show 1 ≤ K by omega,
    show 1 ≤ K * (4 * K * K) + (2 * K + 1) by omega]; ring,
   Nat.add_mul_div_right _ _ N, Nat.div_eq_zero_iff.mpr (Or.inr (by dsimp [D]; omega)), zero_add]
 refine ⟨by rw [P, F, show 4 * K * K = 2 * (2 * K * K) by ring, Nat.mul_div_right _ two_pos]
            have : K ≤ 2 * K * K := by nlinarith
            omega, fun m g => ?_⟩
 have Y : 8 * K * K ≤ 2 ^ m := (show 8 * K * K = 2 ^ (2 * κ + 3) by
  rw [pow_succ, F]; ring).trans_le (Nat.pow_le_pow_right (by omega) g)
 set J : ℝ := (f₀ m : ℝ) / 2 ^ m; set C : ℝ := (f₀ (2 * κ + 2) : ℝ) / 2 ^ (2 * κ + 2)
 have Z : D * f₀ m ≤ K * 2 ^ m + 2 * K := by
  have := Nat.div_add_mod (K * 2 ^ m + D - 1) D; dsimp [f₀, D] at *; omega
 have c : 0 < f₀ m := Nat.pos_of_ne_zero fun h => by
  have := Nat.div_add_mod (K * 2 ^ m + D - 1) D; have := Nat.mod_lt (K * 2 ^ m + D - 1) N
  have : 0 < K * 2 ^ m := by positivity
  have k : D * ((K * 2 ^ m + D - 1) / D) = 0 := by change D * f₀ m = 0; rw [h, mul_zero]
  omega
 have G : 0 < J := by positivity
 have X : J < C := (div_lt_div_iff₀ (by positivity) (by positivity)).mpr <| by
  exact_mod_cast lt_of_mul_lt_mul_left (a := D) (by
   rw [F, P]; refine ((mul_assoc D _ _).symm.trans_le (Nat.mul_le_mul_right _ Z)).trans_lt ?_
   dsimp [D]; zify [show K ≤ 2 * K * K by nlinarith]
   have : (8 : ℤ) * K * K ≤ 2 ^ m := by exact_mod_cast Y
   have : (2 : ℤ) ≤ K := by exact_mod_cast Q
   nlinarith) N.le
 have e : C < 1 / 2 := by
  simp only [C, P, show (2 : ℝ) ^ (2 * κ + 2) = 4 * K * K by exact_mod_cast F]
  rw [div_lt_div_iff₀ (by positivity) two_pos, Nat.cast_add,
   Nat.cast_sub (show K ≤ 2 * K * K by nlinarith)]; push_cast
  nlinarith [show (2 : ℝ) ≤ K by exact_mod_cast Q]
 refine sub_lt_sub_left (div_lt_div_of_pos_right ?_ log_two_pos) 1
 exact za0 X (f := fun x => -x * Real.log x - (1 - x) * Real.log (1 - x))
  (f' := fun x => Real.log (1 - x) - Real.log x) (fun x W => by
   have S : 0 < x := G.trans_le W.1; have V : 0 < 1 - x := by linarith [W.2]
   exact (((hasDerivAt_id' x).neg.mul (Real.hasDerivAt_log S.ne')).sub
    (((hasDerivAt_id' x).const_sub 1).mul ((Real.hasDerivAt_log V.ne').comp x
     ((hasDerivAt_id' x).const_sub 1)))).congr_deriv (by
      dsimp; field_simp [S.ne', V.ne']; ring))
  fun x W => sub_pos.mpr (Real.log_lt_log (G.trans W.1) (by linarith [W.2]))

/-- Exact leading `1 / (8 K ^ 2 ln 2)` asymptotics of `binarySupremum K` and `spechtRedundancy K`,
together with the exact fourth-order gap law
`K ^ 4 * (spechtRedundancy K - binarySupremum K) -> 1 / (72 ln 2)` as `K -> infinity`. -/
theorem binary_and_specht_exact_asymptotics :
    Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ 2 * binarySupremum K)
      Filter.atTop (nhds (1 / (8 * Real.log 2))) ∧
    Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ 2 * spechtRedundancy K)
      Filter.atTop (nhds (1 / (8 * Real.log 2))) ∧
    Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ 4 * (spechtRedundancy K - binarySupremum K))
      Filter.atTop (nhds (1 / (72 * Real.log 2))) := by
 have Q : Filter.Tendsto (fun K : ℕ => (1 : ℝ) / K) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
 have G : Filter.Tendsto (fun K : ℕ => (1 : ℝ) + 1 / K) Filter.atTop (nhds 1) := by
  simpa using tendsto_const_nhds.add Q
 have F : Filter.Tendsto (fun K : ℕ => (2 : ℝ) + 1 / K) Filter.atTop (nhds 2) := by
  simpa using tendsto_const_nhds.add Q
 have D : ∀ {f l u : ℕ → ℝ} {L : ℝ}, Filter.Tendsto l Filter.atTop (nhds L) →
   Filter.Tendsto u Filter.atTop (nhds L) → (∀ K : ℕ, 1 ≤ K → l K ≤ f K ∧ f K ≤ u K) →
   Filter.Tendsto f Filter.atTop (nhds L) := fun c e h =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le' c e
   (Filter.eventually_atTop.mpr ⟨1, fun K C => (h K C).1⟩)
   (Filter.eventually_atTop.mpr ⟨1, fun K C => (h K C).2⟩)
 have P : ∀ K : ℕ, 1 ≤ K → (K : ℝ) ^ 2 * spechtRedundancy K ≤ 1 / (8 * Real.log 2) :=
  fun K C => by
   have S : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr C
   rw [spechtRedundancy_eq, ← mul_div_assoc, ← div_div]
   exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (spechtNat_lt_inv_eight_sq S).le (sq_nonneg _)).trans_eq (by field_simp)) log_two_pos.le
 have J : ∀ K : ℕ, 1 ≤ K → binarySupremum K ≤ spechtRedundancy K := fun K C => by
  rw [binarySupremum_eq_binaryNat K C, spechtRedundancy_eq]
  exact div_le_div_of_nonneg_right (binaryNat_lt_spechtNat (Nat.one_le_cast.mpr C)).le
   log_two_pos.le
 have V : Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ 2 * binarySupremum K)
   Filter.atTop (nhds (1 / (8 * Real.log 2))) := D
  (l := fun K => 1 / (2 * (2 + 1 / (K : ℝ)) ^ 2) / Real.log 2)
  (by have h := ((tendsto_const_nhds (x := (1 : ℝ))).div ((F.pow 2).const_mul 2)
       (by norm_num)).div_const (Real.log 2)
      rwa [div_div, show (2 : ℝ) * 2 ^ 2 = 8 by norm_num] at h)
  tendsto_const_nhds fun K C =>
  ⟨by rw [binarySupremum_eq_binaryNat K C, ← mul_div_assoc]
      have Z : 1 / (2 * (2 + 1 / (K : ℝ)) ^ 2) = (K : ℝ) ^ 2 * (1 / (2 * (2 * K + 1) ^ 2)) := by
       field_simp
      exact div_le_div_of_nonneg_right (Z.trans_le (mul_le_mul_of_nonneg_left
       (binaryNat_gt (Nat.one_le_cast.mpr C)).le (sq_nonneg _))) log_two_pos.le,
   (mul_le_mul_of_nonneg_left (J K C) (sq_nonneg _)).trans (P K C)⟩
 have X : Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ 3 * binarySlope K) Filter.atTop (nhds (1 / 6)) :=
  D (l := fun K => 4 / (3 * (2 + 1 / (K : ℝ)) ^ 3))
   (u := fun K => (8 + 8 * (1 / (K : ℝ)) + 3 * (1 / (K : ℝ)) ^ 2) /
    (6 * (1 + 1 / (K : ℝ)) * (2 + 1 / (K : ℝ)) ^ 3))
   (by have h := (tendsto_const_nhds (x := (4 : ℝ))).div ((F.pow 3).const_mul 3) (by norm_num)
       rwa [show (4 : ℝ) / (3 * 2 ^ 3) = 1 / 6 by norm_num] at h)
   (by have h := (((tendsto_const_nhds (x := (8 : ℝ))).add (Q.const_mul 8)).add
        ((Q.pow 2).const_mul 3)).div ((G.const_mul 6).mul (F.pow 3)) (by norm_num)
       rwa [show ((8 : ℝ) + 8 * 0 + 3 * 0 ^ 2) / (6 * 1 * 2 ^ 3) = 1 / 6 by norm_num] at h)
   fun K C => by
   have W := binarySlope_bounds (Nat.one_le_cast.mpr C)
   exact ⟨(show 4 / (3 * (2 + 1 / (K : ℝ)) ^ 3) = (K : ℝ) ^ 3 * (4 / (3 * (2 * K + 1) ^ 3)) by
     field_simp).trans_le
     (mul_le_mul_of_nonneg_left W.1.le (by positivity)),
    (mul_le_mul_of_nonneg_left W.2.1.le (by positivity)).trans_eq (by field_simp)⟩
 have N : (1 / (72 * Real.log 2) : ℝ) = (1 / 6) ^ 2 / (2 * Real.log 2) := by
  rw [← div_div, ← div_div]; congr 1; norm_num
 refine ⟨V, D V tendsto_const_nhds fun K C =>
  ⟨mul_le_mul_of_nonneg_left (J K C) (sq_nonneg _), P K C⟩, D
  (l := fun K => ((K : ℝ) ^ 3 * binarySlope K) ^ 2 / (2 * Real.log 2))
  (u := fun K => (1 + 1 / (K : ℝ)) ^ 2 * ((K : ℝ) ^ 3 * binarySlope K) ^ 2 / (2 * Real.log 2))
  (N ▸ (X.pow 2).div_const (2 * Real.log 2))
  (by simpa only [one_pow, one_mul, ← N] using
   ((G.pow 2).mul (X.pow 2)).div_const (2 * Real.log 2)) fun K C => ?_⟩
 have Y := za5 (Nat.one_le_cast.mpr C)
 rw [spechtRedundancy_eq, binarySupremum_eq_binaryNat K C, ← sub_div, ← mul_div_assoc]
 exact ⟨(show ((K : ℝ) ^ 3 * binarySlope K) ^ 2 / (2 * Real.log 2) =
   (K : ℝ) ^ 4 * ((K : ℝ) ^ 2 * binarySlope K ^ 2 / 2) / Real.log 2 by field_simp).trans_le
   (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Y.1 (by positivity)) log_two_pos.le),
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Y.2 (by positivity))
   log_two_pos.le).trans_eq (by field_simp)⟩
private lemma log_two_bounds : (6929 / 10000 : ℝ) < Real.log 2 ∧ Real.log 2 < 6932 / 10000 := by
 have : Real.log 2 = Real.log (1 + 1 / 2) + Real.log (1 + 1 / 3) := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
 have C := log_one_add_inv_series_bounds (by norm_num : (0 : ℝ) < 2)
 have D := log_one_add_inv_series_bounds (by norm_num : (0 : ℝ) < 3)
 exact ⟨by linarith, by linarith⟩
private lemma chordGap_symm_lt {a u : ℝ} (ha : 0 < a) (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    chordGap a (1 - u) < chordGap a u := by
 let f : ℝ → ℝ := fun t => chordGap a t - chordGap a (1 - t)
 let g : ℝ → ℝ := fun t => (2 * a + 1) / ((a + t) * (a + (1 - t))) - 2 * Real.log (1 + 1 / a)
 have G : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f (g t) t := fun t C => by
  have N : 0 < a + t := by linarith [C.1]
  have P : 0 < a + (1 - t) := by linarith [C.2]
  exact ((hasDerivAt_chordGap ha N).sub ((hasDerivAt_chordGap ha P).comp t
   ((hasDerivAt_id' t).const_sub 1))).congr_deriv (by dsimp [g]; field_simp; ring)
 have D : ∀ {x y}, 0 ≤ x → x < y → y ≤ 1 / 2 → g y < g x := fun Q J S =>
  sub_lt_sub_right (div_lt_div_of_pos_left (by positivity)
   (mul_pos (by linarith) (by linarith)) (by nlinarith)) _
 rcases lt_or_ge (g u) 0 with F | F
 · have h := za0 (f := fun x => -f x) hu1 (fun t C => (G t ⟨hu0.le.trans C.1, C.2⟩).neg)
    fun t C => neg_pos.mpr ((D hu0.le C.1 C.2.le).trans F)
   dsimp [f] at h; norm_num at h; linarith
 · have h := za0 hu0 (fun t C => G t ⟨C.1, C.2.trans hu1.le⟩)
    fun t C => F.trans_lt (D C.1.le C.2 hu1.le)
   simp only [f, chordGap_zero, sub_zero, chordGap_one] at h; linarith
private lemma parabCoeff_gt {K : ℝ} (hK : 1 ≤ K) :
    31 / (18 * (2 * K + 1) ^ 2) < parabCoeff K := by
 unfold parabCoeff
 refine lt_of_le_of_lt ?_ (sub_lt_sub_right (log_one_add_inv_series_bounds (by positivity)).1 _)
 field_simp; have : 0 < (2 * K + 1) ^ 2 := by positivity
 nlinarith [show 31 * (3 * (K + 1) * (2 * K + 1)) ≤ 18 * (3 * (2 * K + 1) ^ 2 + 2 * (K + 1)) by
  nlinarith]
private lemma zc1 {p₀ n₀ n₁ : ℝ} (hp₀ : 0 < p₀) (hh : p₀ ≤ 1 / 2) (h00 : 0 ≤ n₀)
 (h01 : n₀ ≤ p₀) (h10 : 0 ≤ n₁) (h11 : n₁ ≤ 1 - p₀) :
 let w := min (n₀ + n₁) (1 - (n₀ + n₁))
 (if w ≤ p₀ then w * (p₀ - w) / p₀ else (w - p₀) * (1 - w) / (1 - p₀)) ≤
   n₀ * (p₀ - n₀) / p₀ + n₁ * (1 - p₀ - n₁) / (1 - p₀) := by
 have D : 0 < 1 - p₀ := by linarith
 have G : ∀ a b, 0 ≤ a → a ≤ p₀ → 0 ≤ b → b ≤ 1 - p₀ → a + b ≤ 1 / 2 →
   (if a + b ≤ p₀ then (a + b) * (p₀ - (a + b)) / p₀
    else (a + b - p₀) * (1 - (a + b)) / (1 - p₀)) ≤
    a * (p₀ - a) / p₀ + b * (1 - p₀ - b) / (1 - p₀) := fun a b C J F P N => by
  split_ifs
  · field_simp; nlinarith [mul_nonneg C F, sq_nonneg b]
  · field_simp
    have : 0 ≤ (p₀ - a) * (a + p₀ * (1 - 2 * (a + b))) :=
     mul_nonneg (by linarith) (add_nonneg C (mul_nonneg hp₀.le (by linarith)))
    nlinarith
 rcases le_total (n₀ + n₁) (1 / 2) with h | h
 · simpa only [min_eq_left (by linarith : n₀ + n₁ ≤ 1 - (n₀ + n₁))] using
    G n₀ n₁ h00 h01 h10 h11 h
 · simpa only [min_eq_right (by linarith : 1 - (n₀ + n₁) ≤ n₀ + n₁),
    show p₀ - n₀ + (1 - p₀ - n₁) = 1 - (n₀ + n₁) by ring, sub_sub_cancel, mul_comm (p₀ - n₀),
    mul_comm (1 - p₀ - n₁)] using
    G (p₀ - n₀) (1 - p₀ - n₁) (by linarith) (by linarith) (by linarith) (by linarith)
     (by linarith)
private lemma zc2 {M K y : ℕ} {π : Fin M → Fin 2} (hK : 1 ≤ K) (hM : 1 ≤ M)
 (hfp : ∀ s, 0 < spreadFreq π s) (ha : y / M = K) :
 let Kr : ℝ := K; let p₀ := matchedSource π 0
 let n₀ := (spreadPrefixCount π 0 (y % M) : ℝ) / M
 let n₁ := (spreadPrefixCount π 1 (y % M) : ℝ) / M
 let u := ((y % M : ℕ) : ℝ) / M; let w := min u (1 - u)
 0 ≤ n₀ ∧ n₀ ≤ p₀ ∧ 0 ≤ n₁ ∧ n₁ ≤ 1 - p₀ ∧ n₀ + n₁ = u ∧ 0 ≤ w ∧ w ≤ 1 / 2 ∧
 chordGap Kr u ≤ chordGap Kr w ∧
 chordGap Kr w ≤ binaryNat Kr + binarySlope Kr * (w - Kr / (2 * Kr + 1)) ∧
 Real.log 2 * boundaryLocalKL π (matchedSource π) y ≤
  chordGap Kr u - parabCoeff Kr * (n₀ * (p₀ - n₀) / p₀ + n₁ * (1 - p₀ - n₁) / (1 - p₀)) := by
 intro Kr p₀ n₀ n₁ u w; have P : 1 ≤ Kr := Nat.one_le_cast.mpr hK; have D : 0 < Kr := by positivity
 have X : M ≤ y := (Nat.le_mul_of_pos_left M hK).trans ((Nat.le_div_iff_mul_le hM).mp ha.ge)
 have c : p₀ + matchedSource π 1 = 1 := by
  simpa [Fin.sum_univ_two] using (matchedSource_valid hM hfp).2
 have F : matchedSource π 1 = 1 - p₀ := by linarith
 have S : n₀ + n₁ = u := by
  have : (spreadPrefixCount π 0 (y % M) : ℝ) + spreadPrefixCount π 1 (y % M) = (y % M : ℕ) := by
   have N := spreadPrefixCount_sum π (Nat.mod_lt y hM).le; rw [Fin.sum_univ_two] at N
   exact_mod_cast N
  simp only [n₀, n₁, u, ← add_div, this]
 have V : 0 ≤ u := by positivity
 have e : u < 1 := (div_lt_one (Nat.cast_pos.mpr hM)).mpr (Nat.cast_lt.mpr (Nat.mod_lt y hM))
 have J : 0 ≤ w := le_min V (by linarith)
 have W : w ≤ 1 / 2 := by linarith [min_le_left u (1 - u), min_le_right u (1 - u)]
 have Q : chordGap Kr u ≤ chordGap Kr w := by
  rcases le_or_gt u (1 / 2) with h | h
  · rw [show w = u from min_eq_left (by linarith)]
  · rw [show w = 1 - u from min_eq_right (by linarith)]
    have := chordGap_symm_lt D (by linarith : 0 < 1 - u) (by linarith)
    rw [sub_sub_cancel] at this; exact this.le
 have C := boundaryLocalKL_residual_identity π hM hfp X; rw [ha, Fin.sum_univ_two] at C
 have G : ∀ t : Fin 2, parabCoeff Kr * (((spreadPrefixCount π t (y % M) : ℝ) / M) *
   (matchedSource π t - (spreadPrefixCount π t (y % M) : ℝ) / M) / matchedSource π t) ≤
   matchedSource π t * chordGap Kr ((spreadPrefixCount π t (y % M) : ℝ) / spreadFreq π t) :=
  fun t => by
   have k : (0 : ℝ) < spreadFreq π t := Nat.cast_pos.mpr (hfp t)
   have Z : (0 : ℝ) < M := Nat.cast_pos.mpr hM
   refine (le_of_eq (by unfold matchedSource; field_simp)).trans (mul_le_mul_of_nonneg_left
    (chordGap_ge_parab D ⟨by positivity, (div_le_one k).mpr
     (Nat.cast_le.mpr (spreadPrefixCount_le_freq π t _))⟩) (by unfold matchedSource; positivity))
 have g := G 0; have Y := G 1
 rw [show parabCoeff Kr * ((spreadPrefixCount π 1 (y % M) : ℝ) / M *
  (matchedSource π 1 - (spreadPrefixCount π 1 (y % M) : ℝ) / M) / matchedSource π 1) =
  parabCoeff Kr * (n₁ * (1 - p₀ - n₁) / (1 - p₀)) by rw [F]] at Y
 exact ⟨by positivity, div_le_div_of_nonneg_right
  (Nat.cast_le.mpr (spreadPrefixCount_le_freq π 0 _)) (by positivity), by positivity,
  F ▸ div_le_div_of_nonneg_right (Nat.cast_le.mpr (spreadPrefixCount_le_freq π 1 _))
   (by positivity), S, J, W, Q,
  ((chordGap_binary_quad P ⟨J, by linarith⟩).2).trans (sub_le_self _ (by positivity)), by
  have N := add_le_add g Y; rw [← mul_add] at N; exact C.trans_le (sub_le_sub_left N _)⟩
private lemma zc3 {M K y : ℕ} {π : Fin M → Fin 2} (hK : 1 ≤ K) (hM : 1 ≤ M)
 (hfp : ∀ s, 0 < spreadFreq π s) (ha : K < y / M) :
 Real.log 2 * boundaryLocalKL π (matchedSource π) y ≤ spechtNat ((K : ℝ) + 1) := by
 have C : (0 : ℝ) < (y / M : ℕ) := Nat.cast_pos.mpr (by omega)
 have F := boundaryLocalKL_residual_identity π hM hfp
  ((Nat.le_mul_of_pos_left M hK).trans ((Nat.le_div_iff_mul_le hM).mp ha.le))
 have D : 0 ≤ ∑ s, matchedSource π s *
   chordGap (y / M : ℕ) ((spreadPrefixCount π s (y % M) : ℝ) / spreadFreq π s) :=
  Finset.sum_nonneg fun s _ => mul_nonneg (by unfold matchedSource; positivity)
   (chordGap_nonneg C ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (hfp s))).mpr
    (Nat.cast_le.mpr (spreadPrefixCount_le_freq π s _))⟩)
 exact ((by linarith : _ ≤ chordGap _ _).trans (chordGap_le_spechtNat C ⟨by positivity,
  (div_le_one (Nat.cast_pos.mpr hM)).mpr (Nat.cast_le.mpr (Nat.mod_lt y hM).le)⟩)).trans
  (spechtNat_strictAntiOn.antitoneOn (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr C)
   (by exact_mod_cast (show K + 1 ≤ y / M by omega)))
private lemma zc4 {M K : ℕ} {π : Fin M → Fin 2} (hv : ValidPeriodSpread 2 K M 2 π)
 (hpl : matchedSource π 0 ≤ (K : ℝ) / (2 * (K : ℝ) + 1)) (hh : matchedSource π 0 ≤ 1 / 2)
 {z : ℕ} (hz : z ∈ Finset.Ico (K * M) (2 * (K * M))) :
 Real.log 2 * boundaryLocalKL π (matchedSource π) z ≤ binaryNat (K : ℝ) ∧
 (Real.log 2 * boundaryLocalKL π (matchedSource π) z = binaryNat (K : ℝ) →
   (2 * K + 1) * spreadFreq π 0 = K * M ∧
     spreadPrefixCount π 0 (spreadFreq π 0) = spreadFreq π 0) := by
 have hK := hv.2.1; have W := hv.2.2.1; have V := hv.2.2.2.2
 set G : ℝ := (K : ℝ); set l := G / (2 * G + 1); set C := matchedSource π 0
 have J : 1 ≤ G := Nat.one_le_cast.mpr hK; have Z : 0 < G := by positivity
 have Q : 0 < C := (matchedSource_valid W V).1 0
 have a1 := binarySlope_pos J; have S := parabCoeff_pos Z
 rcases lt_or_eq_of_le ((Nat.le_div_iff_mul_le W).mpr (Finset.mem_Ico.mp hz).1) with hg | he
 · have N : Real.log 2 * boundaryLocalKL π (matchedSource π) z < binaryNat G :=
    (zc3 hK W V hg).trans_lt
     (by linarith [spechtNat_step_gt_four_gap J, binaryNat_lt_spechtNat J])
   exact ⟨N.le, fun h => absurd h N.ne⟩
 · obtain ⟨X, o, Y, v, a4, a8, am, af, ae, ag⟩ := zc2 hK W V he.symm
   set u : ℝ := ((z % M : ℕ) : ℝ) / M; set w := min u (1 - u)
   have P := mul_le_mul_of_nonneg_left (zc1 Q hh X o Y v) S.le
   rw [a4] at P; change _ ≤ parabCoeff G * _ at P; by_cases k : w ≤ C
   · rw [if_pos k] at P
     have ad : 0 ≤ parabCoeff G * (w * (C - w) / C) :=
      mul_nonneg S.le (div_nonneg (mul_nonneg a8 (by linarith)) Q.le)
     have ah : binarySlope G * (w - l) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos a1.le (by linarith)
     refine ⟨by linarith, fun hq => ?_⟩
     have aa : w = l := by nlinarith
     have g : C = l := by linarith
     have a7 : u = C := by
      by_contra a3
      have a6 : 1 / 2 < u := by
       by_contra h; exact a3 ((min_eq_left (by linarith) : w = u).symm.trans (aa.trans g.symm))
      have a9 : w = 1 - u := min_eq_right (by linarith)
      have al : u < 1 := (div_lt_one (Nat.cast_pos.mpr W)).mpr (Nat.cast_lt.mpr (Nat.mod_lt z W))
      have := chordGap_symm_lt Z (by linarith : 0 < 1 - u) (by linarith)
      rw [sub_sub_cancel, ← a9] at this; linarith
     have a0 : (2 * K + 1) * spreadFreq π 0 = K * M := by
      have : (spreadFreq π 0 : ℝ) / M = G / (2 * G + 1) := g
      rw [div_eq_div_iff (by positivity) (by positivity)] at this
      have : (2 * (K : ℝ) + 1) * spreadFreq π 0 = K * M := by dsimp only [G] at this; linarith
      exact_mod_cast this
     have c : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
     have a5 : z % M = spreadFreq π 0 := by exact_mod_cast (div_left_inj' c).mp a7
     set D : ℝ := (spreadPrefixCount π 0 (z % M) : ℝ) / M
     set F : ℝ := (spreadPrefixCount π 1 (z % M) : ℝ) / M
     have aj : 0 ≤ D * (C - D) / C := div_nonneg (mul_nonneg X (by linarith)) Q.le
     have ak : 0 ≤ F * (1 - C - F) / (1 - C) :=
      div_nonneg (mul_nonneg Y (by linarith)) (by linarith)
     have ai : D * (C - D) / C + F * (1 - C - F) / (1 - C) = 0 := by nlinarith
     have ab : D * (C - D) = 0 :=
      (div_eq_zero_iff.mp (by linarith : D * (C - D) / C = 0)).resolve_right Q.ne'
     have ac : F * (1 - C - F) = 0 :=
      (div_eq_zero_iff.mp (by linarith : F * (1 - C - F) / (1 - C) = 0)).resolve_right
       (by linarith)
     have a6 : l < 1 / 2 := (div_lt_div_iff₀ (by positivity) two_pos).mpr (by linarith)
     have a2 : D = C := by
      rcases mul_eq_zero.mp ab with h | h
      · rcases mul_eq_zero.mp ac with h' | h' <;> linarith
      · linarith
     exact ⟨a0, a5 ▸ (by exact_mod_cast (div_left_inj' c).mp a2 :
      spreadPrefixCount π 0 (z % M) = spreadFreq π 0)⟩
   · rw [if_neg k] at P
     have h1 : parabCoeff G / 2 * (w - C) ≤
       parabCoeff G * ((w - C) * (1 - w) / (1 - C)) := by
      have : 1 / 2 ≤ (1 - w) / (1 - C) := (div_le_div_iff₀ two_pos (by linarith)).mpr (by linarith)
      have e := mul_le_mul_of_nonneg_left this (mul_nonneg S.le (by linarith : 0 ≤ w - C))
      linarith [show parabCoeff G * (w - C) * ((1 - w) / (1 - C)) =
       parabCoeff G * ((w - C) * (1 - w) / (1 - C)) by ring]
     have h2 : binarySlope G < parabCoeff G / 2 :=
      ((binarySlope_bounds J).2.2).trans <| lt_of_le_of_lt
       (show 5 / (3 * (2 * G + 1) ^ 3) ≤ 31 / (18 * (2 * G + 1) ^ 2) / 2 by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show 0 < (2 * G + 1) ^ 2 by positivity])
       (div_lt_div_of_pos_right (parabCoeff_gt J) two_pos)
     have N : Real.log 2 * boundaryLocalKL π (matchedSource π) z < binaryNat G := by
      nlinarith [mul_lt_mul_of_pos_right h2 (show 0 < w - C by linarith)]
     exact ⟨N.le, fun h => absurd h N.ne⟩
private lemma zc5 {M K : ℕ} {π : Fin M → Fin 2} (hK : 1 ≤ K) (hM : 1 ≤ M)
 (hfp : ∀ s, 0 < spreadFreq π s) (hpg : (K : ℝ) / (2 * (K : ℝ) + 1) < matchedSource π 0)
 (hh : matchedSource π 0 ≤ 1 / 2) {y : ℕ} (hy : K * M ≤ y) :
 let Kr : ℝ := K; let p₀ := matchedSource π 0; let s := p₀ - Kr / (2 * Kr + 1)
 let γ := 3 / 4 * parabCoeff Kr - binarySlope Kr; let u := ((y % M : ℕ) : ℝ) / M
 Real.log 2 * boundaryLocalKL π (matchedSource π) y < binaryNat Kr - 3 * binarySlope Kr * s ∨
   (y / M = K ∧ Real.log 2 * boundaryLocalKL π (matchedSource π) y ≤
     binaryNat Kr + binarySlope Kr * s - γ * |min u (1 - u) - p₀|) := by
 intro Kr p₀ s γ u; have F : 1 ≤ Kr := Nat.one_le_cast.mpr hK; have N : 0 < Kr := by positivity
 set C := Kr / (2 * Kr + 1); set m := binarySlope Kr; set c := parabCoeff Kr
 have a6 := binarySlope_pos F; have a7 := binarySlope_bounds F
 have al := parabCoeff_gt F; have G := parabCoeff_pos N; have b1 : 0 < s := sub_pos.mpr hpg
 have P : 0 < p₀ := lt_trans (by positivity) hpg
 have a8 : s ≤ 1 / (2 * (2 * Kr + 1)) := by
  linarith [show 1 / 2 - C = 1 / (2 * (2 * Kr + 1)) by simp only [C]; field_simp; ring]
 have J : 3 * m * s < 5 / (2 * (2 * Kr + 1) ^ 4) :=
  ((mul_le_mul_of_nonneg_left a8 (by positivity)).trans_lt
   (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left a7.2.2 (by norm_num)) (by positivity)))
   |>.trans_eq (by field_simp)
 have h : K = 1 → 565 / 10000 < binaryNat Kr ∧ 3 * m * s < 286 / 10000 := fun Q => by
  have S : Kr = 1 := by simp [Kr, Q]
  have a5 : m = 3 / 4 - Real.log 2 := by simp [m, binarySlope, S]; norm_num
  have au : s ≤ 1 / 6 := by rw [S] at a8; linarith
  refine ⟨?_, by
   linarith [log_two_bounds.1, mul_le_mul_of_nonneg_left au (by positivity : 0 ≤ 3 * m)]⟩
  have : binaryNat Kr = Real.log (1 + 1 / 3) - 1 / 3 * Real.log 2 := by
   unfold binaryNat chordGap; rw [S, Real.log_one]; norm_num
  linarith [(log_one_add_inv_series_bounds (by norm_num : (0 : ℝ) < 3)).1, log_two_bounds.2]
 rcases lt_or_eq_of_le ((Nat.le_div_iff_mul_le hM).mpr hy) with hg | he
 · left; have hl := zc3 hK hM hfp hg
   by_cases Q : K = 1
   · have S : Kr = 1 := by simp [Kr, Q]
     have av := (chordGap_specht_sandwich (a := 2) two_pos ⟨by norm_num, by norm_num⟩
      (u := 1 / 2)).2
     have ak : chordGap 2 (1 / 2) < 1 / 48 := by
      linarith [za6 two_pos, za3 (by norm_num : (0 : ℝ) < 4 * 2 * (2 + 1))]
     have l := log_one_add_inv_series_bounds two_pos
     have a4 : 0 < Real.log (1 + 1 / (2 : ℝ)) := by linarith [l.1]
     have b2 : 1 / Real.log (1 + 1 / 2) < 13 / 5 := (div_lt_iff₀ a4).mpr (by linarith [l.1])
     have b3 : 12 / 5 < 1 / Real.log (1 + 1 / 2) := (lt_div_iff₀ a4).mpr (by linarith [l.2])
     have aw : (1 / 2 - spechtOptU 2) ^ 2 < (1 / 10) ^ 2 :=
      sq_lt_sq' (by unfold spechtOptU; linarith) (by unfold spechtOptU; linarith)
     have k : Real.log 2 * boundaryLocalKL π (matchedSource π) y ≤ spechtNat 2 := by
      rw [Q, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] at hl; exact hl
     linarith only [k, av, ak, aw, (h Q).1, (h Q).2]
   · by_cases h2 : K = 2
     · have S : Kr = 2 := by simp [Kr, h2]
       have hT := binaryNat_gt F; have hU := spechtNat_lt_inv_eight_sq (show 1 ≤ Kr + 1 by linarith)
       change _ ≤ spechtNat (Kr + 1) at hl
       rw [S, show (2 : ℝ) + 1 = 3 by norm_num] at hl hU
       rw [S] at hT J ⊢; norm_num at hT hU J; linarith only [hl, hT, hU, J]
     · have h3 : (3 : ℝ) ≤ Kr := Nat.ofNat_le_cast.mpr (by omega)
       have Z : 5 / (2 * (2 * Kr + 1) ^ 4) ≤ 3 / 4 * (1 / (2 * (Kr + 2) ^ 2 * (2 * Kr + 3))) := by
        field_simp; set d := Kr - 3; have : 0 ≤ d := by linarith
        rw [show Kr = d + 3 by ring]
        linarith [show 3 * (2 * (2 * (d + 3) + 1) ^ 4) -
          5 * (8 * (d + 3 + 2) ^ 2 * (2 * (d + 3) + 3)) =
          96 * d ^ 4 + 1264 * d ^ 3 + 5896 * d ^ 2 + 10864 * d + 5406 by ring,
         show (0 : ℝ) ≤ 96 * d ^ 4 + 1264 * d ^ 3 + 5896 * d ^ 2 + 10864 * d + 5406 by positivity]
       have h4 := spechtNat_step_gt_four_gap F; have hd := spechtNat_step_drop F
       change _ ≤ spechtNat (Kr + 1) at hl; linarith only [hl, h4, hd, J, Z]
 · obtain ⟨aa, ab, ac, ad, aq, o, b5, az, W, b0⟩ := zc2 hK hM hfp he.symm
   set w := min u (1 - u); have ai := mul_le_mul_of_nonneg_left (zc1 P hh aa ab ac ad) G.le
   rw [aq] at ai
   have D : Real.log 2 * boundaryLocalKL π (matchedSource π) y ≤ chordGap Kr w - c *
     (if w ≤ p₀ then w * (p₀ - w) / p₀ else (w - p₀) * (1 - w) / (1 - p₀)) := by linarith
   have V : chordGap Kr w ≤ (1 / Kr - Real.log (1 + 1 / Kr)) * w := by
    simpa [chordGap_zero] using chordGap_tangent_le N ⟨le_rfl, zero_le_one⟩ ⟨o, by linarith⟩
   by_cases X : p₀ < w
   · right; refine ⟨he.symm, ?_⟩
     rw [if_neg X.not_ge] at D; rw [abs_of_pos (sub_pos.mpr X)]
     have b4 : 1 / 3 ≤ C := (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
     have Z : 3 / 4 ≤ (1 - w) / (1 - p₀) :=
      (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
     have Y := mul_le_mul_of_nonneg_left Z (mul_nonneg G.le (sub_pos.mpr X).le)
     have v : c * (w - p₀) * ((1 - w) / (1 - p₀)) = c * ((w - p₀) * (1 - w) / (1 - p₀)) := by ring
     have e3 : m * (w - C) - 3 / 4 * c * (w - p₀) = m * s - γ * (w - p₀) := by
      simp only [s, γ]; ring
     linarith only [D, W, Y, v, e3]
   · rw [if_pos (not_lt.mp X)] at D
     have a3 : 0 ≤ c * (w * (p₀ - w) / p₀) :=
      mul_nonneg G.le (div_nonneg (mul_nonneg o (by linarith)) P.le)
     by_cases Q : K = 1
     · have S : Kr = 1 := by simp [Kr, Q]
       obtain ⟨af, a2⟩ := log_two_bounds
       have aj : c = Real.log 2 - 1 / 2 := by simp [c, parabCoeff, S]; norm_num
       have a5 : m = 3 / 4 - Real.log 2 := by simp [m, binarySlope, S]; norm_num
       by_cases ay : p₀ / 6 ≤ w
       · right; refine ⟨he.symm, ?_⟩; rw [abs_of_nonpos (by linarith)]
         have Z : 1 / 6 ≤ w / p₀ := (div_le_div_iff₀ (by norm_num) P).mpr (by linarith)
         have Y := mul_le_mul_of_nonneg_left Z (mul_nonneg G.le (by linarith : 0 ≤ p₀ - w))
         have v : γ * (p₀ - w) ≤ (m + c / 6) * (p₀ - w) :=
          mul_le_mul_of_nonneg_right (by dsimp [γ]; linarith only [aj, a5, a2]) (by linarith)
         have e3 : c * (p₀ - w) * (w / p₀) = c * (w * (p₀ - w) / p₀) := by ring
         have e4 : m * (w - C) = m * s - m * (p₀ - w) := by dsimp [s]; ring
         linarith only [D, W, Y, v, e3, e4]
       · left; have ⟨et1, et2⟩ := h Q; rw [S] at V D; norm_num at V
         have Y : chordGap 1 w < (1 - Real.log 2) * (1 / 12) := V.trans_lt
          (mul_lt_mul_of_pos_left (by linarith only [ay, hh]) (by linarith only [a2]))
         linarith only [D, a3, Y, af, et1, et2]
     · have h2 : (2 : ℝ) ≤ Kr := Nat.ofNat_le_cast.mpr (by omega)
       by_cases a9 : 3 / 4 * p₀ ≤ w
       · right; refine ⟨he.symm, ?_⟩; rw [abs_of_nonpos (by linarith)]
         have Z : 3 / 4 ≤ w / p₀ := (div_le_div_iff₀ (by norm_num) P).mpr (by linarith)
         have Y := mul_le_mul_of_nonneg_left Z (mul_nonneg G.le (by linarith : 0 ≤ p₀ - w))
         have v : γ * (p₀ - w) ≤ (m + 3 / 4 * c) * (p₀ - w) :=
          mul_le_mul_of_nonneg_right (by dsimp [γ]; linarith only [a6]) (by linarith)
         have e3 : c * (p₀ - w) * (w / p₀) = c * (w * (p₀ - w) / p₀) := by ring
         have e4 : m * (w - C) = m * s - m * (p₀ - w) := by dsimp [s]; ring
         linarith only [D, W, Y, v, e3, e4]
       · left; by_cases ax : p₀ / 5 ≤ w
         · have hq : 4 / 25 * p₀ ≤ w * (p₀ - w) / p₀ :=
            (le_div_iff₀ P).mpr (by nlinarith only [ax, a9])
           have a1 : 4 / 25 * c * C < c * (w * (p₀ - w) / p₀) :=
            (mul_lt_mul_of_pos_left hpg (by positivity)).trans_le
             (by have e := mul_le_mul_of_nonneg_left hq G.le; linarith only [e])
           have ap : m * (w - C) ≤ 3 / 4 * m * s - 1 / 4 * m * C := by
            have Y := mul_le_mul_of_nonneg_left (show w - C ≤ 3 / 4 * p₀ - C by
             linarith only [a9]) a6.le
            have v : m * (3 / 4 * p₀ - C) = 3 / 4 * m * s - 1 / 4 * m * C := by
             change _ = 3 / 4 * m * (p₀ - C) - _; ring
            linarith only [Y, v]
           have g : 0 ≤ C := by positivity
           have ao : 25 / (8 * (2 * Kr + 1) ^ 4) ≤ 4 / 25 * c * C + 1 / 4 * m * C :=
            le_trans (show 25 / (8 * (2 * Kr + 1) ^ 4) ≤
              4 / 25 * (31 / (18 * (2 * Kr + 1) ^ 2)) * C +
               1 / 4 * (4 / (3 * (2 * Kr + 1) ^ 3)) * C by
              simp only [C]; field_simp; have ar : 0 < (2 * Kr + 1) ^ 4 := by positivity
              have k : (25 : ℝ) * 225 ≤ 8 * (62 * Kr * (2 * Kr + 1) + 75 * Kr) := by
               nlinarith only [h2]
              nlinarith only [ar, k])
             (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [al]) g)
              (mul_le_mul_of_nonneg_right (by linarith only [a7.1]) g))
           have a0 : 15 / 4 * m * s < 25 / (8 * (2 * Kr + 1) ^ 4) := by
            have e : (25 : ℝ) / (8 * (2 * Kr + 1) ^ 4) = 5 / 4 * (5 / (2 * (2 * Kr + 1) ^ 4)) := by
             field_simp; ring
            linarith only [J, e]
           linarith only [D, W, a1, ap, ao, a0]
         · have an : 1 / Kr - Real.log (1 + 1 / Kr) < 1 / (2 * Kr ^ 2) := by
            linarith [(log_one_add_inv_series_bounds N).1,
             show 0 < 2 / (3 * (2 * Kr + 1) ^ 3) by positivity,
             show 1 / Kr - 2 / (2 * Kr + 1) = 1 / (Kr * (2 * Kr + 1)) by field_simp; ring,
             one_div_lt_one_div_of_lt (show 0 < 2 * Kr ^ 2 by positivity)
              (show 2 * Kr ^ 2 < Kr * (2 * Kr + 1) by nlinarith only [N])]
           have am : chordGap Kr w < 1 / (20 * Kr ^ 2) := V.trans_lt <|
            (mul_lt_mul'' an (show w < 1 / 10 by linarith) (sub_pos.mpr (za3 N)).le o).trans_eq
             (by ring)
           have Z : 1 / (20 * Kr ^ 2) + 5 / (2 * (2 * Kr + 1) ^ 4) ≤
             1 / (2 * (2 * Kr + 1) ^ 2) := by
            have hq : 0 < (2 * Kr + 1) ^ 2 := by positivity
            have Q : 1 / (20 * Kr ^ 2) ≤ 9 / (25 * (2 * Kr + 1) ^ 2) := by
             rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [h2]
            have ae : 5 / (2 * (2 * Kr + 1) ^ 4) ≤ 1 / (10 * (2 * Kr + 1) ^ 2) := by
             rw [div_le_div_iff₀ (by positivity) (by positivity)]
             have e : (50 : ℝ) ≤ 2 * (2 * Kr + 1) ^ 2 := by nlinarith only [h2]
             nlinarith only [hq, e, show (2 * Kr + 1) ^ 2 * (2 * Kr + 1) ^ 2 = (2 * Kr + 1) ^ 4 by
              ring]
            have ag : 9 / (25 * (2 * Kr + 1) ^ 2) + 1 / (10 * (2 * Kr + 1) ^ 2) ≤
              1 / (2 * (2 * Kr + 1) ^ 2) := by
             rw [div_add_div _ _ (by positivity) (by positivity),
              div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hq]
            linarith only [Q, ae, ag]
           have ah := binaryNat_gt F; linarith only [D, am, a3, J, Z, ah]
private lemma zc6 {s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 6) (ht0 : 0 ≤ t)
 (ht1 : t ≤ (2 / 3 - s) / 2) :
 (2 / 3 - s) * (2 * s + min t (1 / 6 - s)) <
   33 / 10 * t * (2 / 3 - s - t) + (2 / 3 - s) * (59 / 80) * max 0 (3 * s - 2 * t) := by
 set p := 2 / 3 - s; set a := 3 / 2 * s; set b := 1 / 6 - s
 let F : ℝ → ℝ := fun x => 33 / 10 * x * (p - x) + p * (59 / 80) * max 0 (3 * s - 2 * x) -
  p * (2 * s + min x b)
 suffices 0 < F t by dsimp [F] at this; linarith
 have G : ∀ {l r B D : ℝ}, l ≤ t → t ≤ r → 0 < -33 / 10 * l ^ 2 + B * l + D →
   0 < -33 / 10 * r ^ 2 + B * r + D → 0 < -33 / 10 * t ^ 2 + B * t + D :=
  fun {l r B D} hl hr fl fr => by
   rcases eq_or_lt_of_le (hl.trans hr) with h | h
   · obtain rfl : t = l := by linarith only [hl, hr, h]
     exact fl
   · have e : (-33 / 10 * t ^ 2 + B * t + D) * (r - l) =
       (-33 / 10 * l ^ 2 + B * l + D) * (r - t) + (-33 / 10 * r ^ 2 + B * r + D) * (t - l) +
       33 / 10 * (r - l) * ((t - l) * (r - t)) := by ring
     have V : 0 < (-33 / 10 * t ^ 2 + B * t + D) * (r - l) := by
      rw [e]; have := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
      rcases eq_or_lt_of_le hl with rfl | S
      · linarith [mul_pos fl (sub_pos.mpr h)]
      · nlinarith [mul_nonneg fl.le (sub_nonneg.mpr hr), mul_pos fr (sub_pos.mpr S)]
     exact pos_of_mul_pos_left V (sub_nonneg.mpr h.le)
 have Y : 0 < F 0 := by
  dsimp only [F, p, b]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]; nlinarith
 have fp : 0 < F (p / 2) := by
  dsimp only [F, p, b]; rw [max_eq_left (by linarith), min_eq_right (by linarith)]; nlinarith
 have fa : 0 < F a := by
  dsimp only [F]; rw [max_eq_left (by dsimp [a]; linarith)]
  rcases le_or_gt a b with h | h
  · rw [min_eq_left h]; dsimp only [p, a, b] at h ⊢; nlinarith
  · rw [min_eq_right h.le]; dsimp only [p, a, b] at h ⊢; nlinarith [sq_nonneg (s - 1 / 10)]
 have fb : 0 < F b := by
  dsimp only [F]; rw [min_eq_right le_rfl]
  rcases le_or_gt a b with h | h
  · rw [max_eq_left (by dsimp [a, b] at h ⊢; linarith)]
    dsimp only [p, a, b] at h ⊢; nlinarith [sq_nonneg s]
  · rw [max_eq_right (by dsimp [a, b] at h ⊢; linarith)]
    dsimp only [p, a, b] at h ⊢; nlinarith [sq_nonneg (s - 1 / 6)]
 have C : ∀ {l r}, l ≤ t → t ≤ r → (r ≤ a ∨ a ≤ l) → (r ≤ b ∨ b ≤ l) → 0 < F l → 0 < F r →
   0 < F t := fun {l r} hl hr N X fl fr => by
  rcases N with N | N <;> rcases X with X | X
  · have e : ∀ x, l ≤ x → x ≤ r → F x = -33 / 10 * x ^ 2 + (33 / 10 * p - 198 / 80 * p) * x +
      (177 / 80 * p * s - 2 * p * s) := fun x S W => by
     dsimp only [F]
     rw [max_eq_right (by dsimp [a] at N; linarith), min_eq_left (by linarith)]; ring
    rw [e t hl hr]; exact G hl hr (e l le_rfl (hl.trans hr) ▸ fl) (e r (hl.trans hr) le_rfl ▸ fr)
  · have e : ∀ x, l ≤ x → x ≤ r → F x = -33 / 10 * x ^ 2 + (33 / 10 * p - 118 / 80 * p) * x +
      (177 / 80 * p * s - p * (2 * s + b)) := fun x S W => by
     dsimp only [F]
     rw [max_eq_right (by dsimp [a] at N; linarith), min_eq_right (by linarith)]; ring
    rw [e t hl hr]; exact G hl hr (e l le_rfl (hl.trans hr) ▸ fl) (e r (hl.trans hr) le_rfl ▸ fr)
  · have e : ∀ x, l ≤ x → x ≤ r → F x = -33 / 10 * x ^ 2 + (33 / 10 * p - p) * x + (-2 * p * s) :=
     fun x S W => by
      dsimp only [F]
      rw [max_eq_left (by dsimp [a] at N; linarith), min_eq_left (by linarith)]; ring
    rw [e t hl hr]; exact G hl hr (e l le_rfl (hl.trans hr) ▸ fl) (e r (hl.trans hr) le_rfl ▸ fr)
  · have e : ∀ x, l ≤ x → x ≤ r → F x = -33 / 10 * x ^ 2 + 33 / 10 * p * x + (-p * (2 * s + b)) :=
     fun x S W => by
      dsimp only [F]
      rw [max_eq_left (by dsimp [a] at N; linarith), min_eq_right (by linarith)]; ring
    rw [e t hl hr]; exact G hl hr (e l le_rfl (hl.trans hr) ▸ fl) (e r (hl.trans hr) le_rfl ▸ fr)
 rcases le_total a b with P | Q
 · rcases le_total t a with h | h
   · exact C ht0 h (Or.inl le_rfl) (Or.inl P) Y fa
   · rcases le_total t b with J | J
     · exact C h J (Or.inr le_rfl) (Or.inl le_rfl) fa fb
     · exact C J ht1 (Or.inr P) (Or.inr le_rfl) fb fp
 · rcases le_total t b with h | h
   · exact C ht0 h (Or.inl Q) (Or.inl le_rfl) Y fb
   · rcases le_total t a with J | J
     · exact C h J (Or.inl le_rfl) (Or.inr le_rfl) fb fa
     · exact C J ht1 (Or.inr le_rfl) (Or.inr Q) fa fp
private lemma zc8 {K : ℕ} (h : 2 ≤ K) :
 4 * binarySlope K < (2 * (K : ℝ) + 1) * (parabCoeff K / 2 - binarySlope K) := by
 set C : ℝ := (K : ℝ); by_cases G : K = 2
 · subst G; have N := log_one_add_inv_series_bounds two_pos
   unfold binarySlope parabCoeff; norm_num at N ⊢; linarith
 · have J : (3 : ℝ) ≤ C := Nat.ofNat_le_cast.mpr (by omega); have E : 1 ≤ C := by linarith
   have P := mul_lt_mul_of_pos_left (binarySlope_bounds E).2.2 (show 0 < 2 * C + 9 by positivity)
   have D := mul_lt_mul_of_pos_left (parabCoeff_gt E) (show 0 < (2 * C + 1) / 2 by positivity)
   have F : (2 * C + 9) * (5 / (3 * (2 * C + 1) ^ 3)) ≤
     (2 * C + 1) / 2 * (31 / (18 * (2 * C + 1) ^ 2)) := by
    rw [mul_div_assoc', show (2 * C + 1) / 2 * (31 / (18 * (2 * C + 1) ^ 2)) =
     31 / (36 * (2 * C + 1)) by field_simp; ring, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0 < 2 * C + 1 by positivity,
     show (2 * C + 9) * 5 * 36 ≤ 31 * 3 * (2 * C + 1) ^ 2 by nlinarith only [J]]
   linarith [binarySlope_pos E]
private lemma zc7 {M K : ℕ} {π : Fin M → Fin 2} (hv : ValidPeriodSpread 2 K M 2 π)
 (hpg : (K : ℝ) / (2 * (K : ℝ) + 1) < matchedSource π 0) (hh : matchedSource π 0 ≤ 1 / 2)
 {y : ℕ} (hy : y ∈ Finset.Ico (K * M) (2 * (K * M))) :
 let p := matchedSource π
 Real.log 2 * (boundaryLocalKL π p y +
   ∑ t : Fin 2, p t * boundaryLocalKL π p (boundaryNext 2 K π t y)) < 2 * binaryNat (K : ℝ) := by
 intro p; have hK := hv.2.1; have hM := hv.2.2.1; have g := hv.2.2.2.2
 set F : ℝ := (K : ℝ); set S := F / (2 * F + 1); set m := binarySlope F; set c := parabCoeff F
 set D := p 0; set C := p 1; set s := D - S; set Y := 3 / 4 * c - m
 have a5 : 1 ≤ F := Nat.one_le_cast.mpr hK; have ap : 0 < F := by positivity
 have W : D + C = 1 := by simpa [Fin.sum_univ_two] using (matchedSource_valid hM g).2
 have ay : 0 < D := (matchedSource_valid hM g).1 0; have N : 1 / 2 ≤ C := by linarith
 have V : 0 < m := binarySlope_pos a5; have a6 : 0 < c := parabCoeff_pos ap
 have bg := (binarySlope_bounds a5).2.2; have b9 := parabCoeff_gt a5
 have X : 0 < s := sub_pos.mpr hpg
 have a1 : (2 * F + 1) * s ≤ 1 / 2 := by
  have : s ≤ (1 / 2) / (2 * F + 1) := by
   linarith [show 1 / 2 - S = (1 / 2) / (2 * F + 1) by simp only [S]; field_simp; ring]
  exact (le_div_iff₀' (by positivity)).mp this
 have a7 : 4 * m < (2 * F + 1) * Y := by
  by_cases h1 : K = 1
  · have k : F = 1 := by simp [F, h1]
    have : c = Real.log 2 - 1 / 2 := by simp [c, parabCoeff, k]; norm_num
    have : m = 3 / 4 - Real.log 2 := by simp [m, binarySlope, k]; norm_num
    rw [k]; dsimp [Y]; linarith [log_two_bounds.1]
  · have h2 : (2 : ℝ) ≤ F := Nat.ofNat_le_cast.mpr (by omega)
    have al := mul_lt_mul_of_pos_left bg (show 0 < 2 * F + 5 by positivity)
    have an := mul_lt_mul_of_pos_left b9 (show 0 < 3 / 4 * (2 * F + 1) by positivity)
    have bm : (2 * F + 5) * (5 / (3 * (2 * F + 1) ^ 3)) ≤
      3 / 4 * (2 * F + 1) * (31 / (18 * (2 * F + 1) ^ 2)) := by
     field_simp; nlinarith [show 0 < (2 * F + 1) ^ 2 by positivity]
    dsimp [Y]; nlinarith
 have a0 : 0 < Y := pos_of_mul_pos_right (lt_trans (by positivity) a7) (by positivity)
 set l := boundaryNext 2 K π 0 y; set G := boundaryNext 2 K π 1 y
 have be := (boundaryNext_spec hv 0 hy).1; have aw := (boundaryNext_spec hv 1 hy).1
 have o : ∀ z, K * M ≤ z → Real.log 2 * boundaryLocalKL π p z ≤ binaryNat F + m * s :=
  fun z hz => (zc5 hK hM g hpg hh hz).elim (fun h => by linarith [mul_pos V X])
   fun ⟨_, h⟩ => h.trans (sub_le_self _ (mul_nonneg a0.le (abs_nonneg _)))
 have a2 := mul_le_mul_of_nonneg_left (o l (Finset.mem_Ico.mp be).1) ay.le
 have bc := o G (Finset.mem_Ico.mp aw).1; have au := o y (Finset.mem_Ico.mp hy).1
 rw [Fin.sum_univ_two, show Real.log 2 * (boundaryLocalKL π p y + (p 0 * boundaryLocalKL π p l +
  p 1 * boundaryLocalKL π p G)) = Real.log 2 * boundaryLocalKL π p y +
  D * (Real.log 2 * boundaryLocalKL π p l) + C * (Real.log 2 * boundaryLocalKL π p G) by ring]
 rcases zc5 hK hM g hpg hh (Finset.mem_Ico.mp hy).1 with hl | ⟨aq, _⟩
 · change Real.log 2 * boundaryLocalKL π p y < binaryNat F - 3 * m * s at hl
   have e1 := add_le_add a2 (mul_le_mul_of_nonneg_left bc (by linarith only [N] : 0 ≤ C))
   rw [← add_mul, W, one_mul] at e1; linarith [mul_pos V X]
 rcases zc5 hK hM g hpg hh (Finset.mem_Ico.mp aw).1 with hl | ⟨b8, bd⟩
 · have e1 : C * (Real.log 2 * boundaryLocalKL π p G) < C * (binaryNat F - 3 * m * s) :=
    mul_lt_mul_of_pos_left hl (by linarith only [N])
   have e2 : binaryNat F + m * s + D * (binaryNat F + m * s) + C * (binaryNat F - 3 * m * s)
     = 2 * binaryNat F - 2 * (1 - 2 * D) * (m * s) := by
    rw [show C = 1 - D by linarith only [W]]; ring
   have e3 := mul_nonneg (show 0 ≤ 2 * (1 - 2 * D) by linarith only [hh]) (mul_pos V X).le
   linarith only [au, a2, e1, e2, e3]
 have am : C * (Real.log 2 * boundaryLocalKL π p G) ≤
   C * (binaryNat F + m * s) - C * Y * |min (((G % M : ℕ) : ℝ) / M)
    (1 - ((G % M : ℕ) : ℝ) / M) - D| := by
  have e := mul_le_mul_of_nonneg_left bd (by linarith only [N] : 0 ≤ C)
  rw [mul_sub, ← mul_assoc C Y] at e; exact e
 obtain ⟨b3, bl, av, bn, bo, _, bp, bb, ba, a9⟩ := zc2 hK hM g aq
 set e : ℝ := (spreadPrefixCount π 1 (y % M) : ℝ) / M; have a3 : e ≤ C := by linarith
 set t := min e (C - e); have ab : 0 ≤ t := le_min av (by linarith)
 have ac : t ≤ C / 2 := by linarith [min_le_left e (C - e), min_le_right e (C - e)]
 have bk : min (((y % M : ℕ) : ℝ) / M) (1 - ((y % M : ℕ) : ℝ) / M) ≤ D + min t (1 / 2 - D) := by
  have : min (((y % M : ℕ) : ℝ) / M) (1 - ((y % M : ℕ) : ℝ) / M) ≤ D + t := by
   rcases le_total e (C - e) with h | h
   · rw [show t = e from min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
   · rw [show t = C - e from min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
  rcases le_total t (1 / 2 - D) with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]; linarith
 have bi : t * (C - t) = e * (1 - D - e) := by
  rw [show 1 - D = C by linarith]
  rcases le_total e (C - e) with h | h
  · rw [show t = e from min_eq_left h]
  · rw [show t = C - e from min_eq_right h]; ring
 have aj : 0 ≤ c * ((spreadPrefixCount π 0 (y % M) : ℝ) / M *
   (D - (spreadPrefixCount π 0 (y % M) : ℝ) / M) / D) :=
  mul_nonneg a6.le (div_nonneg (mul_nonneg b3 (by linarith)) ay.le)
 have ah : Real.log 2 * boundaryLocalKL π p y ≤
   binaryNat F + m * s + m * min t (1 / 2 - D) - c * (t * (C - t) / C) := by
  have e1 := mul_le_mul_of_nonneg_left (show min (((y % M : ℕ) : ℝ) / M)
   (1 - ((y % M : ℕ) : ℝ) / M) - S ≤ s + min t (1 / 2 - D) by linarith only [bk]) V.le
  change _ ≤ _ - c * (_ + e * (1 - D - e) / (1 - D)) at a9
  rw [← bi, show 1 - D = C by linarith only [W], mul_add] at a9
  linarith only [a9, bb, ba, aj, e1, show m * (s + min t (1 / 2 - D)) =
   m * s + m * min t (1 / 2 - D) by ring]
 set Q := boundaryPre π 1 y; set J : ℝ := ((G % M : ℕ) : ℝ) / M; set P := min J (1 - J)
 have af : (Q : ℝ) / M = F * C + e := by
  simp only [Q, boundaryPre, aq, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]; rfl
 have v : (G : ℝ) / M = F + J := by
  have : (G : ℝ) = M * F + (G % M : ℕ) := by
   dsimp only [F]; exact_mod_cast (b8 ▸ Nat.div_add_mod G M).symm
  rw [this, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
 have b0 : binaryNat F + m * s + D * (binaryNat F + m * s) + C * (binaryNat F + m * s) =
   2 * binaryNat F + 2 * m * s := by rw [show C = 1 - D by linarith]; ring
 by_cases b1 : K * M ≤ Q
 · have a8 : G = Q := by
    simpa using zc0 hv 1 hy (j := 0) (by simpa using b1)
     (by simpa using (boundaryPre_bounds hv 1 hy).2.2.2)
   have Z : J = e - F * D := by
    rw [a8, af, show C = 1 - D by linarith only [W]] at v
    linarith only [v, show F * (1 - D) = F - F * D by ring]
   have bj : 0 ≤ J := by positivity
   have h1 : K = 1 := by
    by_contra hn; have h2 : (2 : ℝ) ≤ F := Nat.ofNat_le_cast.mpr (by omega)
    have e1 : 1 < (F + 1) * S := by
     simp only [S]; rw [mul_div_assoc', one_lt_div (by positivity)]; nlinarith only [h2]
    have e2 : (F + 1) * D ≤ 1 := by linarith only [bj, Z, a3, W]
    nlinarith only [e1, e2, hpg, h2]
   have k : F = 1 := by simp [F, h1]
   have ad : S = 1 / 3 := by simp [S, k]; norm_num
   have aa : J ≤ D - 3 * s := by
    rw [Z, k]; change e - 1 * D ≤ D - 3 * (D - S); linarith only [a3, W, ad]
   have b7 : 3 * s ≤ |P - D| := by
    rw [show P = J from min_eq_left (by linarith only [aa, X, hh]),
     abs_of_nonpos (by linarith only [aa, X])]; linarith only [aa]
   have b4 := mul_le_mul (mul_le_mul_of_nonneg_right N a0.le) b7
    (by positivity) (by positivity)
   rw [k] at a7; have b5 := mul_lt_mul_of_pos_right a7 X; linarith only [au, a2, am, b0, b4, b5]
 · have b6 : K * M ≤ 2 * Q := by
    have : F * M ≤ 2 * (Q : ℝ) := by
     have e := (le_div_iff₀ (show (0 : ℝ) < M from Nat.cast_pos.mpr hM)).mp
      (show F / 2 ≤ Q / M by rw [af]; nlinarith only [N, ap, av])
     linarith only [e]
    dsimp only [F] at this; exact_mod_cast this
   have a8 : G = 2 * Q := by
    simpa using zc0 hv 1 hy (j := 1) (by simpa using b6)
     (by simpa using Nat.mul_lt_mul_of_pos_left (not_le.mp b1) two_pos)
   have Z : J = D - (2 * F + 1) * s + 2 * e := by
    have h1 : F + J = 2 * (F * C + e) := by
     rw [← v, a8, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, af]
    have eu : (2 * F + 1) * S = F := by simp only [S]; field_simp
    have e2 : C = 1 - S - s := by change C = 1 - S - (D - S); linarith only [W]
    have e3 : 2 * F * (1 - S - s) - F = S - 2 * F * s := by linarith only [eu]
    have e4 : s = D - S := rfl; rw [e2] at h1; linarith only [h1, e3, e4]
   have ae : max 0 ((2 * F + 1) * s - 2 * t) ≤ |P - D| := max_le (abs_nonneg _) <| by
    by_cases hq : (2 * F + 1) * s - 2 * t ≤ 0
    · exact hq.trans (abs_nonneg _)
    · rcases le_total e (C - e) with h | h
      · rw [show t = e from min_eq_left h] at hq ⊢
        rw [show P = J from min_eq_left (by linarith only [Z, hq, hh]),
         abs_of_nonpos (by linarith only [Z, hq])]; linarith only [Z]
      · have bh : t = C - e := min_eq_right h
        have e2 : D - (1 - J) = 1 - (2 * F + 1) * s - 2 * t := by linarith only [Z, W, bh]
        rw [show P = 1 - J from min_eq_right (by linarith only [e2, a1, hq, hh]),
         abs_of_nonpos (by linarith only [e2, a1, hq])]; linarith only [e2, a1]
   suffices bf : 2 * m * s + m * min t (1 / 2 - D) <
     c * (t * (C - t) / C) + C * Y * |P - D| by
    linarith only [ah, a2, am, b0, bf]
   by_cases h1 : K = 1
   · have k : F = 1 := by simp [F, h1]
     have ad : S = 1 / 3 := by simp [S, k]; norm_num
     have ar : 33 / 10 * m < c := by
      have : c = Real.log 2 - 1 / 2 := by simp [c, parabCoeff, k]; norm_num
      have : m = 3 / 4 - Real.log 2 := by simp [m, binarySlope, k]; norm_num
      linarith [log_two_bounds.1]
     have a4 : C = 2 / 3 - s := by dsimp [s]; linarith
     have hq := (lt_div_iff₀' (show 0 < C by linarith only [N])).mpr <| by
      simpa only [← a4, show 1 / 6 - s = 1 / 2 - D by dsimp [s]; linarith only [ad],
       ← mul_assoc] using zc6 X (by rw [k] at a1; linarith only [a1]) ab (a4 ▸ ac)
     have ax := mul_lt_mul_of_pos_left hq V; have ak : C ≠ 0 := by linarith only [N]
     rw [add_div, mul_add, mul_add, mul_assoc C, mul_div_cancel_left₀ _ ak] at ax
     have al : m * (33 / 10 * t * (C - t) / C) ≤ c * (t * (C - t) / C) := by
      rw [show m * (33 / 10 * t * (C - t) / C) = 33 / 10 * m * (t * (C - t) / C) by ring]
      exact mul_le_mul_of_nonneg_right ar.le
       (div_nonneg (mul_nonneg ab (by linarith only [ac, N])) (by linarith only [N]))
     have an : m * (59 / 80 * max 0 (3 * s - 2 * t)) ≤ C * Y * |P - D| := by
      rw [k, show (2 * 1 + 1 : ℝ) = 3 by norm_num] at ae
      have eg : 59 / 80 * m ≤ C * Y := (show 59 / 80 * m ≤ 1 / 2 * Y by
       dsimp [Y]; linarith only [ar, V]).trans (mul_le_mul_of_nonneg_right N a0.le)
      rw [← mul_assoc, mul_comm m]; exact mul_le_mul eg ae (le_max_left _ _) (by positivity)
     have e0 : 2 * m * s = m * (2 * s) := by ring
     linarith only [ax, al, an, e0]
   · have ao : 4 * m < (2 * F + 1) * (c / 2 - m) := zc8 (Nat.lt_of_le_of_ne hK (Ne.symm h1))
     have e4 : Y = 3 / 4 * c - m := rfl; clear_value m c Y
     have ag : c * (t / 2) ≤ c * (t * (C - t) / C) := mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ two_pos (by linarith only [N])).mpr (by nlinarith only [ab, ac])) a6.le
     set q := max 0 ((2 * F + 1) * s - 2 * t); have az : 0 ≤ q := le_max_left _ _
     have ai : 1 / 2 * Y * q ≤ C * Y * |P - D| := mul_le_mul
      (mul_le_mul_of_nonneg_right N a0.le) ae az (mul_nonneg (by linarith only [N]) a0.le)
     have e0 := pos_of_mul_pos_right (lt_trans (show 0 < 4 * m by linarith only [V]) ao)
      (show 0 ≤ 2 * F + 1 by positivity)
     have e2 := mul_le_mul_of_nonneg_left (show (2 * F + 1) * s - 2 * t ≤ q from le_max_right _ _)
      (show 0 ≤ (c / 2 - m) / 2 by linarith only [e0])
     have e3 := mul_nonneg (show 0 ≤ c / 8 by linarith only [a6]) az
     have b2 : 1 / 2 * Y * q = (c / 2 - m) / 2 * q + c / 8 * q := by rw [e4]; ring
     have e5 := mul_lt_mul_of_pos_right ao X
     have e6 := mul_le_mul_of_nonneg_left (min_le_left t (1 / 2 - D)) V.le
     linarith only [ag, ai, e2, e3, b2, e5, e6]

/-- Universal all-`K`, all-`M` binary radix-`2` period-`M` spread upper bound and exact equality
characterization: for every integer `K >= 1`, period `M >= 2`, and valid binary period-`M` spread
`pi : Fin M -> Fin 2` (contiguous or non-contiguous), its matched asymptotic mean redundancy `R`
satisfies `R <= binarySupremum K = 1 - h_2(K / (2 K + 1))`, with equality if and only if
`(2 K + 1) | M` and `pi` is one of the two contiguous block spreads
`0 ^ (K M / (2 K + 1)) 1 ^ ((K + 1) M / (2 K + 1))` or
`1 ^ (K M / (2 K + 1)) 0 ^ ((K + 1) M / (2 K + 1))`. -/
theorem binary_period_spread_universal_bound {M : ℕ} (K : ℕ) (π : Fin M → Fin 2) (R : ℝ)
    (hv : ValidPeriodSpread 2 K M 2 π)
    (hR : HasSpreadRedundancy 2 K π (matchedSource π) R) :
    R ≤ binarySupremum K ∧ (R = binarySupremum K ↔ IsExtremalBinarySpread K M π) := by
 have l := hv.2.1; have hM := hv.2.2.1
 have k : ∀ (D : Fin M → Fin 2) (V : ℝ), ValidPeriodSpread 2 K M 2 D →
   HasSpreadRedundancy 2 K D (matchedSource D) V → matchedSource D 0 ≤ 1 / 2 →
   V ≤ binarySupremum K ∧ (V = binarySupremum K →
    (2 * K + 1) ∣ M ∧ ∀ r : Fin M, D r = 0 ↔ (2 * K + 1) * r.1 < K * M) :=
  fun D V G Y X => by
   set p := matchedSource D; set S := Finset.Ico (K * M) (2 * (K * M)); obtain ⟨ν, hν, hRν⟩ := zbh G
   have Z := hasSpreadRedundancy_unique G Y hRν
   have ⟨y₀, hy₀, hν₀⟩ : ∃ y ∈ S, 0 < ν y := by
    by_contra h; push Not at h
    linarith [hν.2.2.1, Finset.sum_eq_zero (s := S) fun y o => le_antisymm (h y o) (hν.1 y)]
   have ae : 2 * (Real.log 2 * V) = ∑ y ∈ S, ν y * (Real.log 2 * (boundaryLocalKL D p y +
     ∑ t, p t * boundaryLocalKL D p (boundaryNext 2 K D t y))) := by
    have ac : ∑ y ∈ S, ν y = 1 := hν.2.2.1
    simp_rw [← mul_assoc, mul_comm (ν _) (Real.log 2), mul_assoc, ← Finset.mul_sum, mul_add,
     Finset.sum_add_distrib]
    rw [boundaryStationary_expect G hν (boundaryLocalKL D p), ← Z]; ring
   by_cases Q : p 0 ≤ (K : ℝ) / (2 * K + 1)
   · have au : Real.log 2 * V ≤ binaryNat K := by
      rw [Z, Finset.mul_sum]
      refine (Finset.sum_le_sum (g := fun y => ν y * binaryNat K) fun y o => ?_).trans_eq
       (by rw [← Finset.sum_mul, hν.2.2.1, one_mul])
      rw [← mul_assoc, mul_comm (Real.log 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (zc4 G Q X o).1 (hν.1 y)
     refine ⟨by rwa [binarySupremum_eq_binaryNat K l, le_div_iff₀ log_two_pos, mul_comm],
      fun he => ?_⟩
     have ao : ∑ y ∈ S, ν y * (binaryNat K - Real.log 2 * boundaryLocalKL D p y) = 0 := by
      have ac : ∑ y ∈ S, ν y = 1 := hν.2.2.1
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ac, one_mul,
       ← mul_assoc, mul_comm (ν _) (Real.log 2), mul_assoc, ← Finset.mul_sum]
      rw [← Z, he, binarySupremum_eq_binaryNat K l, mul_div_cancel₀ _ log_two_ne_zero, sub_self]
     have ht := (Finset.sum_eq_zero_iff_of_nonneg fun y o => mul_nonneg (hν.1 y)
      (sub_nonneg.mpr (zc4 G Q X o).1)).mp ao y₀ hy₀
     obtain ⟨a7, v⟩ := (zc4 G Q X hy₀).2 (by nlinarith)
     set C := spreadFreq D 0
     have ak : C ≤ M := by have := zb0 D; rw [Fin.sum_univ_two] at this; omega
     have hd : (2 * K + 1) ∣ M := (Nat.coprime_of_dvd' fun q _ h1 h2 =>
      (Nat.dvd_add_right (dvd_mul_of_dvd_right h2 2)).mp h1).dvd_of_dvd_mul_left ⟨C, a7.symm⟩
     have af := Finset.eq_of_subset_of_card_le (s := Finset.univ.filter fun r : Fin M =>
       r.1 < C ∧ D r = 0) (t := Finset.univ.filter fun r => r.1 < C)
      (fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩)
      (by rw [zb3 ak]; exact v.symm.le)
     have ag := Finset.eq_of_subset_of_card_le (s := Finset.univ.filter fun r : Fin M =>
       r.1 < C ∧ D r = 0) (t := Finset.univ.filter fun r => D r = 0)
      (fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩)
      v.symm.le
     refine ⟨hd, fun r => ?_⟩
     have : D r = 0 ↔ r.1 < C := by simpa using Finset.ext_iff.mp (ag.symm.trans af) r
     rw [this, ← a7]; exact ⟨fun h => Nat.mul_lt_mul_of_pos_left h (by positivity),
      fun h => lt_of_mul_lt_mul_left h (Nat.zero_le _)⟩
   · have av : 2 * (Real.log 2 * V) < 2 * binaryNat K := by
      rw [ae, ← one_mul (2 * binaryNat (K : ℝ)), ← hν.2.2.1, Finset.sum_mul]
      exact Finset.sum_lt_sum (fun y o => mul_le_mul_of_nonneg_left
       (zc7 G (lt_of_not_ge Q) X o).le (hν.1 y))
       ⟨y₀, hy₀, mul_lt_mul_of_pos_left (zc7 G (lt_of_not_ge Q) X hy₀) hν₀⟩
     have a2 : V < binarySupremum K := by
      rw [binarySupremum_eq_binaryNat K l, lt_div_iff₀ log_two_pos]; linarith
     exact ⟨a2.le, fun h => absurd h a2.ne⟩
 have a4 : IsExtremalBinarySpread K M π → R = binarySupremum K := by
  rintro ⟨⟨q, hMq⟩, a, ha⟩
  have aw : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hMq; omega
  set C := K * q; set F := (K + 1) * q; let W : Fin 2 := 1 - a
  have J : C < M := by rw [hMq]; dsimp [C]; nlinarith
  have a3 : ∀ r : Fin M, π r = a ↔ r.1 < C := fun r => by
   rw [ha r, show K * M = (2 * K + 1) * C by rw [hMq]; dsimp [C]; ring]
   exact ⟨fun h => lt_of_mul_lt_mul_left h (Nat.zero_le _),
    fun h => Nat.mul_lt_mul_of_pos_left h (by positivity)⟩
  have a8 : spreadFreq π a = C := by
   rw [spreadFreq, show (Finset.univ.filter fun r : Fin M => π r = a) =
    Finset.univ.filter fun r => r.1 < C by ext r; simp [a3 r], zb3 J.le]
  have aj : spreadFreq π W = F := by
   have hs := zb0 π; rw [Fin.sum_univ_two] at hs
   have : C + F = M := by rw [hMq]; dsimp [C, F]; ring
   fin_cases a <;> dsimp [W] at * <;> omega
  have a0 : spreadPrefixCount π a C = C := by
   rw [spreadPrefixCount, show (Finset.univ.filter fun i : Fin M => i.1 < C ∧ π i = a) =
    Finset.univ.filter fun i => i.1 < C by ext i; simp [a3 i], zb3 J.le]
  have a1 : spreadPrefixCount π W C = 0 := by
   have hs := spreadPrefixCount_sum π J.le; rw [Fin.sum_univ_two] at hs
   fin_cases a <;> dsimp [W] at * <;> omega
  set ys := K * M + C; have ar : ys = 2 * (K * F) := by dsimp [ys, C, F]; rw [hMq]; ring
  have N : ys ∈ Finset.Ico (K * M) (2 * (K * M)) := Finset.mem_Ico.mpr
   ⟨Nat.le_add_right _ _, by have := J.trans_le (Nat.le_mul_of_pos_left M l); omega⟩
  have a5 : ys / M = K := by
   rw [show ys = M * K + C by dsimp [ys]; ring, Nat.mul_add_div hM,
    Nat.div_eq_zero_iff.mpr (Or.inr J), add_zero]
  have aa : ys % M = C := by dsimp [ys]; rw [mul_comm K M, Nat.mul_add_mod, Nat.mod_eq_of_lt J]
  have am : ∀ t, boundaryNext 2 K π t ys = ys := fun t => by
   have hp : boundaryPre π t ys = K * F := by
    rw [boundaryPre, a5, aa]
    rcases (by fin_cases a <;> fin_cases t <;> simp [W] : t = a ∨ t = W) with rfl | rfl
    · rw [a8, a0]; dsimp [C, F]; ring
    · rw [aj, a1, add_zero]
   have h2 : 2 ^ 1 * boundaryPre π t ys = ys := by rw [pow_one, hp, ar]
   have a9 := Finset.mem_Ico.mp N
   exact (zc0 hv t N (j := 1) (by rw [h2]; exact a9.1) (by rw [h2]; exact a9.2)).trans h2
  have ad := matchedSource_valid hM hv.2.2.2.2
  let ν : ℕ → ℝ := fun y => if y = ys then 1 else 0
  have hν : IsBoundaryStationary 2 K π (matchedSource π) ν :=
   ⟨fun _ => by dsimp [ν]; split_ifs <;> norm_num, fun _ h => if_neg (by rintro rfl; exact h N),
    by simp [ν, N], fun y' _ => by
     rw [Finset.sum_eq_single ys (fun _ _ h => by simp [ν, h]) fun h => absurd N h]
     simp only [ν, ↓reduceIte, one_mul, am]; by_cases h : ys = y'; · subst h; simp [ad.2]
     · simp [h, Ne.symm h]⟩
  have hν1 : ν ys = 1 := if_pos rfl
  rw [hasSpreadRedundancy_unique hv hR (boundary_chain_duality 2 K π _ ν hv ad hν).2.1,
   Finset.sum_eq_single ys (fun _ _ h => by simp [ν, h]) fun h => absurd N h, hν1, one_mul,
   binarySupremum_eq_binaryNat K l, eq_div_iff log_two_ne_zero, mul_comm,
   boundaryLocalKL_residual_identity π hM hv.2.2.2.2
    ((Nat.le_mul_of_pos_left M l).trans (Finset.mem_Ico.mp N).1), a5, aa,
   Finset.sum_eq_zero fun t _ => by
    rcases (by fin_cases a <;> fin_cases t <;> simp [W] : t = a ∨ t = W) with rfl | rfl
    · rw [a0, a8, div_self (Nat.cast_ne_zero.mpr (by positivity)), chordGap_one, mul_zero]
    · rw [a1, Nat.cast_zero, zero_div, chordGap_zero, mul_zero], sub_zero,
   show (C : ℝ) / M = (K : ℝ) / (2 * K + 1) by rw [hMq]; dsimp [C]; push_cast; field_simp]; rfl
 by_cases X : matchedSource π 0 ≤ 1 / 2
 · exact ⟨(k π R hv hR X).1, ⟨fun h => let ⟨d, c⟩ := (k π R hv hR X).2 h; ⟨d, 0, c⟩, a4⟩⟩
 · let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
   have P : ∀ s, spreadFreq (e ∘ π) (e s) = spreadFreq π s := fun s => by
    unfold spreadFreq; congr 1; ext r; simp [e.injective.eq_iff]
   have an : ∀ s r, spreadPrefixCount (e ∘ π) (e s) r = spreadPrefixCount π s r := fun s r => by
    unfold spreadPrefixCount; congr 1; ext i; simp [e.injective.eq_iff]
   have ab : matchedSource (e ∘ π) = matchedSource π ∘ e.symm := funext fun t => by
    unfold matchedSource; fin_cases t <;> simp [← P 1, ← P 0, e]
   have a6 : ∀ s x, spreadEmitCount 2 K (e ∘ π) (e s) x = spreadEmitCount 2 K π s x :=
    fun s x => by simp [spreadEmitCount, P]
   have ap : ∀ s x, spreadStep 2 K (e ∘ π) (e s) x = spreadStep 2 K π s x :=
    fun s x => by simp [spreadStep, spreadCoding, spreadSlot, a6, P, an]
   have aq : ∀ n x, spreadExpectedWords 2 K (e ∘ π) (matchedSource π ∘ e.symm) n x =
     spreadExpectedWords 2 K π (matchedSource π) n x := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
     intro x; simp only [spreadExpectedWords]
     exact (Equiv.sum_comp e fun s => (matchedSource π ∘ e.symm) s *
      ((spreadEmitCount 2 K (e ∘ π) s x : ℝ) + spreadExpectedWords 2 K (e ∘ π)
       (matchedSource π ∘ e.symm) n (spreadStep 2 K (e ∘ π) s x))).symm.trans
      (Finset.sum_congr rfl fun s _ => by simp [a6, ap, ih])
   have ah : sourceEntropy (matchedSource π ∘ e.symm) = sourceEntropy (matchedSource π) := by
    unfold sourceEntropy; congr 2; exact (Equiv.sum_comp e _).symm.trans (by simp)
   have G : ValidPeriodSpread 2 K M 2 (e ∘ π) := ⟨hv.1, l, hM, hv.2.2.2.1, fun t => by
    fin_cases t; · simpa [e] using (P 1).symm ▸ hv.2.2.2.2 1
    · simpa [e] using (P 0).symm ▸ hv.2.2.2.2 0⟩
   have Y : HasSpreadRedundancy 2 K (e ∘ π) (matchedSource (e ∘ π)) R := fun x hx => by
    rw [ab]; simpa only [aq, ah] using hR x hx
   have al : matchedSource (e ∘ π) 0 ≤ 1 / 2 := by
    have hs := (matchedSource_valid hM hv.2.2.2.2).2; rw [Fin.sum_univ_two] at hs
    have : matchedSource (e ∘ π) 0 = matchedSource π 1 := by rw [ab]; rfl
    linarith
   obtain ⟨hl, ai⟩ := k (e ∘ π) R G Y al
   exact ⟨hl, ⟨fun h => let ⟨d, c⟩ := ai h; ⟨d, 1, fun r =>
    (show π r = 1 ↔ (e ∘ π) r = 0 by
     change π r = 1 ↔ e (π r) = 0; generalize π r = x; fin_cases x <;> simp [e]).trans (c r)⟩,
    a4⟩⟩

/-- Universal binary radix-`2` streaming tANS theorem (`K = 1` specialization): every binary
radix-`2` streaming tANS table `pi : Fin L -> Fin 2` of arbitrary size `L >= 2` (with any symbol
spread, contiguous or not) has matched asymptotic mean redundancy at most
`5 / 3 - log_2 3`, with equality if and only if `3 | L` and `pi` is `0 ^ (L / 3) 1 ^ (2 L / 3)` or
`1 ^ (L / 3) 0 ^ (2 L / 3)`. -/
theorem binary_tans_universal_bound {L : ℕ} (π : Fin L → Fin 2) (R : ℝ)
    (hv : ValidPeriodSpread 2 1 L 2 π)
    (hR : HasSpreadRedundancy 2 1 π (matchedSource π) R) :
    R ≤ 5 / 3 - Real.log 3 / Real.log 2 ∧
      (R = 5 / 3 - Real.log 3 / Real.log 2 ↔ IsExtremalBinarySpread 1 L π) := by
 rw [← binarySupremum_one]; exact binary_period_spread_universal_bound 1 π R hv hR
private lemma two_mul_add_one_not_dvd_two_pow {K m : ℕ} (hK : 1 ≤ K) :
    ¬ (2 * K + 1) ∣ 2 ^ m := fun h => by
 obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : 2 * K + 1 ≠ 1)
 obtain rfl := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow (hd.trans h))).resolve_left
  hp.ne_one
 omega

/-- Exact all-`K` binary radix-`2` worst-case redundancy and strict unattainability on dyadic rANS
tables: for every `kappa : Nat` (`K = 2 ^ kappa`),
`worstCaseRedundancy 1 kappa 2 = cumWorstCaseRedundancy 1 kappa 2 = 1 - h_2(K / (2 K + 1)) < U(K)`,
every dyadic binary streaming rANS model satisfies `R < 1 - h_2(K / (2 K + 1))`, and at `kappa = 0`
(`K = 1`) `worstCaseRedundancy 1 0 2 = 5 / 3 - log_2 3`. -/
theorem binary_radix_two_exact_supremum (κ : ℕ) :
    worstCaseRedundancy 1 κ 2 = binarySupremum (2 ^ κ) ∧
    cumWorstCaseRedundancy 1 κ 2 = binarySupremum (2 ^ κ) ∧
    binarySupremum (2 ^ κ) < spechtRedundancy (2 ^ κ) ∧
    (∀ R ∈ ransRedundancySet 1 κ 2, R < binarySupremum (2 ^ κ)) ∧
    worstCaseRedundancy 1 0 2 = 5 / 3 - Real.log 3 / Real.log 2 := by
 have D : ∀ k, ∀ R ∈ ransRedundancySet 1 k 2, R < binarySupremum (2 ^ k) := by
  rintro k R ⟨m, f, hm, F⟩
  obtain ⟨Q, P⟩ := binary_period_spread_universal_bound (2 ^ k) _ R
   (validRans_to_validSpread k hm)
   ((contiguous_hasRansRedundancy_iff hm R).mp F)
  exact Q.lt_of_ne fun h => two_mul_add_one_not_dvd_two_pow Nat.one_le_two_pow (P.mp h).1
 have C : ∀ k, worstCaseRedundancy 1 k 2 = binarySupremum (2 ^ k) := fun k =>
  le_antisymm ((isLUB_le_iff (rans_redundancy_wellposed 1 k 2 le_rfl (by omega)).2.1).mpr
   fun R F => (D k R F).le) (by simpa [binarySupremum] using
    multiword_binary_cycle_lower_bound 1 k le_rfl)
 obtain ⟨_, _, G, _, J, _⟩ := rans_redundancy_wellposed 1 κ 2 le_rfl (by omega)
 refine ⟨C κ, le_antisymm ((isLUB_le_iff G).mpr ?_) (C κ ▸ J), ?_, D κ, by
  rw [C 0, pow_zero, binarySupremum_one]⟩
 · rintro R ⟨σ, hσ, F⟩; rw [Finset.mem_Icc] at hσ
   rcases (by omega : σ = 1 ∨ σ = 2) with rfl | rfl
   · have N := (rans_redundancy_wellposed 1 κ 1 le_rfl le_rfl).2.1.1 F
     rw [worstCaseRedundancy_one 1 κ le_rfl] at N
     refine N.trans (binarySupremum_eq_binaryNat (2 ^ κ) Nat.one_le_two_pow ▸
      div_nonneg (lt_trans (by positivity) (binaryNat_gt (Nat.one_le_cast.mpr
       Nat.one_le_two_pow))).le log_two_pos.le)
   · exact (D κ R F).le
 · rw [binarySupremum_eq_binaryNat _ Nat.one_le_two_pow, spechtRedundancy_eq]
   exact div_lt_div_of_pos_right (binaryNat_lt_spechtNat (Nat.one_le_cast.mpr Nat.one_le_two_pow))
    log_two_pos

/-! ## Section 4: Prefix-Tree Subset Sums, General-Radix Caterpillar Envelope, and Sandwich -/

private lemma q4a {b n : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n) {ℓ : Fin n → ℕ}
    (hℓ : IsCompletePrefixLengths b ℓ) : ∀ i : Fin n, ℓ i ≤ (n - 1) / (b - 1) := by
 revert ℓ; induction n using Nat.strong_induction_on with
 | h n ihn =>
  intro ℓ hℓ; have hbp : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  let i0 : Fin n := ⟨0, by omega⟩; let L : ℕ := Finset.univ.sup ℓ
  have hle : ∀ i, ℓ i ≤ L := fun i => Finset.le_sup (f := ℓ) (Finset.mem_univ i)
  have hL1 : 1 ≤ L := (hℓ.1 i0).trans (hle i0)
  obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i0, Finset.mem_univ i0⟩ ℓ
  have hkr : ∑ i, b ^ (L - ℓ i) = b ^ L := Nat.cast_injective (R := ℝ) (by
   push_cast; simp_rw [show ∀ i, (b : ℝ) ^ (L - ℓ i) = (b : ℝ) ^ L * ((b : ℝ) ^ ℓ i)⁻¹ from fun i =>
    by rw [← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hbp.ne'), ← pow_add,
     Nat.sub_add_cancel (hle i)], ← Finset.mul_sum, hℓ.2, mul_one])
  let S := Finset.univ.filter fun i : Fin n => ℓ i = L
  have hSp : 0 < S.card :=
   Finset.card_pos.mpr ⟨im, Finset.mem_filter.mpr ⟨Finset.mem_univ _, him.symm⟩⟩
  have hSd : b ∣ S.card := by
   have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => ℓ i = L)
    fun i => b ^ (L - ℓ i)).symm
   rw [hkr, Finset.sum_congr rfl fun i hi => show b ^ (L - ℓ i) = 1 by
    rw [(Finset.mem_filter.mp hi).2, Nat.sub_self, pow_zero], Finset.sum_const, smul_eq_mul,
    mul_one] at hsp
   exact (Nat.dvd_add_left (Finset.dvd_sum fun i hi => dvd_pow_self b
    (by have := (Finset.mem_filter.mp hi).2; have := hle i; omega))).mp
    (hsp ▸ dvd_pow_self b (by omega))
  have hSb : b ≤ S.card := Nat.le_of_dvd hSp hSd
  have hSn : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
  suffices hLb : L ≤ (n - 1) / (b - 1) from fun i => (hle i).trans hLb
  by_cases h1 : L = 1
  · rw [h1]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  · obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq hSb; let R := Finset.univ \ T
    have hRc : R.card = n - b := by
     rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
      hTc]
    have hsR : ∑ i ∈ R, ((b : ℝ) ^ ℓ i)⁻¹ + ((b : ℝ) ^ (L - 1))⁻¹ = 1 := by
     rw [← hℓ.2, ← Finset.sum_sdiff (Finset.subset_univ T)]; congr 1; symm
     rw [Finset.sum_congr rfl fun i hi =>
      show ((b : ℝ) ^ ℓ i)⁻¹ = ((b : ℝ) ^ L)⁻¹ by rw [(Finset.mem_filter.mp (hTS hi)).2],
      Finset.sum_const, hTc, nsmul_eq_mul, show (b : ℝ) ^ L = b * b ^ (L - 1) by
       conv_lhs => rw [show L = L - 1 + 1 by omega]
       exact pow_succ' _ _, mul_inv, ← mul_assoc, mul_inv_cancel₀ hbp.ne', one_mul]
    have hRp : 0 < R.card := by
     by_contra h0
     rw [show R = ∅ from Finset.card_eq_zero.mp (by omega), Finset.sum_empty, zero_add] at hsR
     have hL0 : L - 1 ≠ 0 := by omega
     linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast hb : (1 : ℝ) < b) hL0)]
    let e : Fin R.card ≃ {x // x ∈ R} := (Fintype.equivFinOfCardEq (by simp)).symm
    let ℓ' : Fin (R.card + 1) → ℕ := Fin.lastCases (L - 1) fun j => ℓ (e j).1
    have hc' : IsCompletePrefixLengths b ℓ' := ⟨fun j => Fin.lastCases
     (by simp only [ℓ', Fin.lastCases_last]; omega)
     (fun k => by simp only [ℓ', Fin.lastCases_castSucc]; exact hℓ.1 _) j, by
      rw [Fin.sum_univ_castSucc]; simp only [ℓ', Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [show ∑ k, ((b : ℝ) ^ ℓ (e k).1)⁻¹ = ∑ i ∈ R, ((b : ℝ) ^ ℓ i)⁻¹ by
       rw [← Finset.sum_attach R]; exact Equiv.sum_comp e fun x => ((b : ℝ) ^ ℓ x.1)⁻¹, hsR]⟩
    have hih := ihn (R.card + 1) (by omega) (by omega) hc' (Fin.last R.card)
    simp only [ℓ', Fin.lastCases_last, Nat.add_sub_cancel] at hih
    rw [show n - 1 = R.card + (b - 1) by omega, Nat.add_div_right _ (by omega)]; omega
private lemma q4b {b t j : ℕ} (hb : 2 ≤ b) (ht : 1 ≤ t) (hj1 : 1 ≤ j) (hj2 : j < b ^ t) :
    ∃ (ℓ : Fin (1 + t * (b - 1)) → ℕ) (k : ℕ) (hk : k < 1 + t * (b - 1)),
      1 ≤ k ∧ IsCompletePrefixLengths b ℓ ∧ (∀ i, ℓ i ≤ t) ∧ ℓ ⟨k, hk⟩ = t ∧
      (∑ i with i.1 < k, b ^ (t - ℓ i)) = j ∧ (∑ i, b ^ (t - ℓ i)) = b ^ t := by
 have hg : ∀ m q, q < b ^ m → ∃ (L : List ℕ) (k : ℕ) (hk : k < L.length),
   L.length = 1 + m * (b - 1) ∧ (∀ x ∈ L, (m = 0 ∨ 1 ≤ x) ∧ x ≤ m) ∧ L[k] = m ∧
   ((L.take k).map fun x => b ^ (m - x)).sum = q ∧ (L.map fun x => b ^ (m - x)).sum = b ^ m := by
  intro m; induction m with
  | zero => intro q hq; exact ⟨[0], 0, by simp, by simp, by simp, rfl,
    by simp [show q = 0 by simp at hq; omega], by simp⟩
  | succ m ih =>
   intro q hq; have hr : q % b < b := Nat.mod_lt _ (by omega)
   obtain ⟨L, k, hk, hln, hbd, hke, hpr, hto⟩ :=
    ih (q / b) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hq))
   let M := L.take k ++ List.replicate b (m + 1) ++ L.drop (k + 1)
   have htl : (L.take k).length = k := List.length_take_of_le hk.le
   have hml : M.length = 1 + (m + 1) * (b - 1) := by simp [M, add_mul]; omega
   have hsh : ∀ U : List ℕ, (∀ x ∈ U, x ≤ m) →
     (U.map fun x => b ^ (m + 1 - x)).sum = b * (U.map fun x => b ^ (m - x)).sum := by
    intro U hU; induction U with
    | nil => simp
    | cons x xs ihu =>
     have hx := hU x List.mem_cons_self
     simp [ihu fun y hy => hU y (List.mem_cons_of_mem _ hy),
      show m + 1 - x = m - x + 1 by omega, pow_succ', mul_add]
   have hsp : L.take k ++ L[k] :: L.drop (k + 1) = L := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
   have htk : M.take (k + q % b) = L.take k ++ List.replicate (q % b) (m + 1) := by
    rw [show M = L.take k ++ (List.replicate b (m + 1) ++ L.drop (k + 1)) from List.append_assoc ..,
     List.take_append, htl, List.take_of_length_le (by rw [htl]; omega), add_tsub_cancel_left,
     List.take_append_of_le_length (by simp [hr.le]), List.take_replicate, min_eq_left hr.le]
   refine ⟨M, k + q % b, by simp [M]; omega, hml, fun x hx => ?_, ?_, ?_, ?_⟩
   · simp only [M, List.mem_append, List.mem_replicate] at hx
     rcases hx with (h | ⟨_, rfl⟩) | h
     · rcases hbd x (List.mem_of_mem_take h) with ⟨rfl | h0, h2⟩
       · simp [show k = 0 by omega] at h
       · exact ⟨Or.inr h0, by omega⟩
     · exact ⟨Or.inr (by omega), le_rfl⟩
     · rcases hbd x (List.mem_of_mem_drop h) with ⟨rfl | h0, h2⟩
       · rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
       · exact ⟨Or.inr h0, by omega⟩
   · dsimp only [M]; rw [List.getElem_append_left (by simp [htl]; omega),
      List.getElem_append_right (by omega)]; simp
   · rw [htk, List.map_append, List.sum_append,
      hsh _ fun x hx => (hbd x (List.mem_of_mem_take hx)).2, hpr]; simp [Nat.div_add_mod]
   · simp only [M, List.map_append, List.sum_append, List.map_replicate, Nat.sub_self, pow_zero,
      List.sum_replicate, smul_eq_mul, mul_one,
      hsh _ fun x hx => (hbd x (List.mem_of_mem_take hx)).2,
      hsh _ fun x hx => (hbd x (List.mem_of_mem_drop hx)).2]
     rw [← hsp, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hke, Nat.sub_self,
      pow_zero] at hto
     rw [pow_succ', ← hto]; ring
 obtain ⟨L, k, hk, hln, hbd, hke, hpr, hto⟩ := hg t j hj2
 have hls : ∀ U : List ℕ, ∑ i : Fin U.length, b ^ (t - U[i.1]) = (U.map fun x => b ^ (t - x)).sum :=
  fun U => by induction U with
   | nil => simp
   | cons _ _ ih => dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]; simp [ih]
 let ℓ : Fin (1 + t * (b - 1)) → ℕ := fun i => L[i.1]'(by omega)
 have hpf : (∑ i with i.1 < k, b ^ (t - ℓ i)) = j := by
  have htl : (L.take k).length = k := List.length_take_of_le hk.le
  rw [← hpr, ← hls (L.take k)]
  exact Finset.sum_bij (fun i hi => ⟨i.1, htl.symm ▸ (Finset.mem_filter.mp hi).2⟩)
   (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
   (fun i _ => ⟨⟨i.1, by omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2.trans_eq htl⟩, rfl⟩)
   fun i _ => by dsimp [ℓ]; rw [List.getElem_take]
 have htf : ∑ i, b ^ (t - ℓ i) = b ^ t := by
  rw [← hto, ← hls L]; exact Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
   (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
   (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩) fun _ _ => rfl
 have hk1 : 1 ≤ k := by by_contra h; rw [show k = 0 by omega] at hpf; simp at hpf; omega
 have hm : ∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ t := fun i =>
  ⟨(hbd _ (List.getElem_mem _)).1.resolve_left (by omega), (hbd _ (List.getElem_mem _)).2⟩
 refine ⟨ℓ, k, hln ▸ hk, hk1, ⟨fun i => (hm i).1, ?_⟩, fun i => (hm i).2, hke, hpf, htf⟩
 have hbp : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega); have hbt := pow_ne_zero t hbp.ne'
 simp_rw [show ∀ i, ((b : ℝ) ^ ℓ i)⁻¹ = (b : ℝ) ^ (t - ℓ i) * ((b : ℝ) ^ t)⁻¹ from fun i => by
  rw [← div_eq_mul_inv, eq_div_iff hbt, inv_mul_eq_div, div_eq_iff (pow_ne_zero _ hbp.ne'),
   ← pow_add, Nat.sub_add_cancel (hm i).2], ← Finset.sum_mul,
  show ∑ i, (b : ℝ) ^ (t - ℓ i) = (b : ℝ) ^ t by exact_mod_cast htf, mul_inv_cancel₀ hbt]

/-- Exact characterization of all nonempty proper subset sums of complete radix-`b` prefix laws of
size at most `sigma`: for every `b >= 2` and `sigma >= b`, with `t = floor((sigma - 1) / (b - 1))`,
they form precisely the uniform `b`-adic grid `{j / b ^ t : 1 <= j < b ^ t}`. -/
theorem prefix_subset_sum_characterization (b σ : ℕ) (hb : 2 ≤ b) (hσ : b ≤ σ) (z : ℝ) :
    (∃ (n : ℕ) (ℓ : Fin n → ℕ) (S : Finset (Fin n)),
      n ≤ σ ∧ IsCompletePrefixLengths b ℓ ∧ S.Nonempty ∧ S ≠ Finset.univ ∧
      z = ∑ i ∈ S, ((b : ℝ) ^ ℓ i)⁻¹) ↔
    ∃ j ∈ Finset.Ico 1 (b ^ prefixTreeDepth b σ),
      z = (j : ℝ) / ((b ^ prefixTreeDepth b σ : ℕ) : ℝ) := by
 set t := prefixTreeDepth b σ; have htp : 1 ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
 have hbp : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
 have hbt : (0 : ℝ) < (b : ℝ) ^ t := pow_pos hbp t
 have htm : ∀ {n} {ℓ : Fin n → ℕ}, (∀ i, ℓ i ≤ t) → ∀ i,
   ((b : ℝ) ^ ℓ i)⁻¹ = (b : ℝ) ^ (t - ℓ i) * ((b : ℝ) ^ t)⁻¹ := fun hle i => by
  rw [← div_eq_mul_inv, eq_div_iff hbt.ne', inv_mul_eq_div, div_eq_iff (pow_ne_zero _ hbp.ne'),
   ← pow_add, Nat.sub_add_cancel (hle i)]
 constructor
 · rintro ⟨n, ℓ, S, hnσ, hℓ, ⟨i0, hi0⟩, hSne, rfl⟩
   obtain ⟨i1, hi1⟩ : ∃ i1, i1 ∉ S := by
    by_contra h; push Not at h; exact hSne (Finset.eq_univ_iff_forall.mpr h)
   have hn2 : 2 ≤ n := by have : i0 ≠ i1 := fun h => hi1 (h ▸ hi0); omega
   have hmx : ∀ i, ℓ i ≤ t := fun i => (q4a hb hn2 hℓ i).trans (Nat.div_le_div_right (by omega))
   let j : ℕ := ∑ i ∈ S, b ^ (t - ℓ i)
   have hze : ∑ i ∈ S, ((b : ℝ) ^ ℓ i)⁻¹ = (j : ℝ) / ((b ^ t : ℕ) : ℝ) := by
    simp_rw [htm hmx, ← Finset.sum_mul, div_eq_mul_inv]; dsimp [j]; push_cast; rfl
   have hj1 : 1 ≤ j := (Nat.one_le_pow _ b (by omega)).trans
    (Finset.single_le_sum (f := fun i => b ^ (t - ℓ i)) (fun _ _ => Nat.zero_le _) hi0)
   have h1 : 0 < ∑ i ∈ Finset.univ \ S, ((b : ℝ) ^ ℓ i)⁻¹ :=
    Finset.sum_pos (fun _ _ => by positivity) ⟨i1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi1⟩⟩
   have h2 := Finset.sum_sdiff (f := fun i => ((b : ℝ) ^ ℓ i)⁻¹) (Finset.subset_univ S)
   rw [hℓ.2, hze] at h2
   have hjl : (j : ℝ) < ((b ^ t : ℕ) : ℝ) := (div_lt_one (by positivity)).mp (by linarith)
   exact ⟨j, Finset.mem_Ico.mpr ⟨hj1, by exact_mod_cast hjl⟩, hze⟩
 · rintro ⟨j, hj, rfl⟩; obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
   obtain ⟨ℓ, k, hk, hk1, hc, hle, _, hpr, _⟩ := q4b hb htp hj1 hj2
   have hnl : 1 + t * (b - 1) ≤ σ := by
    have : t * (b - 1) ≤ σ - 1 := Nat.div_mul_le_self (σ - 1) (b - 1); omega
   refine ⟨1 + t * (b - 1), ℓ, Finset.univ.filter fun i => i.1 < k, hnl, hc,
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩, fun h => lt_irrefl k
     (Finset.mem_filter.mp (show (⟨k, hk⟩ : Fin _) ∈ _ by rw [h]; exact Finset.mem_univ _)).2, ?_⟩
   simp_rw [htm hle, ← Finset.sum_mul, div_eq_mul_inv, ← hpr]; push_cast; rfl

private lemma q4c {M σ b K R N : ℕ} {π : Fin M → Fin σ} {q : Fin σ → ℝ} {ν : ℕ → ℝ} (yr : ℕ → ℕ)
    {p0 δ : ℝ} (hv : ValidPeriodSpread b K M σ π) (hq : ValidSource q)
    (hν : IsBoundaryStationary b K π q ν) (hp0 : 0 < p0) (hp1 : p0 ≤ 1) (hδ : 0 ≤ δ)
    (hyi : ∀ a ≤ R, ∀ c ≤ R, yr a = yr c → a = c)
    (hdr : ∀ l < R, (∑ s with boundaryNext b K π s (yr l) ≠ yr 0 ∧
      boundaryNext b K π s (yr l) ≠ yr (l + 1), q s) ≤ δ)
    (hhit : ∀ y ∈ Finset.Ico (K * M) (b * (K * M)), ∃ st : List (Fin σ), st.length ≤ N ∧
      (∀ s ∈ st, p0 ≤ q s) ∧ st.foldl (fun z s => boundaryNext b K π s z) y = yr 0) :
    ∑ y ∈ Finset.Ico (K * M) (b * (K * M)) \ (Finset.range (R + 1)).image yr, ν y ≤
      (N : ℝ) / p0 ^ N * (1 / ((R : ℝ) + 1) + δ) := by
 set S := Finset.Ico (K * M) (b * (K * M)); set B := (Finset.range (R + 1)).image yr
 let g := boundaryNext b K π; set R1 : ℝ := (R : ℝ) + 1; set η : ℝ := 1 / R1 + δ
 let idx : ℕ → ℕ := fun y => ((Finset.range (R + 1)).filter fun l => yr l = y).sum id
 have hix : ∀ l ≤ R, idx (yr l) = l := fun l hl => by
  have hf : (Finset.range (R + 1)).filter (fun i => yr i = yr l) = {l} := by
   ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
   exact ⟨fun ⟨_, he⟩ => hyi i (by omega) l hl he, fun h => ⟨by omega, h ▸ rfl⟩⟩
  dsimp [idx]; rw [hf, Finset.sum_singleton, id]
 let φ : ℕ → ℝ := fun y => if y ∈ B then (idx y : ℝ) / R1 else 1
 have hφb : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1 := fun y => by
  dsimp [φ]; split_ifs with h
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h
    have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl); rw [hix l hle]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by dsimp [R1]; norm_cast; omega)⟩
  · exact ⟨zero_le_one, le_rfl⟩
 have hφ0 : φ (yr 0) = 0 := by
  dsimp [φ]; rw [if_pos (Finset.mem_image_of_mem yr (Finset.mem_range.mpr (Nat.zero_lt_succ R))),
   hix 0 (Nat.zero_le R), Nat.cast_zero, zero_div]
 have hη : 0 ≤ η := by positivity
 have h1s : ∀ y, ∑ s, q s * φ (g s y) ≤ 1 := fun y =>
  (Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (hq.1 s).le (hφb _).2).trans hq.2.le
 have hQ : ∀ y ∈ S, ∑ s, q s * φ (g s y) ≤ φ y + η := fun y _ => by
  by_cases hyB : y ∈ B
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hyB
    have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hφl : φ (yr l) = (l : ℝ) / R1 := by simp [φ, hyB, hix l hle]
    rcases hle.eq_or_lt with rfl | hlt
    · linarith [h1s (yr l), show φ (yr l) + 1 / R1 = 1 by rw [hφl, ← add_div,
     div_self (by positivity)]]
    · let bad := Finset.univ.filter fun s => g s (yr l) ≠ yr 0 ∧ g s (yr l) ≠ yr (l + 1)
      refine (Finset.sum_le_sum (g := fun s => q s * (φ (yr l) + 1 / R1) +
       if s ∈ bad then q s else 0) fun s _ => ?_).trans (by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hq.2, one_mul, Finset.sum_ite_mem,
         Finset.univ_inter]; linarith [hdr l hlt])
      have hqs := (hq.1 s).le
      have hnn := mul_nonneg hqs (add_nonneg (hφb (yr l)).1 (by positivity : (0 : ℝ) ≤ 1 / R1))
      have hi : 0 ≤ if s ∈ bad then q s else 0 := by split_ifs <;> linarith
      by_cases h0 : g s (yr l) = yr 0
      · rw [h0, hφ0, mul_zero]; linarith
      · by_cases h1 : g s (yr l) = yr (l + 1)
        · have hm1 : yr (l + 1) ∈ B := Finset.mem_image_of_mem yr (Finset.mem_range.mpr (by omega))
          rw [h1, show φ (yr (l + 1)) = φ (yr l) + 1 / R1 by
           rw [hφl]; simp [φ, hm1, hix (l + 1) (by omega), add_div]]; linarith
        · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1⟩)]
          linarith [mul_le_of_le_one_right hqs (hφb (g s (yr l))).2]
  · rw [show φ y = 1 from if_neg hyB]; linarith [h1s y]
 let fk : ℕ → ℕ → ℝ := Nat.rec φ fun _ p y => min (φ y) (∑ s, q s * p (g s y))
 have hfb : ∀ k y, 0 ≤ fk k y ∧ fk k y ≤ φ y := fun k => by
  induction k with
  | zero => exact fun y => ⟨(hφb y).1, le_rfl⟩
  | succ k ih => exact fun y => ⟨le_min (hφb y).1
    (Finset.sum_nonneg fun s _ => mul_nonneg (hq.1 s).le (ih _).1), min_le_left _ _⟩
 have hfe : ∀ k : ℕ, ∑ y ∈ S, ν y * φ y ≤ ∑ y ∈ S, ν y * fk k y + (k : ℝ) * η := fun k => by
  induction k with
  | zero => simp [fk]
  | succ k ih =>
   have hpt : ∀ y ∈ S, ∑ s, q s * fk k (g s y) ≤ fk (k + 1) y + η := fun y hy => by
    change _ ≤ min (φ y) _ + η; rcases le_total (φ y) (∑ s, q s * fk k (g s y)) with hc | hc
    · rw [min_eq_left hc]; exact (Finset.sum_le_sum fun s _ =>
       mul_le_mul_of_nonneg_left (hfb k _).2 (hq.1 s).le).trans (hQ y hy)
    · rw [min_eq_right hc]; linarith
   have hst : ∑ y ∈ S, ν y * fk k y ≤ ∑ y ∈ S, ν y * fk (k + 1) y + η := by
    rw [← boundaryStationary_expect hv hν (fk k)]
    refine (Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hpt y hy) (hν.1 y)).trans_eq ?_
    simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hν.2.2.1, one_mul]
   push_cast; linarith
 have hfp : ∀ (st : List (Fin σ)) k y, st.length ≤ k → (∀ s ∈ st, p0 ≤ q s) →
   st.foldl (fun z s => g s z) y = yr 0 → fk k y ≤ 1 - p0 ^ k := by
  intro st; induction st with
  | nil =>
   intro k y _ _ h; subst h; linarith [(hfb k _).2.trans_eq hφ0, pow_le_one₀ (n := k) hp0.le hp1]
  | cons s0 rs ih =>
   intro k y hl ha hf; rcases k with _ | k; · simp at hl
   have hih := ih k (g s0 y) (by simp at hl; omega)
    (fun s hs => ha s (List.mem_cons_of_mem s0 hs)) hf
   have hsp := (Finset.add_sum_erase Finset.univ (fun s => q s *
    fk k (g s y)) (Finset.mem_univ s0)).symm
   have hrl : ∑ s ∈ Finset.univ.erase s0, q s * fk k (g s y) ≤ 1 - q s0 :=
    (Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (hq.1 s).le
     ((hfb k _).2.trans (hφb _).2)).trans_eq
     (by linarith [Finset.add_sum_erase Finset.univ q (Finset.mem_univ s0), hq.2])
   have hpr : p0 ^ (k + 1) ≤ q s0 * p0 ^ k := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_right (ha s0 List.mem_cons_self) (pow_nonneg hp0.le
     k)
   linarith [show fk (k + 1) y ≤ ∑ s, q s * fk k (g s y) from min_le_right _ _,
    mul_le_mul_of_nonneg_left hih (hq.1 s0).le]
 have hdf : (∑ y ∈ S \ B, ν y) * p0 ^ N ≤ ∑ y ∈ S, ν y * φ y - ∑ y ∈ S, ν y * fk N y := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
  refine (Finset.sum_le_sum fun y hy => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
   Finset.sdiff_subset fun y _ _ => mul_nonneg (hν.1 y) (sub_nonneg.mpr (hfb N y).2))
  obtain ⟨hyS, hyB⟩ := Finset.mem_sdiff.mp hy; obtain ⟨st, hl, ha, hf⟩ := hhit y hyS
  exact mul_le_mul_of_nonneg_left
   (by linarith [hfp st N y hl ha hf, show φ y = 1 from if_neg hyB]) (hν.1 y)
 rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hp0 N)]; linarith [hfe N]
private lemma q4e {σ : ℕ} (f : Fin σ → ℕ) {s t : Fin σ} (h : s < t) :
    cumFreq f s + f s ≤ cumFreq f t := by
 rw [cumFreq_add_freq_le_sum]; exact Finset.sum_le_sum_of_subset fun r hr =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.trans_lt h⟩
private lemma q4f (σ n₀ : ℕ) : (Finset.univ.filter fun s : Fin σ => ¬s.1 < n₀).card = σ - n₀ := by
 rw [Finset.card_bij (fun s _ => s.1)
  (fun s hs => Finset.mem_Ico.mpr ⟨not_lt.mp (Finset.mem_filter.mp hs).2, s.2⟩)
  (fun _ _ _ _ h => Fin.ext h) (fun i hi => ⟨⟨i, (Finset.mem_Ico.mp hi).2⟩,
   Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr (Finset.mem_Ico.mp hi).1⟩, rfl⟩),
  Nat.card_Ico]
private lemma q4g {M σ b K : ℕ} {π : Fin M → Fin σ} (hv : ValidPeriodSpread b K M σ π)
    (s : Fin σ) (e : ℕ) {y y' : ℕ} (hy : y ∈ Finset.Ico (K * M) (b * (K * M)))
    (hy' : y' ∈ Finset.Ico (K * M) (b * (K * M))) (hp : b ^ e * boundaryPre π s y = y') :
    boundaryNext b K π s y = y' := by
 obtain ⟨hm, hmn⟩ := boundaryNext_spec hv s hy; set js := boundaryShift b K π s y; have hb := hv.1
 suffices js = e by change b ^ js * boundaryPre π s y = y'; rw [this, hp]
 by_contra hne; rcases lt_or_gt_of_ne hne with hl | hg
 · have h1 : b * boundaryNext b K π s y ≤ y' := hp ▸ by
    change b * (b ^ js * _) ≤ _; rw [← mul_assoc, ← pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hl)
   have := Nat.mul_le_mul_left b (Finset.mem_Ico.mp hm).1; have := (Finset.mem_Ico.mp hy').2; omega
 · have := hmn e hg; have := (Finset.mem_Ico.mp hy').1; omega
private lemma q4d0 {M σ b K t j D A α αm rem : ℕ} {f : Fin σ → ℕ} {π : Fin M → Fin σ} {sk : Fin σ}
    (hb : 2 ≤ b) (hK : 1 ≤ K) (hj1 : 1 ≤ j) (hj2 : j < b ^ t) (hv : ValidPeriodSpread b K M σ π)
    (hc : IsContiguousRansSpread f π) (hD : D = b ^ t * (K + 1) - j) (hrm : rem < M)
    (hrα : rem ≤ α) (hDA : M - rem + α = D * A) (hαh : α ≤ αm)
    (hAl : 16 * b * K * b ^ t * (αm + rem + 4) ≤ A) (hfk : f sk = (K + 1) * A - α)
    (hck : cumFreq f sk = K * j * A) (hy0l : b ^ t * K * (K + 1) * A < (K + 1) * M) :
    ∀ y ∈ Finset.Ico (K * M) (b * (K * M)), K + 1 ≤ y / M →
      let y1 := boundaryNext b K π sk y
      y1 ∈ Finset.Ico (K * M) (b * (K * M)) ∧ (y1 < (K + 1) * M ∨ y / M < y1 / M ∨
        y1 / M = y / M ∧ y % M - K * j * A < (K + 1) * A ∧
          y % M - K * j * A + A / 2 ≤ y1 % M - K * j * A) := by
 have ht : 1 ≤ t := by by_contra h; simp [show t = 0 by omega] at hj2; omega
 have hbt : 1 ≤ b ^ t := Nat.one_le_pow t b (by omega)
 have hM : 0 < M := hv.2.2.1
 have hbKt : 1 ≤ b * K * b ^ t := Nat.mul_pos (Nat.mul_pos (by omega) hK) hbt
 have hAl' : 16 * (b * K * b ^ t * (αm + rem + 4)) ≤ A := by
  rwa [show 16 * (b * K * b ^ t * (αm + rem + 4)) = 16 * b * K * b ^ t * (αm + rem + 4) by ring]
 have hαl : α ≤ (K + 1) * A := by
  have h1 := Nat.mul_le_mul_right (αm + rem + 4) hbKt; rw [one_mul] at h1
  have := Nat.le_mul_of_pos_left A (show 0 < K + 1 by omega); omega
 have hDj : b ^ t * (K + 1) = D + j := by
  rw [hD, Nat.sub_add_cancel (hj2.le.trans (Nat.le_mul_of_pos_right _ (by omega)))]
 have hMd : M ≤ D * A := by omega
 have hK1b : (K + 1) * M ≤ b * (K * M) := by
  rw [← mul_assoc]; exact Nat.mul_le_mul_right M ((by omega : K + 1 ≤ 2 *
   K).trans (Nat.mul_le_mul_right K hb))
 intro y hy ha; set ay := y / M
 have hay : ay < b * K := (Nat.div_lt_iff_lt_mul hM).mpr (by linarith [(Finset.mem_Ico.mp hy).2])
 set ex := min (y % M - K * j * A) ((K + 1) * A - α); set z := boundaryPre π sk y
 have hze : z = ay * ((K + 1) * A - α) + ex := by
  dsimp only [z, ex, ay]; rw [boundaryPre, contiguous_freq hc sk, contiguous_prefixCount hc sk, hfk,
   hck]
 have hza : z ≤ (ay + 1) * ((K + 1) * A) := by
  have h1 : ex ≤ (K + 1) * A := (min_le_right _ _).trans (Nat.sub_le _ _)
  have h2 := Nat.mul_le_mul_left ay (Nat.sub_le ((K + 1) * A) α); rw [hze]; linarith
 have hzh : z ≤ b * K * (K + 1) * A := (hza.trans (Nat.mul_le_mul_right _ hay)).trans_eq (by ring)
 have herr : b ^ t * ay * α < A / 2 := by
  have := Nat.mul_le_mul (Nat.mul_le_mul_left (b ^ t) hay.le) hαh
  have := Nat.mul_le_mul_left (b * K * b ^ t) (show αm ≤ αm + rem + 4 by omega)
  have : b ^ t * (b * K) * αm = b * K * b ^ t * αm := by ring
  have := Nat.mul_pos hbKt (show 0 < αm + rem + 4 by omega); omega
 by_cases hw : b * (K * M) ≤ b ^ t * z
 · have hsp : b * b ^ (t - 1) = b ^ t := by rw [← pow_succ', show t - 1 + 1 = t by omega]
   set y1 := b ^ (t - 1) * z
   have hlo : K * M ≤ y1 := le_of_mul_le_mul_left
    (by rw [show b * y1 = b ^ t * z by rw [← mul_assoc, hsp]]; exact hw) (by omega)
   have hhi : y1 < (K + 1) * M := ((Nat.mul_le_mul_left _ hzh).trans_eq
    (by rw [show b ^ (t - 1) * (b * K * (K + 1) * A) = b * b ^ (t - 1) * K * (K + 1) * A by ring,
     hsp])).trans_lt hy0l
   have hm1 := Finset.mem_Ico.mpr ⟨hlo, hhi.trans_le hK1b⟩
   have he := q4g hv sk (t - 1) hy hm1 rfl; exact ⟨he ▸ hm1, Or.inl (he ▸ hhi)⟩
 · push Not at hw; set y1 := b ^ t * z
   have h1 : b ^ t * (ay * ((K + 1) * A - α)) + b ^ t * ay * α = ay * (D * A) + ay * j * A := by
    rw [show b ^ t * (ay * ((K + 1) * A - α)) + b ^ t * ay * α =
     b ^ t * (ay * ((K + 1) * A - α + α)) by ring, Nat.sub_add_cancel hαl,
     show b ^ t * (ay * ((K + 1) * A)) = ay * (b ^ t * (K + 1) * A) by ring, hDj]; ring
   have := Nat.mul_le_mul_left ay hMd
   have hgt : ay * M + ay * j * A + b ^ t * ex < y1 + A / 2 := by
    have : y1 = b ^ t * (ay * ((K + 1) * A - α)) + b ^ t * ex := by dsimp [y1]; rw [hze, mul_add]
    omega
   have haj : K * j * A + A ≤ ay * j * A := by
    have := Nat.le_mul_of_pos_left A hj1; have := Nat.mul_le_mul_right (j * A) ha
    linarith [show (K + 1) * (j * A) = K * j * A + j * A by ring,
     show ay * (j * A) = ay * j * A by ring]
   have hay1 : ay * M ≤ y1 := by omega
   have hm1 := Finset.mem_Ico.mpr ⟨(Nat.mul_le_mul_right M (by omega : K ≤ ay)).trans hay1, hw⟩
   have he := q4g hv sk t hy hm1 rfl; refine ⟨he ▸ hm1, Or.inr ?_⟩; rw [he]
   rcases ((Nat.le_div_iff_mul_le hM).mpr hay1).lt_or_eq with hl | hq
   · exact Or.inl hl
   · refine Or.inr ⟨hq.symm, ?_⟩
     have : y1 = ay * M + y1 % M := by
      have := Nat.div_add_mod y1 M; rw [← hq, mul_comm M ay] at this; omega
     have hxl : y % M - K * j * A < (K + 1) * A - α := by
      by_contra hge; have hxe : ex = (K + 1) * A - α := min_eq_right (by omega)
      have : b ^ t * ex + b ^ t * α = D * A + j * A := by
       rw [hxe, ← mul_add, Nat.sub_add_cancel hαl, ← mul_assoc, hDj, add_mul]
      have := Nat.le_mul_of_pos_left A hj1
      have : b ^ t * α ≤ b ^ t * ay * α := by
       rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left α (by omega))
      have := Nat.mod_lt y1 hM; omega
     have hxe := Nat.le_mul_of_pos_left ex hbt
     rw [show ex = y % M - K * j * A from min_eq_left hxl.le] at hgt hxe; exact ⟨by omega, by omega⟩
private lemma q4d {M σ b K j A : ℕ} {π : Fin M → Fin σ} {sk : Fin σ} (hb : 2 ≤ b) (hK : 1 ≤ K)
    (hM : 0 < M) (hA4 : 2 * K + 4 ≤ A)
    (hst : ∀ y ∈ Finset.Ico (K * M) (b * (K * M)), K + 1 ≤ y / M →
      let y1 := boundaryNext b K π sk y
      y1 ∈ Finset.Ico (K * M) (b * (K * M)) ∧ (y1 < (K + 1) * M ∨ y / M < y1 / M ∨
        y1 / M = y / M ∧ y % M - K * j * A < (K + 1) * A ∧
          y % M - K * j * A + A / 2 ≤ y1 % M - K * j * A)) :
    ∀ y ∈ Finset.Ico (K * M) (b * (K * M)), ∃ n ≤ b * K * (2 * K + 4),
      let y' := (List.replicate n sk).foldl (fun z s => boundaryNext b K π s z) y
      K * M ≤ y' ∧ y' < (K + 1) * M := by
 set d := A / 2; let g := boundaryNext b K π sk; have hd0 : 0 < d := by omega
 let ψ : ℕ → ℕ := fun y => ((K + 1) * A - (y % M - K * j * A) + d - 1) / d
 have hψb : ∀ y, ψ y < 2 * K + 4 := fun y => (Nat.div_lt_iff_lt_mul hd0).mpr (by
  have := Nat.sub_le ((K + 1) * A) (y % M - K * j * A)
  have : (K + 1) * A ≤ (2 * K + 3) * d := by nlinarith only [show A ≤ 2 * d + 1 by omega, hA4]
  have : (2 * K + 4) * d = (2 * K + 3) * d + d := by ring
  omega)
 let Φ : ℕ → ℕ := fun y => (b * K - 1 - y / M) * (2 * K + 4) + ψ y
 have hgo : ∀ p y, y ∈ Finset.Ico (K * M) (b * (K * M)) → Φ y ≤ p → ∃ n ≤ p + 1,
   K * M ≤ (List.replicate n sk).foldl (fun z s => boundaryNext b K π s z) y ∧
   (List.replicate n sk).foldl (fun z s => boundaryNext b K π s z) y < (K + 1) * M := by
  intro p; induction p with
  | zero =>
   intro y hy hp; by_cases hb0 : y / M ≤ K
   · exact ⟨0, by omega, (Finset.mem_Ico.mp hy).1,
    (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_of_le hb0)⟩
   · obtain ⟨hm1, h1 | h2 | ⟨_, hrl, _⟩⟩ := hst y hy (by omega)
     · exact ⟨1, by omega, (Finset.mem_Ico.mp hm1).1, h1⟩
     · have : g y / M < b * K :=
      (Nat.div_lt_iff_lt_mul hM).mpr (by linarith [(Finset.mem_Ico.mp hm1).2])
       have : 1 ≤ b * K - 1 - y / M := by change y / M < g y / M at h2; omega
       dsimp [Φ] at hp; nlinarith
     · have : 1 ≤ ψ y := (Nat.le_div_iff_mul_le hd0).mpr (by omega); dsimp [Φ] at hp; omega
  | succ p ih =>
   intro y hy hp; by_cases hb0 : y / M ≤ K
   · exact ⟨0, by omega, (Finset.mem_Ico.mp hy).1,
    (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_of_le hb0)⟩
   · obtain ⟨hm1, h1 | h2 | ⟨hq, hrl, hri⟩⟩ := hst y hy (by omega)
     · exact ⟨1, by omega, (Finset.mem_Ico.mp hm1).1, h1⟩
     · have : g y / M < b * K :=
      (Nat.div_lt_iff_lt_mul hM).mpr (by linarith [(Finset.mem_Ico.mp hm1).2])
       have : b * K - 1 - g y / M + 1 ≤ b * K - 1 - y / M := by change y / M < g y / M at h2; omega
       obtain ⟨n, hn, a1, a2⟩ := ih _ hm1 (by dsimp [Φ] at hp ⊢; nlinarith [hψb (g y)])
       exact ⟨n + 1, by omega, by simpa [List.replicate_succ] using a1,
        by simpa [List.replicate_succ] using a2⟩
     · have hψl : ψ (g y) < ψ y := by
        dsimp only [ψ]; set u := (K + 1) * A - (y % M - K * j * A)
        set u1 := (K + 1) * A - (g y % M - K * j * A); change _ ≤ g y % M - _ at hri
        by_cases hud : u < d
        · rw [show u1 = 0 by omega, zero_add, Nat.div_eq_of_lt (by omega : d - 1 < d)]
          exact (Nat.le_div_iff_mul_le hd0).mpr (by omega)
        · rw [show u + d - 1 = u - d + d - 1 + d by omega, Nat.add_div_right _ hd0]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
       obtain ⟨n, hn, a1, a2⟩ := ih (g y) hm1 (by
        dsimp only [Φ] at hp ⊢; change g y / M = _ at hq; rw [hq]; omega)
       exact ⟨n + 1, by omega, by simpa [List.replicate_succ] using a1,
        by simpa [List.replicate_succ] using a2⟩
 intro y hy; have hΦ : Φ y < b * K * (2 * K + 4) := by
  have := Nat.sub_le (b * K - 1) (y / M); have : 1 ≤ b * K := Nat.mul_pos (by omega) hK
  have : b * K - 1 - y / M + 1 ≤ b * K := by omega
  dsimp [Φ]; nlinarith [hψb y]
 obtain ⟨n, hn, h1, h2⟩ := hgo (b * K * (2 * K + 4) - 1) y hy (by omega)
 exact ⟨n, by omega, h1, h2⟩
private lemma q4h {w σ K D j Mt rem αm : ℕ} (hσ : 1 ≤ σ) (hK : 1 ≤ K) (hDp : 0 < D)
    (h16 : 16 * D * (αm + rem + 4) ≤ Mt) {Am αf em ym : ℕ → ℕ} {fm : ℕ → Fin σ → ℕ} (sk : Fin σ)
    (hαh : ∀ m, Mt ≤ 2 ^ m → rem ≤ αf m ∧ αf m ≤ αm ∧ 2 ^ m - rem + αf m = D * Am m)
    (hem : ∀ m, Mt ≤ 2 ^ m → em m ≤ K * αm)
    (hmd : ∀ m, Mt ≤ 2 ^ m → ValidRansModel w m σ (fm m) ∧
      fm m sk = (K + 1) * Am m - αf m ∧ cumFreq (fm m) sk = K * j * Am m)
    (hym : ∀ m, Mt ≤ 2 ^ m → ym m = K * 2 ^ m + (K * j * Am m + em m) ∧
      em m < fm m sk ∧ K * j * Am m + em m < 2 ^ m) :
    let tg := chordGap (K : ℝ) ((K : ℝ) * (j : ℝ) / (D : ℝ)) / Real.log 2
    Filter.Tendsto (fun m => if Mt ≤ 2 ^ m then
      boundaryLocalKL (ransSpread (2 ^ m) hσ (fm m))
        (matchedSource (ransSpread (2 ^ m) hσ (fm m))) (ym m) else tg)
      Filter.atTop (nhds tg) := by
 intro tg; set us : ℝ := (K : ℝ) * (j : ℝ) / (D : ℝ)
 have hrm : ∀ {m}, Mt ≤ 2 ^ m → rem < 2 ^ m := fun h => by
  have := le_mul_of_one_le_left (Nat.zero_le (αm + rem + 4)) (show 1 ≤ 16 * D by omega); omega
 have h2m : ∀ {m}, Mt ≤ m → Mt ≤ 2 ^ m := fun h => h.trans Nat.lt_two_pow_self.le
 have hz : ∀ {u : ℕ → ℝ} (c : ℝ), (∀ m, Mt ≤ 2 ^ m → 0 ≤ u m ∧ u m ≤ c / (2 ^ m : ℝ)) →
   Filter.Tendsto u Filter.atTop (nhds 0) := fun c hc => by
  have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
   (by norm_num) (by norm_num)).const_mul c
  rw [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
   (by simpa only [inv_pow, div_eq_mul_inv] using h0)
   (Filter.eventually_atTop.mpr ⟨Mt, fun m hm => (hc m (h2m hm)).1⟩)
   (Filter.eventually_atTop.mpr ⟨Mt, fun m hm => (hc m (h2m hm)).2⟩)
 have htA : Filter.Tendsto (fun m => (Am m : ℝ) / (2 ^ m : ℝ) - 1 / (D : ℝ))
   Filter.atTop (nhds 0) := hz αm fun m hm => by
  have hr := hrm hm; obtain ⟨h0, h1, h2⟩ := hαh m hm
  have hlo : (2 ^ m : ℝ) ≤ (D : ℝ) * (Am m : ℝ) := by exact_mod_cast (by omega : 2 ^ m ≤ D * Am m)
  have : αf m ≤ D * αm := h1.trans (Nat.le_mul_of_pos_left _ hDp)
  have hhi : (D : ℝ) * (Am m : ℝ) ≤ (2 ^ m : ℝ) + (D : ℝ) * (αm : ℝ) := by
   exact_mod_cast (by omega : D * Am m ≤ 2 ^ m + D * αm)
  have hDr : (0 : ℝ) < D := by positivity
  have hMr : (0 : ℝ) < 2 ^ m := by positivity
  refine ⟨sub_nonneg.mpr ((div_le_div_iff₀ hDr hMr).mpr (by linarith)), ?_⟩
  rw [sub_le_iff_le_add', div_add_div _ _ hDr.ne' hMr.ne', div_le_div_iff₀ hMr (mul_pos hDr hMr)]
  nlinarith
 let um : ℕ → ℝ := fun m => (K : ℝ) * (j : ℝ) * ((Am m : ℝ) / (2 ^ m : ℝ)) + (em m : ℝ) /
  (2 ^ m : ℝ)
 have htu : Filter.Tendsto um Filter.atTop (nhds us) := by
  have h1 : Filter.Tendsto (fun m => (Am m : ℝ) / (2 ^ m : ℝ)) Filter.atTop (nhds (1 / (D : ℝ))) :=
   by simpa using htA.add (tendsto_const_nhds (x := 1 / (D : ℝ)))
  have h2 := hz ((K * αm : ℕ) : ℝ) fun m hm =>
   ⟨by positivity, div_le_div_of_nonneg_right (Nat.cast_le.mpr (hem m hm)) (by positivity)⟩
  rw [show us = (K : ℝ) * (j : ℝ) * (1 / (D : ℝ)) + 0 by simp [us, div_eq_mul_inv]]
  exact (h1.const_mul _).add h2
 have hca : ∀ x : ℝ, 0 ≤ x → ContinuousAt (chordGap (K : ℝ)) x := fun x hx =>
  (((continuousAt_const.add continuousAt_id).log
   (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hK) hx).ne').sub
   ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)).sub
   (continuousAt_id.mul continuousAt_const)
 let xm : ℕ → ℝ := fun m => (em m : ℝ) / (fm m sk : ℝ)
 have htx : Filter.Tendsto xm Filter.atTop (nhds 0) :=
  hz ((2 * D * (K * αm) : ℕ) : ℝ) fun m hm => by
   have hr := hrm hm; obtain ⟨_, _, h2⟩ := hαh m hm; obtain ⟨hv, hfk, _⟩ := hmd m hm
   have hA1 : 2 * αm ≤ Am m := Nat.le_of_mul_le_mul_left (by
    have := Nat.mul_le_mul_left D (show 2 * αm ≤ 16 * (αm + rem + 4) by omega)
    rw [show D * (16 * (αm + rem + 4)) = 16 * D * (αm + rem + 4) by ring] at this; omega) hDp
   have hfg : Am m ≤ fm m sk := by
    rw [hfk]; have := Nat.mul_le_mul_right (Am m) (show 2 ≤ K + 1 by omega); omega
   have h2f : 2 ^ m ≤ 2 * D * fm m sk := by have := Nat.mul_le_mul_left D hfg; rw [mul_assoc]; omega
   have := hv.2.2.1 sk; refine ⟨by positivity,
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_⟩
   have := mul_le_mul (Nat.cast_le (α := ℝ).mpr (hem m hm))
    (by exact_mod_cast h2f : (2 ^ m : ℝ) ≤ ((2 * D *
     fm m sk : ℕ) : ℝ)) (by positivity) (by positivity)
   push_cast at this ⊢; linarith
 have hcx : Filter.Tendsto (fun m => chordGap (K : ℝ) (xm m)) Filter.atTop (nhds 0) := by
  rw [← chordGap_zero (K : ℝ)]; exact (hca 0 le_rfl).tendsto.comp htx
 have htp : Filter.Tendsto (fun m => matchedSource (ransSpread (2 ^ m) hσ (fm m)) sk *
   chordGap (K : ℝ) (xm m)) Filter.atTop (nhds 0) :=
  squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨Mt, fun m hm => by
   have hm2 := h2m hm; have hv := (hmd m hm2).1
   have hc := ransSpread_isContiguous hσ hv.2.2.1 hv.2.2.2
   have hp1 : matchedSource (ransSpread (2 ^ m) hσ (fm m)) sk ≤ 1 := by
    rw [matchedSource, contiguous_freq hc sk, div_le_one (by positivity)]
    exact_mod_cast (Finset.single_le_sum (f := fm m) (fun _ _ => Nat.zero_le _)
     (Finset.mem_univ sk)).trans hv.2.2.2.le
   have hc0 := chordGap_nonneg (Nat.cast_pos.mpr hK) ⟨by positivity,
    (div_le_one (Nat.cast_pos.mpr (hv.2.2.1 sk))).mpr (Nat.cast_le.mpr (hym m hm2).2.1.le)⟩
   have hp0 : 0 ≤ matchedSource (ransSpread (2 ^ m) hσ (fm m)) sk :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
   rw [Real.norm_of_nonneg (mul_nonneg hp0 hc0)]
   exact mul_le_of_le_one_left hc0 hp1⟩) hcx
 refine ((show Filter.Tendsto (fun m => (chordGap (K : ℝ) (um m) -
   matchedSource (ransSpread (2 ^ m) hσ (fm m)) sk * chordGap (K : ℝ) (xm m)) / Real.log 2)
   Filter.atTop (nhds tg) by
  simpa [tg] using (((hca us (by positivity)).tendsto.comp htu).sub htp).div_const _)).congr'
  (Filter.eventually_atTop.mpr ⟨Mt, fun m hm => ?_⟩)
 have hm2 := h2m hm; obtain ⟨hv, _, hck⟩ := hmd m hm2; obtain ⟨hye, hlf, hlM⟩ := hym m hm2
 set π := ransSpread (2 ^ m) hσ (fm m); have hc := ransSpread_isContiguous hσ hv.2.2.1 hv.2.2.2
 have hdv : ym m / 2 ^ m = K := by
  rw [hye, mul_comm K, Nat.mul_add_div (Nat.two_pow_pos m),
   Nat.div_eq_zero_iff.mpr (Or.inr hlM), add_zero]
 have hmo : ym m % 2 ^ m = K * j * Am m + em m := by
  rw [hye, mul_comm K, Nat.mul_add_mod, Nat.mod_eq_of_lt hlM]
 have hrs := boundaryLocalKL_residual_identity π (Nat.two_pow_pos m)
  (fun s => (contiguous_freq hc s).symm ▸ hv.2.2.1 s)
  (hye ▸ (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_add_right _ _))
 have hse : ∑ s, matchedSource π s * chordGap (K : ℝ)
   ((spreadPrefixCount π s (ym m % 2 ^ m) : ℝ) / (spreadFreq π s : ℝ)) =
   matchedSource π sk * chordGap (K : ℝ) (xm m) := by
  rw [Finset.sum_eq_single sk]
  · rw [contiguous_prefixCount hc sk, hmo, hck, Nat.add_sub_cancel_left, min_eq_left hlf.le,
     contiguous_freq hc sk]
  · intro s _ hne; rw [contiguous_prefixCount hc s, hmo, contiguous_freq hc s]
    rcases lt_or_gt_of_ne hne with hl | hg
    · have := q4e (fm m) hl; rw [min_eq_right (by omega),
       div_self (Nat.cast_ne_zero.mpr (hv.2.2.1 s).ne'), chordGap_one, mul_zero]
    · have := q4e (fm m) hg; rw [show K * j * Am m + em m - cumFreq (fm m) s = 0 by omega,
       min_eq_left (Nat.zero_le _), Nat.cast_zero, zero_div, chordGap_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ sk) h
 rw [hdv, Nat.cast_pow, Nat.cast_ofNat, show ((ym m % 2 ^ m : ℕ) : ℝ) / (2 ^ m : ℝ) = um m by
  rw [hmo]; dsimp [um]; push_cast; ring, hse] at hrs
 dsimp only; rw [if_pos hm2]; symm; rw [eq_div_iff log_two_ne_zero]; linarith
private lemma q4m {w m σ n₀ k K D A α : ℕ} (hw : 1 ≤ w) (hσ : 1 ≤ σ) (hn₀ : n₀ ≤ σ) (hk : k < n₀)
    (cm : Fin n₀ → ℕ) (hck : cm ⟨k, hk⟩ = K + 1) (hcp : ∀ i, 0 < cm i) (hcs : ∑ i, cm i = D)
    (hA : 0 < A) (hα : α < (K + 1) * A) (hDA : 2 ^ m - (σ - n₀) + α = D * A) (f : Fin σ → ℕ)
    (hf : ∀ s : Fin σ, f s = if hs : s.1 < n₀ then
      if s.1 = k then (K + 1) * A - α else cm ⟨s.1, hs⟩ * A else 1) :
    ValidRansModel w m σ f ∧ f ⟨k, hk.trans_le hn₀⟩ = (K + 1) * A - α ∧
      cumFreq f ⟨k, hk.trans_le hn₀⟩ = (∑ i with i.1 < k, cm i) * A := by
 refine ⟨⟨hw, hσ, fun s => by
  rw [hf s]; split_ifs with hs; · omega
  · exact Nat.mul_pos (hcp ⟨s.1, hs⟩) hA
  · exact Nat.one_pos, ?_⟩, by rw [hf, dif_pos hk, if_pos rfl], ?_⟩
 · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun s : Fin σ => s.1 < n₀]
   have htl : ∑ s with ¬s.1 < n₀, f s = σ - n₀ := by
    rw [Finset.sum_congr rfl fun s hs => by rw [hf s, dif_neg (Finset.mem_filter.mp hs).2],
     Finset.sum_const, smul_eq_mul, mul_one, q4f]
   have hmb : ∑ s with s.1 < n₀, f s = ∑ i : Fin n₀, if i.1 = k then (K + 1) * A - α else cm i *
    A :=
    Finset.sum_bij (fun s hs => ⟨s.1, (Finset.mem_filter.mp hs).2⟩) (fun _ _ => Finset.mem_univ _)
     (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
     (fun i _ => ⟨⟨i.1, i.2.trans_le hn₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
     fun s hs => by rw [hf s, dif_pos (Finset.mem_filter.mp hs).2]
   set ik : Fin n₀ := ⟨k, hk⟩
   have h1 := (Finset.add_sum_erase Finset.univ
    (fun i : Fin n₀ => if i.1 = k then (K + 1) * A - α else cm i * A) (Finset.mem_univ ik)).symm
   have h2 := (Finset.add_sum_erase Finset.univ (fun i => cm i * A) (Finset.mem_univ ik)).symm
   rw [show (if ik.1 = k then (K + 1) * A - α else cm ik * A) = (K + 1) * A - α from if_pos rfl,
    Finset.sum_congr rfl fun i hi => show (if i.1 = k then (K + 1) * A - α else cm i * A) =
     cm i * A from if_neg fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)] at h1
   rw [← Finset.sum_mul, hcs, hck] at h2; rw [hmb, htl]; omega
 · rw [cumFreq, Finset.sum_mul]
   exact Finset.sum_bij (fun s hs => ⟨s.1, (Fin.lt_def.mp (Finset.mem_filter.mp hs).2).trans hk⟩)
    (fun _ hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
     Fin.lt_def.mp (Finset.mem_filter.mp hs).2⟩)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h)) (fun i hi => ⟨⟨i.1, i.2.trans_le hn₀⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_filter.mp hi).2⟩, rfl⟩)
    fun s hs => by
     have hl : s.1 < k := Fin.lt_def.mp (Finset.mem_filter.mp hs).2
     rw [hf s, dif_pos (hl.trans hk), if_neg hl.ne]
private lemma q4n {w κ m σ b K M t j D n₀ k R A α αm rem : ℕ} {hσ : 1 ≤ σ} {ℓ : Fin n₀ → ℕ}
    {f : Fin σ → ℕ} {gm : ℕ → ℕ} {C : ℝ} (hw : 1 ≤ w) (hb0 : b = 2 ^ w) (hK0 : K = 2 ^ κ)
    (hM0 : M = 2 ^ m) (hrm0 : rem = σ - n₀) (hD0 : D = b ^ t * (K + 1) - j)
    (hnl : n₀ ≤ σ) (hrl : rem < b - 1) (hj1 : 1 ≤ j) (hj2 : j < b ^ t) (hk1 : 1 ≤ k) (hkl : k < n₀)
    (hc1 : ∀ i, 1 ≤ ℓ i) (hℓl : ∀ i, ℓ i ≤ t) (hℓk : ℓ ⟨k, hkl⟩ = t)
    (hpr : ∑ i with i.1 < k, b ^ (t - ℓ i) = j) (hto : ∑ i, b ^ (t - ℓ i) = b ^ t)
    (hR : 1 ≤ R) (hrm : rem < M) (hαh : α ≤ αm) (hDA : M - rem + α = D * A)
    (hAl : 16 * b * K * b ^ t * (αm + rem + 4) ≤ A)
    (hgm : ∀ l, gm l = (∑ q ∈ Finset.range l, (b ^ t) ^ q) * (b ^ t * K * rem))
    (hαg : ∀ l ≤ R, gm l + K * rem ≤ K * α)
    (hf : ∀ s : Fin σ, f s = if hs : s.1 < n₀ then if s.1 = k then (K + 1) * A - α
      else b ^ (t - ℓ ⟨s.1, hs⟩) * (if s.1 < k then K else K + 1) * A else 1)
    (hmd : ValidRansModel w m σ f) (hfk : f ⟨k, hkl.trans_le hnl⟩ = (K + 1) * A - α)
    (hck : cumFreq f ⟨k, hkl.trans_le hnl⟩ = K * j * A)
    (hC : C = ((b * K * (2 * K + 4) + 3 : ℕ) : ℝ) /
      (1 / (2 * (D : ℝ))) ^ (b * K * (2 * K + 4) + 3)) :
    let π := ransSpread M hσ f
    ∃ Rm ∈ ransRedundancySet w κ σ, (1 - C * (1 / ((R : ℝ) + 1) + (rem : ℝ) / (M : ℝ))) *
      Finset.inf' (Finset.range (R + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ R)⟩
        (fun l => boundaryLocalKL π (matchedSource π) (b ^ t * K * (K + 1) * A - gm l)) ≤ Rm := by
 intro π; have hb : 2 ≤ b := hb0 ▸ le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
 have hK : 1 ≤ K := hK0 ▸ Nat.one_le_two_pow; have hbt : 1 ≤ b ^ t := Nat.one_le_pow t b (by omega)
 have hDp : 1 ≤ D := by
  have := Nat.add_lt_add_left hj2 (b ^ t * K); have : b ^ t * (K + 1) = b ^ t * K + b ^ t := by ring
  omega
 have hAα : 2 * αm < A := by
  have := Nat.mul_le_mul_right (16 * (αm + rem + 4)) (Nat.mul_pos (Nat.mul_pos (by omega : 0 <
   b) hK) hbt)
  linarith
 let wt : Fin n₀ → ℕ := fun i => b ^ (t - ℓ i)
 have hwp : ∀ i, b ^ ℓ i * wt i = b ^ t := fun i => by rw [← pow_add, Nat.add_sub_of_le (hℓl i)]
 have hc : IsContiguousRansSpread f π := ransSpread_isContiguous hσ hmd.2.2.1 (hM0 ▸ hmd.2.2.2)
 have hv : ValidPeriodSpread b K M σ π := hb0 ▸ hK0 ▸ hM0 ▸ validRans_to_validSpread κ hmd
 have hq := matchedSource_valid hv.2.2.1 hv.2.2.2.2
 set S := Finset.Ico (K * M) (b * (K * M)); set y0 := b ^ t * K * (K + 1) * A
 let yr : ℕ → ℕ := fun l => y0 - gm l; let sk : Fin σ := ⟨k, hkl.trans_le hnl⟩
 have hgm0 : gm 0 = 0 := by simp [hgm]
 have hgms : ∀ l, gm (l + 1) = b ^ t * gm l + b ^ t * K * rem := fun l => by
  have hs : ∀ n, ∑ q ∈ Finset.range (n + 1), (b ^ t) ^ q =
    1 + b ^ t * ∑ q ∈ Finset.range n, (b ^ t) ^ q := fun n => by
   induction n with
   | zero => simp
   | succ n ih =>
    rw [Finset.sum_range_succ]; nth_rw 2 [Finset.sum_range_succ]
    rw [mul_add, ← add_assoc, ← ih, pow_succ']
  simp only [hgm]; rw [hs l]; ring
 have hdec : ∀ l ≤ R, yr l = K * M + (K * j * A + (K * α - K * rem - gm l)) ∧
   K * α - K * rem - gm l < f sk ∧ K * j * A + (K * α - K * rem - gm l) < M := fun l hl => by
  have hgl := hαg l hl
  have hDj : b ^ t * (K + 1) = D + j := by
   rw [hD0, Nat.sub_add_cancel (hj2.le.trans (Nat.le_mul_of_pos_right _ (by omega)))]
  have : y0 = K * (D * A) + K * j * A := by
   calc y0 = K * (b ^ t * (K + 1) * A) := by ring
    _ = K * (D * A) + K * j * A := by rw [hDj]; ring
  have : K * (D * A) + K * rem = K * M + K * α := by
   rw [← hDA, mul_add, show K * (M - rem) + K * α + K * rem = K * (M - rem + rem) + K * α by ring,
    Nat.sub_add_cancel hrm.le]
  have hlf : K * α - K * rem - gm l < f sk := by
   have : K * α < (K + 1) * A - α := Nat.lt_sub_of_add_lt (by
    rw [show K * α + α = (K + 1) * α by ring]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
   rw [hfk]; omega
  have : cumFreq f sk + f sk ≤ M := by
   rw [hM0, ← hmd.2.2.2,
    cumFreq_add_freq_le_sum]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact ⟨by dsimp only [yr]; omega, hlf, by linarith⟩
 have hK1b : (K + 1) * M ≤ b * (K * M) := by
  rw [← mul_assoc]; exact Nat.mul_le_mul_right M ((by omega : K + 1 ≤ 2 *
   K).trans (Nat.mul_le_mul_right K hb))
 have hym : ∀ l ≤ R, yr l ∈ S := fun l hl => by
  obtain ⟨hd, _, hlM⟩ := hdec l hl
  exact Finset.mem_Ico.mpr ⟨by omega, (by rw [add_one_mul]; omega : yr l < (K + 1) *
   M).trans_le hK1b⟩
 have hdm : ∀ {y r}, y = K * M + r → r < M → y / M = K ∧ y % M = r := fun he hr =>
  ⟨by rw [he, mul_comm K, Nat.mul_add_div hv.2.2.1, Nat.div_eq_zero_iff.mpr (Or.inr hr), add_zero],
   by rw [he, mul_comm K, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
 have hfn : ∀ i : Fin n₀, i.1 ≠ k → f ⟨i.1, i.2.trans_le hnl⟩ =
   wt i * (if i.1 < k then K else K + 1) * A := fun i hn => by rw [hf, dif_pos i.2, if_neg hn]
 have hml : ∀ (i : Fin n₀), i.1 < k → ∀ {y}, y ∈ S → y / M = K →
   cumFreq f ⟨i.1, i.2.trans_le hnl⟩ + f ⟨i.1, i.2.trans_le hnl⟩ ≤ y % M →
   boundaryNext b K π ⟨i.1, i.2.trans_le hnl⟩ y = yr 0 := by
  intro i hi y hy hdv hge; let si : Fin σ := ⟨i.1, i.2.trans_le hnl⟩
  refine q4g hv si (ℓ i) hy (hym 0 (Nat.zero_le R)) ?_
  rw [boundaryPre, hdv, contiguous_freq hc si, contiguous_prefixCount hc si,
   min_eq_right (show f si ≤ _ by dsimp [si]; omega), hfn i hi.ne, if_pos hi]
  dsimp only [yr, y0]; rw [hgm0, Nat.sub_zero, ← hwp i]; ring
 have hmr : ∀ (i : Fin n₀), k < i.1 → ∀ {y}, y ∈ S → y / M = K →
   y % M ≤ cumFreq f ⟨i.1, i.2.trans_le hnl⟩ →
   boundaryNext b K π ⟨i.1, i.2.trans_le hnl⟩ y = yr 0 := by
  intro i hi y hy hdv hle; let si : Fin σ := ⟨i.1, i.2.trans_le hnl⟩
  refine q4g hv si (ℓ i) hy (hym 0 (Nat.zero_le R)) ?_
  rw [boundaryPre, hdv, contiguous_freq hc si, contiguous_prefixCount hc si,
   show y % M - cumFreq f si = 0 by dsimp [si]; omega, min_eq_left (Nat.zero_le _), add_zero,
   hfn i hi.ne', if_neg (by omega)]; dsimp only [yr, y0]; rw [hgm0, Nat.sub_zero, ← hwp i]; ring
 have hrmn : ∀ l ≤ R, ∀ i : Fin n₀, i.1 ≠ k →
   boundaryNext b K π ⟨i.1, i.2.trans_le hnl⟩ (yr l) = yr 0 := fun l hl i hne => by
  obtain ⟨hd, hlf, hlM⟩ := hdec l hl; obtain ⟨hdv, hmo⟩ := hdm hd hlM
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := q4e f (s := ⟨i.1, i.2.trans_le hnl⟩) (t := sk) (Fin.lt_def.mpr h)
    exact hml i h (hym l hl) hdv (by rw [hck] at h1; rw [hmo]; omega)
  · have h1 := q4e f (s := sk) (t := ⟨i.1, i.2.trans_le hnl⟩) (Fin.lt_def.mpr h)
    exact hmr i h (hym l hl) hdv (by rw [hck] at h1; rw [hmo]; omega)
 have hrsk : ∀ l < R, boundaryNext b K π sk (yr l) = yr (l + 1) := fun l hl => by
  obtain ⟨hd, hlf, hlM⟩ := hdec l hl.le; obtain ⟨hdv, hmo⟩ := hdm hd hlM
  refine q4g hv sk t (hym l hl.le) (hym (l + 1) hl) ?_
  rw [boundaryPre, hdv, hmo, contiguous_freq hc sk, contiguous_prefixCount hc sk, hck,
   Nat.add_sub_cancel_left, min_eq_left hlf.le, hfk]
  have := hαg l hl.le
  have hka := Nat.mul_le_mul_left K ((by omega : α ≤
   A).trans (Nat.le_mul_of_pos_left A (by omega : 0 < K + 1)))
  rw [show K * ((K + 1) * A - α) + (K * α - K * rem - gm l) = K * ((K + 1) * A) - (gm l + K * rem)
   by rw [Nat.mul_sub_left_distrib]; omega, Nat.mul_sub_left_distrib]
  dsimp only [yr, y0]; rw [hgms l]; congr 1 <;> ring
 have hrα : rem ≤ α :=
  Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans (hαg 0 (Nat.zero_le R))) hK
 set p0 : ℝ := 1 / (2 * (D : ℝ)); set mk := Finset.inf' (Finset.range (R + 1))
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ R)⟩ fun l => boundaryLocalKL π (matchedSource π) (yr l)
 obtain ⟨l0, hl0, he0⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ R)⟩
  fun l => boundaryLocalKL π (matchedSource π) (yr l)
 have hmn : 0 ≤ mk := by
  dsimp only [mk]; rw [he0]
  exact boundaryLocalKL_nonneg hv hq (hym l0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl0)))
 have hmk : ∀ l ∈ Finset.range (R + 1), mk ≤ boundaryLocalKL π (matchedSource π) (yr l) :=
  fun l hl => Finset.inf'_le _ hl
 have hmkR : ∀ ν : ℕ → ℝ, IsBoundaryStationary b K π (matchedSource π) ν →
   ∃ Rm ∈ ransRedundancySet w κ σ, ∑ y ∈ S, ν y * boundaryLocalKL π (matchedSource π) y = Rm :=
  fun ν hν => ⟨_, ⟨m, f, hmd, (contiguous_hasRansRedundancy_iff hmd _).mpr
   (hb0 ▸ hK0 ▸ hM0 ▸ (boundary_chain_duality b K π (matchedSource π) ν hv hq hν).2.1)⟩, rfl⟩
 by_cases hr0 : rem = 0
 · have hfx : ∀ s, boundaryNext b K π s (yr 0) = yr 0 := fun s => by
    by_cases hsk : s.1 = k
    · rw [show s = sk from Fin.ext hsk, hrsk 0 hR]; simp [yr, hgm, hr0]
    · exact hrmn 0 (Nat.zero_le R) ⟨s.1, by omega⟩ hsk
   have hy0 := hym 0 (Nat.zero_le R); let ν : ℕ → ℝ := fun y => if y = yr 0 then 1 else 0
   obtain ⟨Rm, hRm, rfl⟩ := hmkR ν ⟨fun y => by dsimp [ν]; split_ifs <;> norm_num,
    fun y hy => if_neg fun h => hy (by rwa [h]), by dsimp [ν]; rw [Finset.sum_ite_eq', if_pos hy0],
    fun y' _ => by
     simp only [ν, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']; rw [if_pos hy0]
     by_cases he : yr 0 = y'
     · subst he; rw [Finset.filter_true_of_mem fun s _ => hfx s, hq.2, if_pos rfl]
     · rw [Finset.filter_false_of_mem fun s _ => (hfx s).symm ▸ he, Finset.sum_empty,
        if_neg (Ne.symm he)]⟩
   refine ⟨_, hRm, ?_⟩
   simp only [ν, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hy0, ↓reduceIte, hr0,
    Nat.cast_zero, zero_div, add_zero]
   have hC0 : 0 ≤ C * (1 / ((R : ℝ) + 1)) := by rw [hC]; positivity
   have hk0 := boundaryLocalKL_nonneg hv hq hy0
   rcases le_or_gt 0 (1 - C * (1 / ((R : ℝ) + 1))) with hp | hp
   · exact (mul_le_mul_of_nonneg_left (hmk 0 (Finset.mem_range.mpr (Nat.zero_lt_succ R))) hp).trans
      (mul_le_of_le_one_left hk0 (by linarith))
   · exact (mul_nonpos_of_nonpos_of_nonneg hp.le hmn).trans hk0
 · have hb4 : 4 ≤ b := by
    have : w ≠ 1 := fun h => by subst h; omega
    rw [hb0]; exact le_trans (by norm_num : 4 ≤
     2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
   have hsm : StrictMono gm := strictMono_nat_of_lt_succ fun l => by
    rw [hgms]; have := Nat.le_mul_of_pos_left (gm l) hbt
    have := Nat.mul_pos (Nat.mul_pos hbt hK) (by omega : 0 < rem); omega
   have hyi : ∀ a ≤ R, ∀ c ≤ R, yr a = yr c → a = c := fun a ha c hc he => by
    have hlt : ∀ l ≤ R, gm l < y0 := fun l hl => ((Nat.le_add_right _ _).trans (hαg l hl)).trans_lt
     ((Nat.le_mul_of_pos_left _ hbt).trans_lt (by
      rw [show y0 = b ^ t * (K * ((K + 1) * A)) by ring]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
       ((by omega : α < A).trans_le (Nat.le_mul_of_pos_left A (by omega))) hK) hbt))
    have := hlt a ha; have := hlt c hc; exact hsm.injective (by dsimp [yr] at he; omega)
   have hqm : ∀ i : Fin n₀, p0 ≤ matchedSource π ⟨i.1, i.2.trans_le hnl⟩ := fun i => by
    let si : Fin σ := ⟨i.1, i.2.trans_le hnl⟩
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hv.2.2.1
    rw [matchedSource, contiguous_freq hc si, div_le_div_iff₀ (by positivity) hMp, one_mul]
    have hfg : A ≤ 2 * f si := by
     by_cases hik : i.1 = k
     · rw [show si = sk from Fin.ext hik, hfk]
       have := Nat.mul_le_mul_right A (show 2 ≤ K + 1 by omega); omega
     · rw [hfn i hik]; dsimp only [wt]
       have h1 := Nat.le_mul_of_pos_left A (Nat.mul_pos (Nat.one_le_pow (t - ℓ i) b (by omega))
        (show 0 < if i.1 < k then K else K + 1 by split_ifs <;> omega))
       omega
    exact_mod_cast (calc M ≤ D * A := by omega
     _ ≤ D * (2 * f si) := Nat.mul_le_mul_left D hfg
     _ = f si * (2 * D) := by ring)
   have hdr : ∀ l < R, ∑ s with boundaryNext b K π s (yr l) ≠ yr 0 ∧
     boundaryNext b K π s (yr l) ≠ yr (l + 1), matchedSource π s ≤ (rem : ℝ) / (M : ℝ) :=
      fun l hl => by
    have hsb : (Finset.univ.filter fun s => boundaryNext b K π s (yr l) ≠ yr 0 ∧
      boundaryNext b K π s (yr l) ≠ yr (l + 1)) ⊆ Finset.univ.filter fun s : Fin σ => ¬s.1 < n₀ :=
     fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hsn => by
      obtain ⟨_, h0, h1⟩ := Finset.mem_filter.mp hs; by_cases hsk : s.1 = k
      · rw [show s = sk from Fin.ext hsk] at h1; exact h1 (hrsk l hl)
      · exact h0 (hrmn l hl.le ⟨s.1, hsn⟩ hsk)⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsb fun s _ _ => (hq.1 s).le).trans_eq (by
     rw [Finset.sum_congr rfl fun s hs => show matchedSource π s = 1 / (M : ℝ) by
      rw [matchedSource, contiguous_freq hc s, hf s, dif_neg (Finset.mem_filter.mp hs).2,
       Nat.cast_one], Finset.sum_const, nsmul_eq_mul, mul_one_div, hrm0, q4f])
   let i0 : Fin n₀ := ⟨0, by omega⟩; let s0 : Fin σ := ⟨0, by omega⟩
   have hc0 : cumFreq f s0 = 0 := Finset.sum_eq_zero fun s hs => by simp [s0, Fin.lt_def] at hs
   have hfs0 : f s0 = wt i0 * K * A := by
    rw [hfn i0 (show i0.1 ≠ k by dsimp [i0]; omega), if_pos (show i0.1 < k from hk1)]
   have hhb : ∀ y, K * M ≤ y → y < (K + 1) * M → ∃ st : List (Fin σ), st.length ≤ 2 ∧
     (∀ s ∈ st, p0 ≤ matchedSource π s) ∧
     st.foldl (fun z s => boundaryNext b K π s z) y = yr 0 := fun y hlo hhi => by
    have hmy : y ∈ S := Finset.mem_Ico.mpr ⟨hlo, hhi.trans_le hK1b⟩
    have hdv : y / M = K := Nat.le_antisymm
     (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hv.2.2.1).mpr hhi))
     ((Nat.le_div_iff_mul_le hv.2.2.1).mpr hlo)
    by_cases hrg : f s0 ≤ y % M
    · exact ⟨[s0], by simp, by simpa using hqm i0,
       by simpa using hml i0 hk1 hmy hdv (show cumFreq f s0 + f s0 ≤ y % M by omega)⟩
    · by_cases hkn : k + 1 < n₀
      · let ir : Fin n₀ := ⟨k + 1, hkn⟩; let sr : Fin σ := ⟨k + 1, hkn.trans_le hnl⟩
        have : cumFreq f s0 + f s0 ≤ cumFreq f sr :=
         q4e f (Fin.lt_def.mpr (by dsimp [s0, sr]; omega))
        exact ⟨[sr], by simp, by simpa using hqm ir,
         hmr ir (show k < ir.1 by dsimp [ir]; omega) hmy hdv (show y % M ≤ cumFreq f sr by omega)⟩
      · have hje : j = b ^ t - 1 := by
         have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n₀ => i.1 <
          k) wt).symm
         rw [hto, hpr, show Finset.univ.filter (fun i : Fin n₀ => ¬i.1 < k) = {⟨k, hkl⟩} by
          ext i; simp [Fin.ext_iff]; omega, Finset.sum_singleton] at hsp
         simp only [wt, hℓk, Nat.sub_self, pow_zero] at hsp; omega
        have ht1 : 1 ≤ t := by by_contra h; simp [show t = 0 by omega] at hj2; omega
        have hw0 : wt i0 + 2 ≤ j := by
         have := Nat.pow_le_pow_right (by omega : 0 < b) (show t - ℓ i0 ≤ t - 1 by
          have := hc1 i0; omega)
         have : 4 * b ^ (t - 1) ≤ b ^ t := by
          rw [show t = t - 1 + 1 by omega, pow_succ']; exact Nat.mul_le_mul_right _ hb4
         have := Nat.one_le_pow (t - 1) b (by omega); dsimp [wt]; omega
        set y1 := y0 - b ^ t * K * α; obtain ⟨hd0, _, hlM0⟩ := hdec 0 (Nat.zero_le R)
        simp only [yr, hgm0, Nat.sub_zero] at hd0 hlM0
        have h1 : b ^ t * (αm + rem) < A := by
         have h0 := Nat.mul_lt_mul_of_le_of_lt (c := 16 * b * K)
          (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hK)
          (Nat.mul_lt_mul_of_pos_left (show αm + rem < αm + rem + 4 by omega) hbt) (by positivity)
         rw [show 16 * b * K * (b ^ t * (αm + rem + 4)) =
          16 * b * K * b ^ t * (αm + rem + 4) by ring] at h0; linarith
        have hsm : b ^ t * K * α + K * rem < K * A + K * A := by
         have : K * rem ≤ b ^ t * K * rem := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hbt
         have := Nat.mul_le_mul_left (b ^ t * K) hαh; have h4 := Nat.mul_lt_mul_of_pos_left h1 hK
         rw [show K * (b ^ t * (αm + rem)) = b ^ t * K * αm + b ^ t * K * rem by ring] at h4; omega
        have hgp : f s0 + b ^ t * K * α + K * rem ≤ K * j * A := by
         rw [hfs0]
         have h2 := Nat.mul_le_mul_right A (Nat.mul_le_mul_right K (show 2 ≤ j - wt i0 by omega))
         have : wt i0 * K * A + (j - wt i0) * K * A = K * j * A := by
          rw [← add_mul, ← add_mul, Nat.add_sub_cancel' (by omega), mul_comm j K]
         rw [show 2 * K * A = K * A + K * A by ring] at h2; omega
        have hy1l : y1 < (K + 1) * M := by rw [add_one_mul]; omega
        have hm1 : y1 ∈ S := Finset.mem_Ico.mpr ⟨by omega, hy1l.trans_le hK1b⟩
        have hg1 : boundaryNext b K π sk y = y1 := by
         have := q4e f (s := s0) (t := sk) (Fin.lt_def.mpr hk1); refine q4g hv sk t hmy hm1 ?_
         rw [boundaryPre, hdv, contiguous_freq hc sk, contiguous_prefixCount hc sk,
          show y % M - cumFreq f sk = 0 by omega, min_eq_left (Nat.zero_le _), add_zero, hfk,
          Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; dsimp [y1, y0]; congr 1 <;> ring
        have hdv1 : y1 / M = K := Nat.le_antisymm
         (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hv.2.2.1).mpr hy1l))
         ((Nat.le_div_iff_mul_le hv.2.2.1).mpr (by omega))
        have := Nat.div_add_mod y1 M; rw [hdv1, mul_comm M K] at this
        exact ⟨[sk, s0], by simp, fun s hs => by
         rcases List.mem_cons.mp hs with rfl | h
         · exact hqm ⟨k, hkl⟩
         · rw [List.mem_singleton.mp h]; exact hqm i0,
         by simpa [hg1] using hml i0 hk1 hm1 hdv1 (show cumFreq f s0 + f s0 ≤ y1 % M by omega)⟩
   have hy0l : y0 < (K + 1) * M := by
    obtain ⟨hd0, _, _⟩ := hdec 0 (Nat.zero_le R); simp only [yr, hgm0, Nat.sub_zero] at hd0
    rw [add_one_mul]; omega
   have hA4 : 2 * K + 4 ≤ A := by
    have h1 := Nat.mul_le_mul_left (16 * K)
     (Nat.mul_pos (Nat.mul_pos (by omega : 0 < b) hbt) (show 0 < αm + rem + 4 by omega))
    rw [show 16 * K * (b * b ^ t * (αm + rem + 4)) = 16 * b * K * b ^ t * (αm + rem + 4) by ring]
     at h1; omega
   have hds := q4d hb hK hv.2.2.1 hA4
    (q4d0 hb hK hj1 hj2 hv hc hD0 hrm hrα hDA hαh hAl hfk hck hy0l)
   obtain ⟨ν, hν⟩ := exists_boundaryStationary b K π (matchedSource π) hv hq
   obtain ⟨Rm, hRm, rfl⟩ := hmkR ν hν
   have hco := hC ▸ q4c (N := b * K * (2 * K + 4) + 3) yr hv hq hν (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith [show (1 : ℝ) ≤ D from Nat.one_le_cast.mpr hDp]))
    (by positivity) hyi hdr fun y hy => by
     obtain ⟨n, hn, h1, h2⟩ := hds y hy; obtain ⟨st, hst, ha, hf0⟩ := hhb _ h1 h2
     refine ⟨List.replicate n sk ++ st, by simp; omega, fun s hs => ?_, by rwa [List.foldl_append]⟩
     rcases List.mem_append.mp hs with h | h
     · exact List.eq_of_mem_replicate h ▸ hqm ⟨k, hkl⟩
     · exact ha s h
   set B := (Finset.range (R + 1)).image yr
   have hBs : B ⊆ S := fun y hy => by
    obtain ⟨l, hl, rfl⟩ :=
     Finset.mem_image.mp hy; exact hym l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
   have hBg : 1 - C * (1 / ((R : ℝ) + 1) + (rem : ℝ) / (M : ℝ)) ≤ ∑ y ∈ B, ν y := by
    linarith [Finset.sum_sdiff (f := ν) hBs, hν.2.2.1, hco]
   refine ⟨_, hRm, (mul_le_mul_of_nonneg_right hBg hmn).trans ?_⟩
   rw [Finset.sum_mul]
   exact (Finset.sum_le_sum fun y hy => by
    obtain ⟨l, hl, rfl⟩ :=
     Finset.mem_image.mp hy; exact mul_le_mul_of_nonneg_left (hmk l hl) (hν.1 _)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hBs fun y hy _ =>
     mul_nonneg (hν.1 y) (boundaryLocalKL_nonneg hv hq hy))

/-- Pointwise caterpillar and frequency-`1` tail-split rANS lower bound: for every `w >= 1`,
`kappa`, `sigma >= 2 ^ w`, and `1 <= j < (2 ^ w) ^ t` (`t = prefixTreeDepth (2 ^ w) sigma`),
`chordGap K (K j / (b ^ t (K + 1) - j)) / ln 2 <= worstCaseRedundancy w kappa sigma`, with
`b = 2 ^ w` and `K = 2 ^ kappa`. -/
theorem caterpillar_rans_point_lower_bound (w κ σ j : ℕ) (hw : 1 ≤ w) (hσ : 2 ^ w ≤ σ)
    (hj : j ∈ Finset.Ico 1 ((2 ^ w) ^ prefixTreeDepth (2 ^ w) σ)) :
    chordGap ((2 ^ κ : ℕ) : ℝ)
        (((2 ^ κ : ℕ) : ℝ) * (j : ℝ) /
          ((((2 ^ w) ^ prefixTreeDepth (2 ^ w) σ : ℕ) : ℝ) * (((2 ^ κ : ℕ) : ℝ) + 1) -
            (j : ℝ))) /
        Real.log 2 ≤
      worstCaseRedundancy w κ σ := by
 let b := 2 ^ w; let K := 2 ^ κ; let t := prefixTreeDepth b σ
 have hb : 2 ≤ b := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
 have hK : 1 ≤ K := Nat.one_le_two_pow; have hσ1 : 1 ≤ σ := by omega
 have ht : 1 ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
 obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
 obtain ⟨ℓ, k, hkl, hk1, hcp, hℓl, hℓk, hpr, hto⟩ := q4b hb ht hj1 hj2
 let n₀ := 1 + t * (b - 1)
 have hnl : n₀ ≤ σ := by have : t * (b - 1) ≤ σ - 1 := Nat.div_mul_le_self (σ - 1) (b - 1); omega
 let rem := σ - n₀; have hbt : 1 ≤ b ^ t := Nat.one_le_pow t b (by omega)
 have hrl : rem < b - 1 := by
  by_contra h
  have h0 : t + 1 ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [add_one_mul]; omega)
  omega
 let D := b ^ t * (K + 1) - j
 have hKj : K * j < D := Nat.lt_sub_of_add_lt (by
  rw [show b ^ t * (K + 1) = K * b ^ t + b ^ t by ring]
  exact Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hj2 hK) hj2)
 have hDp : 1 ≤ D := by omega
 rw [show (((2 ^ w) ^ prefixTreeDepth (2 ^ w) σ : ℕ) : ℝ) * (((2 ^ κ : ℕ) : ℝ) + 1) - (j : ℝ) =
  (D : ℝ) by dsimp [D, b, K, t]; rw [Nat.cast_sub (hj2.le.trans (Nat.le_mul_of_pos_right _
   (Nat.succ_pos _))), Nat.cast_mul, Nat.cast_succ]]
 set tg : ℝ := chordGap (K : ℝ) ((K : ℝ) * (j : ℝ) / (D : ℝ)) / Real.log 2
 have htp : 0 < tg := div_pos (chordGap_pos (by positivity) (by positivity)
  ((div_lt_one (by positivity)).mpr (by exact_mod_cast hKj))) log_two_pos
 obtain ⟨_, hlub, _, hw0, _, _⟩ := rans_redundancy_wellposed w κ σ hw hσ1
 refine le_of_forall_pos_le_add fun ε hε => ?_
 let cm : Fin n₀ → ℕ := fun i => b ^ (t - ℓ i) * if i.1 < k then K else K + 1
 have hcs : ∑ i, cm i = D := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun i : Fin n₀ => i.1 < k]
  have hL : ∑ i with i.1 < k, cm i = j * K := by
   rw [Finset.sum_congr rfl fun i hi => show cm i = b ^ (t - ℓ i) * K by
    dsimp [cm]; rw [if_pos (Finset.mem_filter.mp hi).2], ← Finset.sum_mul]; exact congrArg (· *
     K) hpr
  have hws := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n₀ => i.1 < k)
   fun i => b ^ (t - ℓ i)).symm
  rw [hpr, hto] at hws
  have hR : ∑ i with ¬i.1 < k, cm i = (b ^ t - j) * (K + 1) := by
   rw [Finset.sum_congr rfl fun i hi => show cm i = b ^ (t - ℓ i) * (K + 1) by
    dsimp [cm]; rw [if_neg (Finset.mem_filter.mp hi).2], ← Finset.sum_mul]
   exact congrArg (· * (K + 1)) (by omega)
  have hjb : j ≤ b ^ t := hj2.le
  rw [hL, hR]; dsimp only [D]; zify [hjb,
   hjb.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos K))]; ring
 let N := b * K * (2 * K + 4) + 3
 set C : ℝ := (N : ℝ) / (1 / (2 * (D : ℝ))) ^ N
 have hCn : 0 ≤ C := by positivity
 have hCd : C = (N : ℝ) / (1 / (2 * (D : ℝ))) ^ N := rfl; clear_value C
 obtain ⟨R0, hRb⟩ := exists_nat_gt (3 * tg * C / ε); let R := R0 + 1
 let gm : ℕ → ℕ := fun l => (∑ q ∈ Finset.range l, (b ^ t) ^ q) * (b ^ t * K * rem)
 let sA := (∑ q ∈ Finset.range (R + 1), (b ^ t) ^ q) * (b ^ t * rem) + 2
 let Am : ℕ → ℕ := fun m => (2 ^ m - rem) / D + sA
 let αf : ℕ → ℕ := fun m => D * Am m - (2 ^ m - rem)
 let fm : ℕ → Fin σ → ℕ := fun m s =>
  if hs : s.1 < n₀ then if s.1 = k then (K + 1) * Am m - αf m else cm ⟨s.1, hs⟩ * Am m else 1
 let αm := D * (sA + 1)
 have hαb : ∀ m, rem < 2 ^ m → sA - 1 ≤ αf m ∧ αf m ≤ αm ∧ 2 ^ m - rem + αf m = D * Am m :=
  fun m _ => by
   have := Nat.div_add_mod (2 ^ m - rem) D; have := Nat.mod_lt (2 ^ m - rem) hDp
   have : D * Am m = D * ((2 ^ m - rem) / D) + D * (sA - 1) + D := by
    dsimp only [Am]; conv_lhs => rw [show sA = sA - 1 + 1 by omega]
    ring
   have := Nat.le_mul_of_pos_left (sA - 1) hDp
   have : D * (sA + 1) = D * (sA - 1) + 2 * D := by rw [show sA + 1 = sA - 1 + 2 by omega]; ring
   dsimp [αf, αm]; omega
 have hαg : ∀ m, rem < 2 ^ m → ∀ l ≤ R, gm l + K * rem ≤ K * αf m := fun m hm l hl => by
  have hlo := (hαb m hm).1
  have hgm : gm l ≤ gm R :=
   Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset (Finset.range_mono hl))
  have hp1 : 1 ≤ (b ^ t) ^ R := Nat.one_le_pow R _ hbt
  have hsg := (Nat.add_le_add_left hp1 _).trans_eq (Finset.sum_range_succ _ R).symm
  calc gm l + K * rem ≤ (∑ q ∈ Finset.range R, (b ^ t) ^ q + 1) * (b ^ t * K * rem) := by
        rw [add_one_mul]
        exact Nat.add_le_add hgm (by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hbt)
   _ ≤ (∑ q ∈ Finset.range (R + 1), (b ^ t) ^ q) * (b ^ t * K * rem) := Nat.mul_le_mul_right _ hsg
   _ = K * ((∑ q ∈ Finset.range (R + 1), (b ^ t) ^ q) * (b ^ t * rem)) := by ring
   _ ≤ K * αf m := Nat.mul_le_mul_left K (by dsimp [sA] at hlo; omega)
 let Mt := 16 * b * K * D * b ^ t * (αm + rem + 4)
 have h16D : 16 * D * (αm + rem + 4) ≤ Mt := (Nat.le_mul_of_pos_left _
  (Nat.mul_pos (Nat.mul_pos (by omega : 0 < b) hK) hbt)).trans_eq (by dsimp [Mt]; ring)
 have hrm : ∀ {m}, Mt ≤ 2 ^ m → rem < 2 ^ m := fun hm => by
  have := le_mul_of_one_le_left (Nat.zero_le (αm + rem + 4)) (show 1 ≤ 16 * D by omega); omega
 have hrα : ∀ {m}, Mt ≤ 2 ^ m → rem ≤ αf m := fun hm =>
  Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans (hαg _ (hrm hm) 0 (Nat.zero_le R))) hK
 have hAl : ∀ {m}, Mt ≤ 2 ^ m → 16 * b * K * b ^ t * (αm + rem + 4) ≤ Am m := fun hm => by
  have := hrm hm; have := (hαb _ (hrm hm)).2.2; have := hrα hm
  exact le_of_mul_le_mul_left (a := D)
   (by have : D * (16 * b * K * b ^ t * (αm + rem + 4)) = Mt := by dsimp [Mt]; ring
       omega) hDp
 let sk : Fin σ := ⟨k, hkl.trans_le hnl⟩
 have hvm : ∀ m, Mt ≤ 2 ^ m → ValidRansModel w m σ (fm m) ∧
   fm m sk = (K + 1) * Am m - αf m ∧ cumFreq (fm m) sk = K * j * Am m := fun m hm => by
  obtain ⟨_, hαh, hDA⟩ := hαb m (hrm hm); have := hAl hm
  have : 1 * (αm + 1) ≤ 16 * b * K * b ^ t * (αm + rem + 4) :=
   Nat.mul_le_mul (Nat.mul_pos (Nat.mul_pos (by omega) hK) hbt) (by omega)
  obtain ⟨hv, hfk, hcf⟩ := q4m hw hσ1 hnl hkl cm
   (by dsimp [cm]; rw [hℓk, Nat.sub_self, pow_zero, one_mul, if_neg (lt_irrefl k)])
   (fun i => Nat.mul_pos (Nat.one_le_pow _ b (by omega)) (by split_ifs <;> omega)) hcs (by omega)
   ((by omega : αf m <
    Am m).trans_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))) hDA (fm m) fun _ => rfl
  refine ⟨hv, hfk, hcf.trans (congrArg (· * Am m) ?_)⟩
  rw [Finset.sum_congr rfl fun i hi => show cm i = K * b ^ (t - ℓ i) by
   dsimp [cm]; rw [if_pos (Finset.mem_filter.mp hi).2, mul_comm], ← Finset.mul_sum, hpr]
 have htkl : ∀ l ≤ R, Filter.Tendsto (fun m => if Mt ≤ 2 ^ m then
   boundaryLocalKL (ransSpread (2 ^ m) hσ1 (fm m)) (matchedSource (ransSpread (2 ^ m) hσ1 (fm m)))
    (b ^ t * K * (K + 1) * Am m - gm l) else tg) Filter.atTop (nhds tg) := fun l hl =>
  q4h hσ1 hK hDp h16D (em := fun m => K * αf m - K * rem - gm l) sk
   (fun m hm => ⟨hrα hm, (hαb m (hrm hm)).2⟩)
   (fun m hm => (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left K (hαb m (hrm
    hm)).2.1)))
   hvm fun m hm => by
    have hr := hrm hm; obtain ⟨_, hαh, hDA⟩ := hαb m hr; have := hαg m hr l hl
    have hKA : K * αm + K ≤ Am m := by
     rw [← mul_add_one]; exact ((show K * (αm + 1) ≤ K * (16 * b * b ^ t) * (αm + rem + 4) by
      rw [mul_assoc]; exact Nat.mul_le_mul_left K ((le_mul_of_one_le_left (Nat.zero_le _)
       (Nat.mul_pos (by omega) hbt)).trans (Nat.mul_le_mul_left _ (by omega)))).trans_eq
       (by ring)).trans (hAl hm)
    have hk1 := Nat.mul_le_mul_left K hαh; have hk2 := Nat.le_mul_of_pos_left αm hK
    have hk3 := Nat.le_mul_of_pos_left (Am m) hK
    have h2 : K * j * Am m + Am m ≤ D * Am m :=
     by rw [← add_one_mul]; exact Nat.mul_le_mul_right _ hKj
    have h4 : K * αf m - K * rem - gm l ≤ K * αm :=
     (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hk1)
    have hDj : b ^ t * (K + 1) = D + j :=
     (Nat.sub_add_cancel (hj2.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos K)))).symm
    have hy : b ^ t * K * (K + 1) * Am m = K * (D * Am m) + K * j * Am m := by
     rw [show b ^ t * K * (K + 1) * Am m = K * (b ^ t * (K + 1)) * Am m by ring, hDj]; ring
    have h3 := congrArg (K * ·) hDA; rw [mul_add, Nat.mul_sub_left_distrib] at h3
    have := Nat.mul_le_mul_left K hr.le
    have hfl : K * αf m - K * rem - gm l < fm m sk := by rw [(hvm m hm).2.1, add_one_mul]; omega
    have hcs : cumFreq (fm m) sk + fm m sk ≤ 2 ^ m := (cumFreq_add_freq_le_sum (fm m) sk).trans_le
     ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq (hvm m hm).1.2.2.2)
    exact ⟨by omega, hfl, by rw [← (hvm m hm).2.2]; omega⟩
 have hCR : C * (1 / ((R : ℝ) + 1)) * tg < ε / 3 := by
  have h1 := (div_lt_iff₀ hε).mp (hRb.trans ((Nat.cast_lt.mpr (lt_add_one R0)).trans (lt_add_one (R
   : ℝ))))
  rw [show C * (1 / ((R : ℝ) + 1)) * tg = tg * C / ((R : ℝ) + 1) by ring,
   div_lt_iff₀ (by positivity)]
  linarith
 have hti : Filter.Tendsto (fun m : ℕ => C * ((rem : ℝ) / (2 ^ m : ℝ)) *
  tg) Filter.atTop (nhds 0) := by
  simpa [one_div_pow, div_eq_mul_inv] using (((tendsto_pow_atTop_nhds_zero_of_lt_one
   (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (rem : ℝ)).const_mul C).mul_const tg
 obtain ⟨m, hmM, hmk, hmr⟩ := ((Filter.eventually_ge_atTop Mt).and
  ((((Filter.eventually_all_finset (Finset.range (R + 1))).mpr fun l hl =>
   (htkl l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).eventually
    (lt_mem_nhds (show tg - ε / 3 < tg by linarith)))).and
   (hti.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))))).exists
 have hm2 : Mt ≤ 2 ^ m := hmM.trans Nat.lt_two_pow_self.le
 obtain ⟨_, hαh, hDA⟩ := hαb m (hrm hm2); obtain ⟨hv, hfk, hcf⟩ := hvm m hm2
 obtain ⟨Rm, hRm, hlo⟩ := q4n (hσ := hσ1) (f := fm m) hw rfl rfl rfl rfl rfl hnl hrl hj1 hj2 hk1 hkl
  hcp.1 hℓl hℓk hpr hto (Nat.succ_pos R0) (hrm hm2) hαh hDA (hAl hm2) (fun _ => rfl)
  (hαg m (hrm hm2)) (fun _ => rfl) hv hfk hcf hCd
 have hhi := hlo.trans (hlub.1 hRm); rw [Nat.cast_pow, Nat.cast_ofNat] at hhi
 have hkl : tg - ε / 3 < Finset.inf' (Finset.range (R + 1))
   ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ R)⟩ fun l =>
   boundaryLocalKL (ransSpread (2 ^ m) hσ1 (fm m)) (matchedSource (ransSpread (2 ^ m) hσ1 (fm m)))
    (b ^ t * K * (K + 1) * Am m - gm l) :=
  (Finset.lt_inf'_iff _).mpr fun l hl => by simpa only [if_pos hm2] using hmk l hl
 set η : ℝ := 1 / ((R : ℝ) + 1) + (rem : ℝ) / (2 ^ m : ℝ)
 have hη : 0 ≤ C * η := by positivity
 have hsm : C * η * tg < 2 * ε / 3 := by
  linarith [show C * η * tg = C * (1 / ((R : ℝ) + 1)) * tg + C * ((rem : ℝ) / (2 ^ m : ℝ)) *
   tg by ring]
 rcases le_or_gt 0 (1 - C * η) with hc | hc
 · have : tg - ε < (1 - C * η) * (tg - ε / 3) := by
    rcases le_or_gt tg (ε / 3) with h | h
    · nlinarith
    · linarith [mul_le_mul_of_nonneg_left (show tg - ε / 3 ≤ tg by linarith) hη]
   linarith [mul_le_mul_of_nonneg_left hkl.le hc]
 · linarith [mul_lt_mul_of_pos_right (show 1 < C * η by linarith) htp]

/-- General-radix caterpillar envelope sandwich and exponential convergence to the Specht bound
`U(2 ^ kappa)`: for every `w >= 1`, `kappa : Nat`, and `sigma >= 2 ^ w`, setting
`t = floor((sigma - 1) / (2 ^ w - 1))`,
`U_b(K; sigma) <= r_b(K; sigma) <= r_b^<=(K; sigma) <= U(K)` and
`U(K) - r_b(K; sigma) <= ((K + 1) ^ 2 / (8 K ^ 4 ln 2)) / b ^ (2 t)` (`b = 2 ^ w, K = 2 ^ kappa`).
-/
theorem worstCaseRedundancy_exponential_sandwich (w κ σ : ℕ) (hw : 1 ≤ w) (hσ : 2 ^ w ≤ σ) :
    let b := 2 ^ w
    let K := 2 ^ κ
    let t := prefixTreeDepth b σ
    prefixEnvelope b K σ ≤ worstCaseRedundancy w κ σ ∧
    worstCaseRedundancy w κ σ ≤ cumWorstCaseRedundancy w κ σ ∧
    cumWorstCaseRedundancy w κ σ ≤ spechtRedundancy K ∧
    spechtRedundancy K - worstCaseRedundancy w κ σ ≤
      ((K : ℝ) + 1) ^ 2 / (8 * (K : ℝ) ^ 4 * Real.log 2) / (b : ℝ) ^ (2 * t) := by
 intro b K t; have hb : 2 ≤ b := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
 have hK : 1 ≤ K := Nat.one_le_two_pow
 have ht : 1 ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
 have hbt : 2 ≤ b ^ t := hb.trans (Nat.le_self_pow (by omega) b)
 obtain ⟨_, _, _, _, hlc, hcl⟩ := rans_redundancy_wellposed w κ σ hw (by omega)
 refine ⟨csSup_le ⟨_, ⟨1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨le_rfl, hbt⟩), rfl⟩⟩ ?_, hlc, hcl,
  ?_⟩
 · rintro _ ⟨j, hj,
  rfl⟩; exact caterpillar_rans_point_lower_bound w κ σ j hw hσ (Finset.mem_coe.mp hj)
 set Kr : ℝ := (K : ℝ); set us := spechtOptU Kr; set B : ℝ := ((b ^ t : ℕ) : ℝ)
 have hKr : 1 ≤ Kr := Nat.one_le_cast.mpr hK; have hKp : 0 < Kr := by positivity
 have hB2 : 2 ≤ B := Nat.ofNat_le_cast.mpr hbt; obtain ⟨hu0, hu1⟩ := spechtOptU_mem_Ioo hKp
 set x := B * (Kr + 1) * us / (Kr + us)
 have hug : Kr / (2 * Kr + 1) < us := by
  have hm := binarySlope_pos hKr; unfold binarySlope at hm
  have hlp : 0 < Real.log (1 + 1 / Kr) :=
   lt_trans (by positivity) (inv_add_one_lt_log_one_add_inv hKp)
  have : 1 / (Kr + Kr / (2 * Kr + 1)) = (2 * Kr + 1) / (2 * Kr * (Kr + 1)) := by field_simp; ring
  have := (lt_div_iff₀ hlp).mpr ((lt_div_iff₀' (by positivity)).mp
   (show Real.log (1 + 1 / Kr) < 1 / (Kr + Kr / (2 * Kr + 1)) by linarith))
  dsimp [us, spechtOptU]; linarith
 have huh : us < 1 / 2 := by
  have hgt : 2 / (2 * Kr + 1) < Real.log (1 + 1 / Kr) := by
   linarith [(log_one_add_inv_series_bounds hKp).1, show 0 < 2 / (3 * (2 * Kr +
    1) ^ 3) by positivity]
  have h1 : 1 / Real.log (1 + 1 / Kr) < (2 * Kr + 1) / 2 :=
   (div_lt_div_iff₀ (lt_trans (by positivity) hgt) (by norm_num)).mpr
    (by linarith [(div_lt_iff₀ (show 0 < 2 * Kr + 1 by positivity)).mp hgt])
  dsimp [us, spechtOptU]; linarith
 have hxh : 1 / 2 < x := (div_lt_div_iff₀ (by norm_num) (by positivity)).mpr
  (by nlinarith [show 0 ≤ (Kr + 1) * us by positivity,
   (div_lt_iff₀ (show 0 < 2 * Kr + 1 by positivity)).mp hug])
 have hxB : x < B - 1 / 2 := (div_lt_iff₀ (by positivity)).mpr (by
  have : 0 ≤ Kr * (1 - us) := by nlinarith only [hKr, huh]
  nlinarith only [hB2, this, hKr, huh])
 let j0 : ℕ := ⌊x + 1 / 2⌋₊; have hjl : (j0 : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by positivity)
 have hjg : x + 1 / 2 - 1 < (j0 : ℝ) := Nat.sub_one_lt_floor _
 have hj0 : j0 ∈ Finset.Ico 1 (b ^ t) := Finset.mem_Ico.mpr
  ⟨Nat.floor_pos.mpr (by linarith), Nat.cast_lt (α := ℝ).mp (by linarith)⟩
 have hjr : (j0 : ℝ) < B := Nat.cast_lt.mpr (Finset.mem_Ico.mp hj0).2
 set uj := Kr * (j0 : ℝ) / (B * (Kr + 1) - (j0 : ℝ))
 have hd1 : 0 < B * (Kr + 1) - (j0 : ℝ) := by nlinarith
 have hku : 0 < Kr + us := by positivity
 have hdu : |uj - us| ≤ (Kr + 1) / (2 * Kr * B) := by
  rw [show uj - us = (Kr + us) * ((j0 : ℝ) - x) / (B * (Kr + 1) - (j0 : ℝ)) by
   rw [eq_div_iff hd1.ne']
   linear_combination (div_mul_cancel₀ (Kr * (j0 : ℝ)) hd1.ne' : uj * _ = _) +
    (div_mul_cancel₀ (B * (Kr + 1) * us) hku.ne' : x * _ = _),
   abs_div, abs_mul, abs_of_pos hku, abs_of_pos hd1]
  have hnm : (Kr + us) * |(j0 : ℝ) - x| ≤ (Kr + 1) * (1 / 2) := mul_le_mul (by linarith only [hu1])
   (abs_le.mpr ⟨by linarith only [hjg], by linarith only [hjl]⟩) (abs_nonneg _) (by positivity)
  have hKB : 0 < Kr * B := by positivity
  exact (div_le_div₀ (by positivity) hnm hKB (by nlinarith only [hjr, hB2])).trans_eq
   (by field_simp)
 have hsn := (chordGap_specht_sandwich (u := uj) hKp ⟨div_nonneg (by positivity) hd1.le,
  (div_le_one hd1).mpr (by nlinarith only [hjr, hKr])⟩).2
 have hsq : (uj - us) ^ 2 ≤ ((Kr + 1) / (2 * Kr * B)) ^ 2 :=
  sq_abs (uj - us) ▸ pow_le_pow_left₀ (abs_nonneg _) hdu 2
 have hpt : chordGap Kr uj / Real.log 2 ≤ worstCaseRedundancy w κ σ := by
  simpa only [uj, Kr, B, K, b, t, Nat.cast_pow, Nat.cast_ofNat] using
   caterpillar_rans_point_lower_bound w κ σ j0 hw hσ hj0
 have hgn := (hsn.trans (div_le_div_of_nonneg_right hsq (by positivity))).trans_eq
  (show ((Kr + 1) / (2 * Kr * B)) ^ 2 / (2 * Kr ^ 2) = (Kr + 1) ^ 2 / (8 * Kr ^ 4) / (b : ℝ) ^ (2 *
   t)
   by rw [← show B ^ 2 = (b : ℝ) ^ (2 * t) by simp only [B, Nat.cast_pow]; rw [← pow_mul, mul_comm]]
      field_simp; ring)
 have hd2 := div_le_div_of_nonneg_right hgn log_two_pos.le
 rw [sub_div, show (Kr + 1) ^ 2 / (8 * Kr ^ 4) / (b : ℝ) ^ (2 * t) / Real.log 2 =
  (Kr + 1) ^ 2 / (8 * Kr ^ 4 * Real.log 2) / (b : ℝ) ^ (2 * t) by
  field_simp [log_two_ne_zero]] at hd2
 rw [spechtRedundancy_eq]; linarith

/-- Explicit four-symbol radix-`2` strict separation from the binary/ternary ceiling at `K = 1`
(`r_2(1; 4) >= log_2(16 / 11) - 5 / 11 > 5 / 3 - log_2 3 = T(1)`) and at `K = 2`
(`r_2(2; 4) >= Delta_2(10 / 19) / ln 2 > 1 - h_2(2 / 5) = T(2)`). -/
theorem four_symbol_radix_two_separation :
    Real.log (16 / 11 : ℝ) / Real.log 2 - 5 / 11 ≤ worstCaseRedundancy 1 0 4 ∧
    binarySupremum 1 < Real.log (16 / 11 : ℝ) / Real.log 2 - 5 / 11 ∧
    chordGap 2 (10 / 19) / Real.log 2 ≤ worstCaseRedundancy 1 1 4 ∧
    binarySupremum 2 < chordGap 2 (10 / 19) / Real.log 2 := by
 have ht4 : prefixTreeDepth (2 ^ 1) 4 = 3 := by norm_num [prefixTreeDepth]
 refine ⟨le_trans (le_of_eq ?_) (caterpillar_rans_point_lower_bound 1 0 4 5 le_rfl (by norm_num)
  (by rw [ht4]; norm_num)), ?_, ?_, ?_⟩
 · rw [ht4, chordGap]; norm_num [Real.log_one, sub_div, mul_div_cancel_right₀ _ log_two_ne_zero]
 · rw [binarySupremum_one]
   have hl := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 70 * 11 ^ 33 < 16 ^ 33 *
    3 ^ 33)
   rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl; push_cast at hl
   refine lt_of_mul_lt_mul_right ?_ log_two_pos.le
   rw [Real.log_div (by norm_num) (by norm_num), sub_mul, sub_mul,
    div_mul_cancel₀ _ log_two_ne_zero, div_mul_cancel₀ _ log_two_ne_zero]; linarith
 · have h0 :=
  caterpillar_rans_point_lower_bound 1 1 4 5 le_rfl (by norm_num) (by rw [ht4]; norm_num)
   rw [ht4] at h0; convert h0 using 2; norm_num
 · rw [binarySupremum_eq_chordGap 2 (by norm_num)]; norm_num
   refine div_lt_div_of_pos_right ?_ log_two_pos
   have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 12 * 19 ^ 95 < 2 ^ 202 *
    5 ^ 95)
   rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl; push_cast at hl
   rw [chordGap, chordGap, show (2 : ℝ) + 2 / 5 = 2 ^ 2 * 3 / 5 by norm_num,
    show (2 : ℝ) + 10 / 19 = 2 ^ 4 * 3 / 19 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow,
    show (2 : ℝ) + 1 = 3 by norm_num]; push_cast; linarith
private lemma q4o {κ t : ℕ} (hκ : 1 ≤ κ) (ht : κ + 2 ≤ t) :
    2 ^ (t - 1) + 1 ∈ Finset.Ico 1 (2 ^ t) ∧
    binaryNat ((2 ^ κ : ℕ) : ℝ) < chordGap ((2 ^ κ : ℕ) : ℝ)
      (((2 ^ κ : ℕ) : ℝ) * ((2 ^ (t - 1) + 1 : ℕ) : ℝ) /
        (((2 ^ t : ℕ) : ℝ) * (((2 ^ κ : ℕ) : ℝ) + 1) - ((2 ^ (t - 1) + 1 : ℕ) : ℝ))) := by
 set K := 2 ^ κ; set j := 2 ^ (t - 1) + 1
 have h2t : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ', show t - 1 + 1 = t by omega]
 have : 2 ≤ 2 ^ (t - 1) := le_trans (by norm_num : 2 ≤
  2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
 refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
 set Kr : ℝ := (K : ℝ); set H : ℝ := ((2 ^ (t - 1) : ℕ) : ℝ)
 have hK2 : (2 : ℝ) ≤ Kr :=
  Nat.ofNat_le_cast.mpr (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hκ))
 have hHg : 2 * Kr ≤ H := by
  simpa only [Kr, H, Nat.cast_mul, Nat.cast_ofNat] using Nat.cast_le (α := ℝ).mpr
   (show 2 * K ≤ 2 ^ (t -
    1) from (pow_succ' 2 κ).symm ▸ Nat.pow_le_pow_right (by norm_num) (by omega))
 set uK := Kr / (2 * Kr + 1); set uj := Kr * (j : ℝ) / (((2 ^ t : ℕ) : ℝ) * (Kr + 1) - (j : ℝ))
 have hd2 : 0 < H * (2 * Kr + 1) - 1 := by nlinarith
 have h21 : (2 * Kr + 1 : ℝ) ≠ 0 := by positivity
 have hdf : uj - uK = 2 * Kr * (Kr + 1) / ((2 * Kr + 1) * (H * (2 * Kr + 1) - 1)) := by
  have h1 : uj * (H * (2 * Kr + 1) - 1) = Kr * (H + 1) :=
   (show uj = Kr * (H + 1) / (H * (2 * Kr + 1) - 1) by
    simp only [uj, j, H, h2t]; push_cast; congr 1; ring) ▸ div_mul_cancel₀ _ hd2.ne'
  rw [eq_div_iff (mul_ne_zero h21 hd2.ne')]
  linear_combination (2 * Kr + 1) * h1 - (H * (2 * Kr + 1) - 1) * (div_mul_cancel₀ Kr h21 : uK * _ =
   _)
 have hdp : 0 < uj - uK := hdf.symm ▸ by positivity
 by_cases h23 : κ = 1 ∧ t = 3
 · rcases h23 with ⟨rfl, rfl⟩; change binaryNat Kr < chordGap Kr uj
   rw [show uj = 10 / 19 by norm_num [uj, Kr, K, j], show Kr = 2 by norm_num [Kr, K]]
   exact (div_lt_div_iff_of_pos_right log_two_pos).mp
    (binarySupremum_eq_binaryNat 2 (by norm_num) ▸ four_symbol_radix_two_separation.2.2.2)
 · have hKp : 0 < Kr := by positivity
   have hKu : 0 < Kr + uK := by positivity
   let φ : ℝ → ℝ := fun s => chordGap Kr s - binaryNat Kr -
    binarySlope Kr * (s - uK) + (s - uK) ^ 2 / (2 * (Kr + uK) ^ 2)
   have hdφ : ∀ s ∈ Set.Icc uK uj, HasDerivAt φ ((s - uK) * ((Kr + s) * (Kr + uK) -
     (Kr + uK) ^ 2) / ((Kr + uK) ^ 2 * (Kr + s) * (Kr + uK))) s := fun s hs => by
    have hKs : 0 < Kr + s := by linarith [hs.1]
    refine ((((hasDerivAt_chordGap hKp hKs).sub_const _).sub
     ((((hasDerivAt_id' s).sub_const uK).const_mul _).congr_deriv (by ring))).add
     (((((hasDerivAt_id' s).sub_const uK).pow 2).div_const (2 * (Kr + uK) ^ 2)).congr_deriv
      (show _ = (s - uK) / (Kr + uK) ^ 2 by field_simp [hKu.ne']; ring))).congr_deriv ?_
    rw [show binarySlope Kr = 1 / (Kr + uK) - Real.log (1 + 1 / Kr) by
     unfold binarySlope; simp only [uK]; field_simp [hKp.ne', h21]; ring]
    field_simp [hKs.ne', hKu.ne']; ring
   have hq : φ uK ≤ φ uj := monotoneOn_of_deriv_nonneg (convex_Icc uK uj)
    (fun s hs => (hdφ s hs).continuousAt.continuousWithinAt)
    (fun s hs => by
     rw [interior_Icc] at hs
     exact (hdφ s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt)
    (fun s hs => by
     rw [interior_Icc] at hs; rw [(hdφ s ⟨hs.1.le, hs.2.le⟩).deriv]
     have : 0 < Kr + s := by linarith [hs.1]
     exact div_nonneg (mul_nonneg (by linarith [hs.1]) (by nlinarith [hs.1])) (by positivity))
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
   rw [show φ uK = 0 by simp [φ, binaryNat, uK]] at hq; dsimp only [φ] at hq
   suffices hlm : uj - uK < 2 * (Kr + uK) ^ 2 * binarySlope Kr by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * (Kr + uK) ^ 2)).mpr
     (by linarith [mul_lt_mul_of_pos_right hlm hdp] : (uj - uK) ^ 2 < binarySlope Kr * (uj - uK) *
      _)
    linarith only [hq, this]
   refine (hdf ▸ ?_ : uj - uK ≤ _).trans_lt
    (mul_lt_mul_of_pos_left (binarySlope_bounds (by linarith : 1 ≤ Kr)).1 (by positivity))
   rw [show 2 * (Kr + uK) ^ 2 * (4 / (3 * (2 * Kr + 1) ^ 3)) =
    32 * Kr ^ 2 * (Kr + 1) ^ 2 / (3 * (2 * Kr + 1) ^ 5) by simp only [uK]; field_simp [h21]; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
   suffices hr : 3 * (2 * Kr + 1) ^ 4 ≤ 16 * Kr * (Kr + 1) * (H * (2 * Kr + 1) - 1) by
    linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * Kr * (Kr + 1) * (2 * Kr +
     1) by positivity)]
   by_cases h1 : κ = 1
   · have : (8 : ℝ) ≤ H := Nat.ofNat_le_cast.mpr
      (le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega)))
     rw [show Kr = 2 by simp [Kr, K, h1]]; linarith
   · have hK4 : (4 : ℝ) ≤ Kr := Nat.ofNat_le_cast.mpr
      (le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega)))
     refine le_trans (b := 16 * Kr * (Kr + 1) * (2 * Kr * (2 * Kr + 1) - 1)) ?_
      (mul_le_mul_of_nonneg_left (by nlinarith only [hHg, hK4]) (by positivity))
     set d := Kr - 4; have hd : 0 ≤ d := by linarith only [hK4]
     have hp : (0 : ℝ) ≤ 16 * d ^ 4 + 256 * d ^ 3 + 1480 * d ^ 2 + 3608 * d + 3037 := by positivity
     rw [show Kr = d + 4 by dsimp [d]; ring]
     linarith only [hp, show 16 * (d + 4) * (d + 4 + 1) * (2 * (d + 4) * (2 * (d + 4) + 1) - 1) -
      3 * (2 * (d + 4) + 1) ^ 4 = 16 * d ^ 4 + 256 * d ^ 3 + 1480 * d ^ 2 + 3608 * d + 3037 by ring]
private lemma q4p {κ t j : ℕ} (hκ : 1 ≤ κ) (ht1 : 1 ≤ t) (htl : t ≤ κ + 1)
    (hj : j ∈ Finset.Ico 1 (2 ^ t)) :
    chordGap ((2 ^ κ : ℕ) : ℝ) (((2 ^ κ : ℕ) : ℝ) * (j : ℝ) /
      (((2 ^ t : ℕ) : ℝ) * (((2 ^ κ : ℕ) : ℝ) + 1) - (j : ℝ))) ≤ binaryNat ((2 ^ κ : ℕ) : ℝ) := by
 set Kr : ℝ := ((2 ^ κ : ℕ) : ℝ); set H := 2 ^ (t - 1)
 have hK2 : (2 : ℝ) ≤ Kr :=
  Nat.ofNat_le_cast.mpr (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hκ))
 have h2t : 2 ^ t = 2 * H := by rw [← pow_succ', show t - 1 + 1 = t by omega]
 have hHK : (H : ℝ) ≤ Kr := Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (by omega))
 have hjl : (j : ℝ) < 2 * (H : ℝ) := by exact_mod_cast h2t ▸ (Finset.mem_Ico.mp hj).2
 have hHp : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr Nat.one_le_two_pow
 have hdp : 0 < ((2 ^ t : ℕ) : ℝ) * (Kr + 1) - (j : ℝ) := by rw [h2t]; push_cast; nlinarith
 set uK := Kr / (2 * Kr + 1); set uj := Kr * (j : ℝ) / (((2 ^ t : ℕ) : ℝ) * (Kr + 1) - (j : ℝ))
 have hum : uj ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by positivity) hdp.le, (div_le_one hdp).mpr (by rw [h2t]; push_cast; nlinarith)⟩
 by_cases hle : j ≤ H
 · have hul : uj ≤ uK := by
    rw [div_le_div_iff₀ hdp (by positivity), h2t]; push_cast
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * Kr * (Kr + 1) by positivity)
     (sub_nonpos.mpr (Nat.cast_le (α := ℝ).mpr hle))]
   have hq := (chordGap_binary_quad (by linarith only [hK2]) hum).2
   have hm := mul_nonpos_of_nonneg_of_nonpos (binarySlope_pos (by linarith only [hK2])).le
    (sub_nonpos.mpr hul)
   have hs : 0 ≤ (uj - uK) ^ 2 / (2 * (Kr + 1) ^ 2) := by positivity
   linarith only [hq, hm, hs]
 · have hjr : (H : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : H + 1 ≤ j)
   have hug : 1 - uK ≤ uj := by
    rw [show 1 - uK = (Kr + 1) / (2 * Kr + 1) by simp only [uK]; field_simp; ring,
     div_le_div_iff₀ (by positivity) hdp, h2t]; push_cast
    linarith [mul_le_mul_of_nonneg_left hjr (show 0 ≤ 2 * Kr ^ 2 + 2 * Kr + 1 by positivity),
     mul_le_mul_of_nonneg_right hHK (show 0 ≤ 2 * Kr + 1 by positivity)]
   have huh : uK < 1 / 2 := (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
   have hu0 : 0 < uK := by positivity
   have htn := chordGap_tangent_le (u₀ := 1 - uK) (show 0 < Kr by positivity)
    ⟨by linarith only [huh], by linarith only [hu0]⟩ hum
   have hsn : 1 / (Kr + (1 - uK)) - Real.log (1 + 1 / Kr) < 0 := by
    have h1 : 1 / (Kr + (1 - uK)) < 2 / (2 * Kr + 1) :=
     (div_lt_div_iff₀ (by linarith) (by positivity)).mpr (by linarith)
    linarith [h1,
     (log_one_add_inv_series_bounds (show 0 < Kr by positivity)).1,
     show 0 < 2 / (3 * (2 * Kr + 1) ^ 3) by positivity]
   have hnp := mul_nonpos_of_nonpos_of_nonneg hsn.le (sub_nonneg.mpr hug)
   exact (lt_of_le_of_lt (by linarith only [htn, hnp])
    (chordGap_symm_lt (by positivity) hu0 huh)).le

/-- Exact first-jump threshold `sigma_*(K)` of the radix-`2` caterpillar envelope `U_2(K; sigma)`
above the binary/ternary ceiling `T(K) = 1 - h_2(K / (2 K + 1))`:
`sigma_*(1) = 4` and `sigma_*(2 ^ kappa) = kappa + 3` for every `kappa >= 1`, i.e.,
`U_2(2 ^ kappa; sigma) <= T(2 ^ kappa)` for `2 <= sigma <= kappa + 2` (with strict inequality for
`sigma < kappa + 3` when `kappa >= 1` and `sigma = 2, 3` equal to `T`), and
`T(2 ^ kappa) < U_2(2 ^ kappa; sigma) <= r_2(2 ^ kappa; sigma)` for every `sigma >= kappa + 3`
(`kappa >= 1`) and every `sigma >= 4` (`kappa = 0`). -/
theorem prefixEnvelope_first_jump_radix_two :
    (∀ σ : ℕ, 2 ≤ σ →
      (binarySupremum 1 < prefixEnvelope 2 1 σ ↔ 4 ≤ σ)) ∧
    (∀ σ : ℕ, 4 ≤ σ → binarySupremum 1 < worstCaseRedundancy 1 0 σ) ∧
    (∀ κ : ℕ, 1 ≤ κ → ∀ σ : ℕ, 2 ≤ σ →
      (binarySupremum (2 ^ κ) < prefixEnvelope 2 (2 ^ κ) σ ↔ κ + 3 ≤ σ)) ∧
    (∀ κ : ℕ, 1 ≤ κ → ∀ σ : ℕ, κ + 3 ≤ σ →
      binarySupremum (2 ^ κ) < worstCaseRedundancy 1 κ σ) := by
 have hei : ∀ K σ, 1 ≤ K → 2 ≤ σ → (binarySupremum K < prefixEnvelope 2 K σ ↔
   ∃ j ∈ Finset.Ico (1 : ℕ) (2 ^ (σ - 1)), binaryNat (K : ℝ) < chordGap (K : ℝ)
    ((K : ℝ) * (j : ℝ) / (((2 ^ (σ - 1) : ℕ) : ℝ) * ((K : ℝ) + 1) - (j : ℝ)))) :=
  fun K σ hK hσ => by
   rw [binarySupremum_eq_binaryNat K hK, prefixEnvelope,
    show prefixTreeDepth 2 σ = σ - 1 by simp [prefixTreeDepth],
    lt_csSup_iff ((Finset.finite_toSet _).image _).bddAbove (Set.Nonempty.image _
     ⟨1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨le_rfl,
      Nat.one_lt_pow (by omega) (by norm_num)⟩)⟩)]
   exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, h⟩ =>
     ⟨j, Finset.mem_coe.mp hj, (div_lt_div_iff_of_pos_right log_two_pos).mp h⟩,
    fun ⟨j, hj, h⟩ => ⟨_, ⟨j, Finset.mem_coe.mpr hj, rfl⟩, div_lt_div_of_pos_right h log_two_pos⟩⟩
 have h1i : ∀ σ, 2 ≤ σ → (binarySupremum 1 < prefixEnvelope 2 1 σ ↔ 4 ≤ σ) := fun σ hσ => by
  rw [show (binarySupremum 1 < prefixEnvelope 2 1 σ) =
   (binarySupremum (1 : ℕ) < prefixEnvelope 2 1 σ) by norm_num, hei 1 σ le_rfl hσ]
  refine ⟨fun ⟨j, hj, hl⟩ => ?_, fun h4 => ?_⟩
  · by_contra h; have := Finset.mem_Ico.mp hj; rcases (by omega : σ = 2 ∨ σ = 3) with rfl | rfl
    · rw [show j = 1 by omega] at hl; unfold binaryNat at hl; norm_num at hl
    · rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
      · linarith [(chordGap_binary_quad (K := 1) (v := 1 / 7) le_rfl ⟨by norm_num, by norm_num⟩).2,
         show binaryNat 1 < chordGap 1 (1 / 7) by convert hl using 2 <;> norm_num,
         mul_neg_of_pos_of_neg (binarySlope_pos (K := 1) le_rfl)
          (by norm_num : (1 / 7 : ℝ) - 1 / (2 * 1 + 1) < 0),
         show (0 : ℝ) ≤ (1 / 7 - 1 / (2 * 1 + 1)) ^ 2 / (2 * (1 + 1) ^ 2) by positivity]
      · unfold binaryNat at hl; norm_num at hl
      · have hl' : binaryNat 1 < chordGap 1 (3 / 5) := by convert hl using 2 <;> norm_num
        have hp := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 11 * 3 ^ 15 < 5 ^ 15)
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow,
         Real.log_pow] at hp
        rw [binaryNat, chordGap, chordGap, show (1 : ℝ) + 3 / 5 = 2 ^ 3 / 5 by norm_num,
         show (1 : ℝ) + 1 / (2 * 1 + 1) = 2 ^ 2 / 3 by norm_num,
         Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
         Real.log_pow, Real.log_pow, Real.log_one, show (1 : ℝ) + 1 = 2 by norm_num] at hl'
        push_cast at hp hl'; linarith
  · have hp : 2 ^ (σ - 1) = 8 * 2 ^ (σ - 4) := by
     rw [show σ - 1 = σ - 4 + 3 by omega, pow_add]; ring
    have := @Nat.one_le_two_pow (σ - 4)
    refine ⟨5 * 2 ^ (σ - 4), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [show ((1 : ℕ) : ℝ) * ((5 * 2 ^ (σ - 4) : ℕ) : ℝ) /
     (((2 ^ (σ - 1) : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) - ((5 * 2 ^ (σ - 4) : ℕ) : ℝ)) = 5 / 11 by
     rw [hp]; push_cast
     rw [show (1 : ℝ) * (5 * 2 ^ (σ - 4)) / (8 * 2 ^ (σ - 4) * (1 + 1) - 5 * 2 ^ (σ - 4)) =
      5 * 2 ^ (σ - 4) / (11 * 2 ^ (σ - 4)) by ring, mul_div_mul_right _ _ (by positivity)]]
    have hg := four_symbol_radix_two_separation.2.1
    rw [binarySupremum_eq_binaryNat 1 le_rfl, Nat.cast_one,
     show Real.log (16 / 11 : ℝ) / Real.log 2 - 5 / 11 = chordGap 1 (5 / 11) / Real.log 2 by
      rw [chordGap, show (1 : ℝ) + 5 / 11 = 16 / 11 by norm_num, Real.log_one, mul_zero,
       sub_zero, show (1 : ℝ) + 1 = 2 by norm_num, sub_div,
        mul_div_cancel_right₀ _ log_two_ne_zero],
     div_lt_div_iff_of_pos_right log_two_pos] at hg
    simpa only [Nat.cast_one] using hg
 have hκi : ∀ κ, 1 ≤ κ → ∀ σ, 2 ≤ σ →
   (binarySupremum (2 ^ κ) < prefixEnvelope 2 (2 ^ κ) σ ↔ κ + 3 ≤ σ) := fun κ hκ σ hσ => by
  rw [hei (2 ^ κ) σ Nat.one_le_two_pow hσ]
  exact ⟨fun ⟨j, hj, hl⟩ => by by_contra h; linarith [q4p hκ (by omega) (by omega) hj],
   fun h => ⟨_, (q4o (t := σ - 1) hκ (by omega)).1, (q4o (t := σ - 1) hκ (by omega)).2⟩⟩
 exact ⟨h1i, fun σ h => ((h1i σ (by omega)).mpr h).trans_le
   (worstCaseRedundancy_exponential_sandwich 1 0 σ le_rfl (by omega)).1,
  hκi, fun κ hκ σ h => ((hκi κ hκ σ (by omega)).mpr h).trans_le
   (worstCaseRedundancy_exponential_sandwich 1 κ σ le_rfl (by omega)).1⟩

/-! ## Section 5: All-`K` Ternary Radix-`2` Exact Supremum and Universal Rigidity -/

private noncomputable abbrev q5S := binarySlope
private noncomputable abbrev q5K := parabCoeff
private noncomputable abbrev q5N := binaryNat
private noncomputable abbrev q5H := spechtNat
private noncomputable abbrev q5I {a : ℝ} (h : 0 < a) := log_one_add_inv_series_bounds h
private noncomputable abbrev q55 {M σ} (π : Fin M → Fin σ) := matchedSource π
private noncomputable abbrev q56 {M σ} (π : Fin M → Fin σ) := boundaryLocalKL π
private noncomputable abbrev q58 {M σ} (π : Fin M → Fin σ) := boundaryPre π
private lemma q5y : 0<q5K 1 := parabCoeff_pos one_pos
private lemma q50 (x : ℝ) : 0≤x^2 := sq_nonneg x
private lemma q51 {a b : ℝ} (h : 0 ≤ a) (g : 0 ≤ b) : 0≤a*b := mul_nonneg h g
private lemma q53 {a b : ℝ} (h : 0 ≤ a) (g : 0 ≤ b) : 0≤a/b := div_nonneg h g
private lemma q54 {a b : ℝ} (h : a * b = 0) : a=0∨b=0 := mul_eq_zero.mp h
private lemma q57 (a b : ℝ) : min a b≤a := min_le_left a b
private lemma q59 (a b : ℝ) : min a b≤b := min_le_right a b
private noncomputable def q5M (x r : ℝ) : ℝ := x*(r-x)/r
private lemma q5X {a b c : ℝ} (h : a ≤ b) (p : 0 ≤ c) : c*a≤c*b := mul_le_mul_of_nonneg_left h p
private lemma q5Y {a b c : ℝ} (h : a ≤ b) (p : 0 ≤ c) : a*c≤b*c := mul_le_mul_of_nonneg_right h p
private lemma q5Z {a b c : ℝ} (h : a < b) (p : 0 < c) : c*a<c*b := mul_lt_mul_of_pos_left h p
private lemma q5J {a b c : ℝ} (h : a ≤ b) (p : 0 ≤ c) : a/c≤b/c := div_le_div_of_nonneg_right h p
private lemma q5V {a b c d : ℝ} (p : 0 < b) (q : 0 < d) (h : a * d ≤ c * b) : a/b≤c/d :=
 (div_le_div_iff₀ p q).mpr h
private lemma q52 {K : ℕ} {a : ℝ} (h : 2 ≤ K) (e : (K : ℝ) = a) : 2≤a :=
 e ▸ Nat.ofNat_le_cast.mpr h
private noncomputable def q5P (c a b d u : ℝ) : ℝ :=
 if u≤a then c*q5M u a else if u≤a+b then c*q5M (u-a) b else c*((u-a-b)*(1-u)/d)
private noncomputable def q5Q (a v : ℝ) : ℝ :=
 q5S a*(min v (1-v)-a/(2*a+1))-(min v (1-v)-a/(2*a+1))^2/(2*(a+1)^2)
private noncomputable def q5R (c q r e f : ℝ) : ℝ := c*(q5M e q+q5M f r)
private noncomputable def q5T (v : ℝ) : ℝ := chordGap 1 (3/5)-q5N 1+(5/8-Real.log 2)*(v-3/5)
private noncomputable def q5U (v : ℝ) : ℝ := min (min (q5Q 1 v) (q5T v)) (q5H 1-q5N 1)
private noncomputable def q5W (z : ℝ) : ℝ := if 1≤8*z∧8*z<2 then q5U (8*z-1) else q5H 1-q5N 1
private def q5u (A : Bool) (q e f : ℝ) : ℝ := if A then q-e+f else 1-q+e-f
private def q5s (A : Bool) (a q e : ℝ) : ℝ := if A then (a+1)*q-e else a*q+e
private def q5A (A : Bool) (a r f : ℝ) : ℝ := if A then a*r+f else (a+1)*r-f
private def q5B (A : Bool) (a r : ℝ) : ℝ := if A then a*r else (a+1)*r
private def q5O (q r e f u : ℝ) : Prop := 0≤u∧u<19/30∧0≤4*(q5Q 1 u-q5R (q5K 1) q r e f)+q5S 1/3 ∧
  0≤4*(q5T u-q5R (q5K 1) q r e f)+5*(q5H 1-q5N 1)

private lemma q5a {x r b : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (h : 4 * x ≤ (4 - b) * r) :
    b*x≤4*q5M x r := by rw [q5M, ← mul_div_assoc, le_div_iff₀ hr]; nlinarith

private lemma q5b {a x : ℝ} (h : 0 < 2 * a + 1) :
 min x (1-x)-a/(2*a+1)≤1/(2*(2*a+1)) := by
 have:(1:ℝ)/2-a/(2*a+1)=1/(2*(2*a+1)):=by field_simp;ring
 linarith [q57 x (1-x),q59 x (1-x)]

private lemma q5c {c a b d v : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
 (hs : a + b + d = 1) (v0 : 0 ≤ v) (v1 : v ≤ 1) :
 0≤q5P c a b d v∧(v≤a→a*q5P c a b d v=c*v*(a-v))∧(a≤v→v≤a+b→q5P c a b d v=c*((v-a)*(a+b-v)/b)) ∧
 (a+b≤v→d*q5P c a b d v=c*(v-a-b)*(1-v))∧(v≤a+b→c*v*(a-v)≤q5P c a b d v) := by
 have h0:0≤q5P c a b d v:=by
  unfold q5P;split_ifs
  · exact q51 hc.le (q53 (q51 v0 (by linarith)) ha.le)
  · exact q51 hc.le (q53 (q51 (by linarith) (by linarith)) hb.le)
  · exact q51 hc.le (q53 (q51 (by linarith) (by linarith)) hd.le)
 refine ⟨h0,fun h=>?_,fun h1 h2=>?_,fun h=>?_,fun _=>?_⟩<;>unfold q5P q5M
 · rw [if_pos h];field_simp
 · rcases eq_or_lt_of_le h1 with rfl|h; · simp
   rw [if_neg h.not_ge,if_pos h2];ring
 · rcases eq_or_lt_of_le h with rfl|h'; · rw [if_neg (by linarith),if_pos le_rfl];simp
   rw [if_neg (by linarith),if_neg h'.not_ge];field_simp
 · by_cases h:v≤a;swap
   · exact (mul_nonpos_of_nonneg_of_nonpos (q51 hc.le v0) (by linarith)).trans h0
   rw [if_pos h,← mul_div_assoc,le_div_iff₀ ha];nlinarith [q51 (q51 hc.le v0) (sub_nonneg.mpr h)]

private lemma q5d {t : ℝ} (ht : 0 ≤ t) : Real.log (1+t)≤t-3*t^2/(6+4*t) := by
 rcases eq_or_lt_of_le ht with rfl|hp; · simp
 set g:ℝ→ℝ:=fun x=>x-3*x^2/(6+4*x)-Real.log (1+x)
 have hd:∀ x ∈ Set.Icc 0 t,HasDerivAt g (4*x^3/((6+4*x)^2*(1+x))) x:=by
  intro x h;have h6:6+4*x≠0:=by linarith [h.1]
  have h1:1+x≠0:=by linarith [h.1]
  have hn:=((hasDerivAt_pow 2 x).const_mul 3).congr_deriv (by ring:3*(2*x^1)=6*x)
  have h4:=(((hasDerivAt_id' x).const_mul 4).const_add 6).congr_deriv (by ring:4*1=(4:ℝ))
  refine (((hasDerivAt_id' x).sub (hn.div h4 h6)).sub
   (by simpa using ((hasDerivAt_id' x).const_add 1).log h1)).congr_deriv ?_
  have s6:=pow_ne_zero 2 h6;rw [eq_div_iff (mul_ne_zero s6 h1)]
  linear_combination -(1+x)*div_mul_cancel₀ (6*x*(6+4*x)-3*x^2*4) s6 -
   (6+4*x)^2*inv_mul_cancel₀ h1
 obtain ⟨ξ,hξ,mv⟩:=exists_hasDerivAt_eq_slope g _ hp
  (fun x h=>(hd x h).continuousAt.continuousWithinAt) fun x h=>hd x ⟨h.1.le,h.2.le⟩
 have h0:0≤(g t-g 0)/(t-0):=by rw [← mv];have:=hξ.1;positivity
 simp only [g,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
  add_zero,zero_div,Real.log_one,le_div_iff₀ hp] at h0;linarith

private lemma q5e :
 (6931/10000 : ℝ)<Real.log 2∧Real.log 2<1733/2500∧q5H 1-q5N 1<303/100000 ∧
 chordGap 1 (3/5)-q5N 1 < -251/100000∧(7/125 : ℝ)<q5N 1 ∧
 (71/1250 : ℝ)<q5S 1∧q5S 1<569/10000∧(1931/10000 : ℝ)<q5K 1 ∧
 3393/1000*q5S 1<q5K 1∧2196/1000*q5S 1<1/8 := by
 have h9:=q5I (a:=9) (by norm_num);have hc:=q5I (a:=25/2) (by norm_num)
 have h8:=q5I (a:=8) (by norm_num);have h5:=(q5I (a:=5) (by norm_num)).2
 have hs:=(q5I (a:=5337/10) (by norm_num)).2;norm_num at h9 hc h8 h5 hs
 have e4:Real.log (4/3)=2*Real.log (10/9)+Real.log (27/25):=by
  rw [(by norm_num:(4/3:ℝ)=(10/9)^2*(27/25)),
   Real.log_mul (by norm_num) (by norm_num),Real.log_pow];push_cast;ring
 have e2:Real.log 2=2*Real.log (4/3)+Real.log (9/8):=by
  rw [(by norm_num:(2:ℝ)=(4/3)^2*(9/8)),
   Real.log_mul (by norm_num) (by norm_num),Real.log_pow];push_cast;ring
 have nl:=Real.log_lt_log (inv_pos.mpr log_two_pos)
  ((inv_lt_iff_one_lt_mul₀ log_two_pos).mpr (show 1<(6/5)^2*(5347/5337)*_ by linarith))
 rw [Real.log_inv,Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at nl;norm_num at nl
 have ec:Real.log (8/5)=Real.log (4/3)+Real.log (6/5):=by
  rw [← Real.log_mul (by norm_num) (by norm_num)];norm_num
 unfold q5H spechtNat q5N binaryNat chordGap q5S binarySlope q5K parabCoeff
 norm_num [Real.log_one,ec];refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>linarith

private lemma q5f {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
 chordGap a (a/(2*a+1)+d)-q5N a=q5S a*d +
 (Real.log (1+d/(2*a*(a+1)/(2*a+1)))-d/(2*a*(a+1)/(2*a+1))) := by
 set r:=2*a*(a+1)/(2*a+1);have rp:0<r:=by positivity
 have he:a+a/(2*a+1)=r:=by dsimp [r];field_simp;ring
 unfold q5N binaryNat chordGap q5S binarySlope
 rw [he,← (by rw [← he];field_simp;ring:(a+(a/(2*a+1)+d))/r=1+d/r),
  Real.log_div (by linarith) rp.ne',log_one_add_inv_eq ha];dsimp [r];field_simp;ring

private lemma q5h {K : ℕ} {a : ℝ} (hK : 1 ≤ K) (he : (K : ℝ) = a) :
 q5H a-q5N a<q5S a/(5*(2*a+1))∧9/8*(2*a+1)*q5S a<q5K a∧(2≤K→6/5*(2*a+1)*q5S a<q5K a) ∧
 4*chordGap a ((10*a+9)/(10*(2*a+1)))+5*q5H a<9*q5N a∧(2≤K→15*(q5H a-q5N a)<q5H a-q5H (a+1)) ∧
 2*a*q5S a<1/(2*(a+1)^2)∧(2≤K→27/4*a*q5S a<5/(3*(a+1)^2)) := by
 have h1:1≤a:=he▸Nat.one_le_cast.mpr hK;have ap:0<a:=by positivity
 set D:=2*a+1;have De:D=2*a+1:=rfl;have Dp:0<D:=by positivity
 have mp:=binarySlope_pos h1;obtain ⟨_,md,hi⟩:=binarySlope_bounds h1
 have gp:q5H a-q5N a<q5S a/(5*D):=by
  set d:=spechtOptU a-a/D;set r:=2*a*(a+1)/D;have rp:0<r:=by positivity
  have l0:=lt_trans (lt_add_of_pos_right _ (by positivity)) (q5I ap).1
  have lp:0<Real.log (1+1/a):=lt_trans (by positivity) l0;have u2:spechtOptU a<1/2:=by
   unfold spechtOptU;linarith [(div_lt_iff₀ lp).mpr
    (show 1<(a+1/2)*Real.log (1+1/a) by linarith [(div_lt_iff₀ Dp).mp l0])]
  have dp:0<d:=by
   have rl:r<1/Real.log (1+1/a):=(lt_div_iff₀ lp).mpr ((lt_div_iff₀' rp).mp
    (by rw [show 1/r=D/(2*a*(a+1)) by dsimp [r];field_simp]
        unfold binarySlope at mp;linarith))
   have er:a+a/D=r:=by dsimp [r,D];field_simp;ring
   dsimp [d];unfold spechtOptU;linarith
  have id:=q5f ap dp.le;rw [show a/D+d=spechtOptU a by ring,chordGap_spechtOptU ap] at id
  have t0:0≤d/r:=by positivity
  have ku:0<a+spechtOptU a:=by linarith [div_pos ap Dp,dp]
  have q1:2*d^2/D^2≤(d/r)^2/(2*(1+d/r)):=by
   have er:r+d=a+spechtOptU a:=by dsimp [r,d,D];field_simp;ring
   have c1:r<D/2:=by dsimp [r];field_simp;nlinarith only [h1,De]
   have:=mul_lt_mul'' c1 (by linarith:a+spechtOptU a<D/2) rp.le ku.le
   rw [show 1+d/r=(a+spechtOptU a)/r by rw [← er];field_simp];field_simp;nlinarith only [q50 d,this]
  have q2:(d/r)^2/(2*(1+d/r))≤3*(d/r)^2/(6+4*(d/r)) :=
   q5V (by positivity) (by positivity) (by nlinarith only [t0,q50 (d/r)])
  have op:q5S a*d-2*d^2/D^2≤D^2*q5S a^2/8:=by field_simp;nlinarith only [q50 (4*d-D^2*q5S a)]
  have mb:D^2*q5S a/8<1/(5*D) :=
   (div_lt_div_of_pos_right (q5Z md (by positivity)) (by norm_num)).trans_le
    (by field_simp;nlinarith only [q5X (by nlinarith only [h1] :
     5*(8*a^2+8*a+3)≤48*a*(a+1)) (by positivity:0≤D^3)])
  have mr:=mul_lt_mul_of_pos_right mb mp;rw [one_div_mul_eq_div] at mr
  change _=q5S a*d+(Real.log (1+d/r)-d/r) at id;linarith [id,q5d t0,q1,q2,op,mr]
 have c6:2≤K→6/5*D*q5S a<q5K a:=fun h2 =>
  (q5Z md (by positivity)).trans (lt_of_le_of_lt (by
   have a2:=q52 h2 he;rw [← mul_div_assoc];exact q5V (by positivity) (by positivity)
    (by nlinarith only [q5X (by nlinarith only [a2] :
     108*(8*a^2+8*a+3)≤930*a*(a+1)) (by positivity:0≤D^3)]))
   (parabCoeff_gt h1))
 refine ⟨gp,?_,c6,?_,fun h2=>?_,(q5Z hi (by positivity)).trans_le
  (by field_simp;nlinarith only [h1,De,q50 (a-1),q50 a]),fun h2 =>
  (q5Z hi (by positivity)).trans_le
   (by have a2:=q52 h2 he;field_simp;nlinarith only [a2,De,q50 (a-2),q50 a])⟩
 · rcases eq_or_ne K 1 with rfl|ne; · subst he;norm_num [D];linarith [q5e.2.2.2.2.2.2]
   exact lt_trans (by nlinarith only [mul_pos Dp mp]) (c6 (by omega))
 · rcases eq_or_ne K 1 with rfl|ne
   · subst he;have ht:=chordGap_tangent_le (a:=1) one_pos (u₀:=3/5)
      ⟨by norm_num,by norm_num⟩ (u:=19/30) ⟨by norm_num,by norm_num⟩
     norm_num [D] at ht ⊢;linarith [q5e.1,q5e.2.2.1,q5e.2.2.2.1]
   · have a2:2≤a:=q52 (by omega:2≤K) he
     set d:=9/(10*D);set r:=2*a*(a+1)/D;have id:=q5f ap (d:=d) (by positivity)
     rw [show a/D+d=(10*a+9)/(10*D) by dsimp [d];field_simp] at id
     have pd:Real.log (1+d/r)≤d/r-3*(d/r)^2/(6+4*(d/r)) :=
      q5d (by positivity)
     have hn:23/5*q5S a/D≤4*(3*(d/r)^2/(6+4*(d/r))) :=
      (q5J (q5X md.le (by norm_num)) Dp.le).trans (by
       set u:=a*(a+1);have hu:6≤u:=by nlinarith only [a2]
       rw [show 23/5*((8*a^2+8*a+3)/(6*a*(a+1)*D^3))/D =
        23*(8*u+3)/(30*u*(4*u+1)^2) by dsimp [u,D];field_simp;ring,
        show 4*(3*(d/r)^2/(6+4*(d/r)))=81/(20*u*(10*u+3)) by
         dsimp [d,r,u,D];field_simp;ring]
       exact q5V (by positivity) (by positivity) (by
         nlinarith only [hu,q50 (u-6),q50 u]))
     have e1:4*(q5S a*d)+5*(q5S a/(5*D))=23/5*q5S a/D:=by dsimp [d];field_simp;ring
     change chordGap a _-q5N a=q5S a*d+(Real.log (1+d/r)-d/r) at id;linarith
 · rcases eq_or_ne K 2 with rfl|ne
   · subst he;norm_num [D] at gp md ⊢
     have h5:=(q5I (a:=5) (by norm_num)).1;have h2':=(q5I (a:=2) (by norm_num)).2
     have h3:=q5I (a:=3) (by norm_num);have h6:=(q5I (a:=629/100) (by norm_num)).2
     norm_num at h5 h2' h3 h6;have b2:201/10000<q5N 2:=by
      unfold q5N binaryNat chordGap;norm_num
      rw [(by norm_num:(12/5:ℝ)=2*(6/5)),Real.log_mul (by norm_num) (by norm_num),
       (by norm_num:(3:ℝ)=2*(3/2)),Real.log_mul (by norm_num) (by norm_num)];linarith
     have u3:q5H 3<11/1000:=by
      unfold q5H spechtNat;norm_num
      have:=Real.log_lt_log (inv_pos.mpr (by linarith:0<3*Real.log (4/3)))
       ((inv_lt_iff_one_lt_mul₀ (by linarith)).mpr (show 1<729/629*_ by linarith))
      rw [Real.log_inv] at this;linarith
     linarith [binaryNat_lt_spechtNat (K:=2) (by norm_num)]
   · have a3:3≤a:=he▸Nat.ofNat_le_cast.mpr (by omega)
     have c2:5/D^4≤1/(2*(a+2)^2*(2*a+3)) :=
      q5V (by positivity) (by positivity) (by
        nlinarith only [a3,De,q50 (a-3),q50 a])
     linarith [gp.trans (div_lt_div_of_pos_right hi (by positivity)),spechtNat_step_drop h1,
      show 15*(5/(3*D^3)/(5*D))=5/D^4 by field_simp;ring]

private lemma q5i {a : ℝ} (h1 : 1 ≤ a) (v : ℝ) :
 q5Q a v≤q5S a*(v-a/(2*a+1))-(v-a/(2*a+1))^2/(3*(a+1)^2) ∧
 q5Q 1 v≤q5S 1*(v-1/3)-q5S 1/2*max 0 (v-1/2)-(v-1/3)^2/8 := by
 refine ⟨?_,?_⟩<;>unfold q5Q
 · by_cases hv:v≤1/2
   · rw [min_eq_left (by linarith)]
     linarith [show (v-a/(2*a+1))^2/(3*(a+1)^2)≤(v-a/(2*a+1))^2/(2*(a+1)^2) by gcongr;norm_num]
   · rw [min_eq_right (by linarith)];set t:=v-1/2;set s:=1/(2*(2*a+1))
     have ht:0<t:=by dsimp [t];linarith
     have q1:(s+t)^2/(3*(a+1)^2)-(s-t)^2/(2*(a+1)^2)≤2/(3*(2*a+1)*(a+1)^2)*t:=by
      dsimp [s];field_simp;nlinarith only [q50 (t-1/(2*(2*a+1)))]
     have q2:2/(3*(2*a+1)*(a+1)^2)<2*(4/(3*(2*a+1)^3)):=by
      field_simp;nlinarith [show 0<2*a+1 by positivity]
     have q3:=mul_lt_mul_of_pos_right (q2.trans (q5Z (binarySlope_bounds h1).1 two_pos)) ht
     rw [show v-a/(2*a+1)=s+t by dsimp [s,t];field_simp;ring,
      show 1-v-a/(2*a+1)=s-t by dsimp [s,t];field_simp;ring];linarith
 · norm_num;by_cases hv:v≤1/2
   · rw [min_eq_left (by linarith),max_eq_left (by linarith)];linarith
   · rw [min_eq_right (by linarith),max_eq_right (by linarith)];nlinarith [q5e.2.2.2.2.2.1]

private lemma q5j (f : Fin 3 → ℕ) :
 cumFreq f 0=0∧cumFreq f 1=f 0∧cumFreq f 2=f 0+f 1 := by
 refine ⟨by simp [cumFreq],?_,?_⟩<;>unfold cumFreq
 · rw [show Finset.univ.filter (· < (1:Fin 3)) = {0} by ext t;fin_cases t<;>simp];simp
 · rw [show Finset.univ.filter (· < (2:Fin 3)) = {0,1} by ext t;fin_cases t<;>simp];simp

private lemma q5k {r c f M : ℕ} (hM : (0 : ℝ) < M) :
 (min (r-c) f : ℕ)/(M : ℝ)=min (max 0 ((r : ℝ)/M-c/M)) (f/M) := by
 rw [show (0:ℝ)=0/M by simp,← sub_div,max_div_div_right hM.le,min_div_div_right hM.le]
 congr 1;push_cast;by_cases h:c≤r
 · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
 · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,
    max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge h)))]

private lemma q5l {M K : ℕ} {f : Fin 3 → ℕ} {π : Fin M → Fin 3} (hK : 1 ≤ K) (hM : 0 < M)
 (hc : IsContiguousRansSpread f π) {y : ℕ} (hy : y / M = K) :
 Real.log 2*q56 π (q55 π) y-q5N K≤q5Q K ((y % M : ℕ)/(M : ℝ)) -
 q5P (q5K K) (q55 π 0) (q55 π 1) (q55 π 2) ((y % M : ℕ)/(M : ℝ)) ∧
 Real.log 2*q56 π (q55 π) y-q5N K≤q5H K-q5N K -
 q5P (q5K K) (q55 π 0) (q55 π 1) (q55 π 2) ((y % M : ℕ)/(M : ℝ)) ∧
 (K=1→Real.log 2*q56 π (q55 π) y-q5N K≤q5T ((y % M : ℕ)/(M : ℝ)) -
 q5P (q5K K) (q55 π 0) (q55 π 1) (q55 π 2) ((y % M : ℕ)/(M :
 ℝ))) := by
 set p:=q55 π;set r:=y % M;set u:ℝ:=(r:ℝ)/M
 have h1:(1:ℝ)≤K:=Nat.one_le_cast.mpr hK;have kp:(0:ℝ)<K:=by positivity
 have mr:(0:ℝ)<M:=Nat.cast_pos.mpr hM
 have fp (s):0<spreadFreq π s:=(contiguous_freq hc s).symm▸hc.1 s
 have rs:=boundaryLocalKL_residual_identity π hM fp
  ((Nat.le_mul_of_pos_left M hK).trans (hy▸Nat.div_mul_le_self y M));rw [hy] at rs
 have pe (s):p s=f s/M:=by simp [p,matchedSource,contiguous_freq hc s]
 have pp (s):0<p s:=(pe s).symm▸div_pos (Nat.cast_pos.mpr (hc.1 s)) mr;have ps:p 0+p 1+p 2=1:=by
  have:=hc.2.1;rw [Fin.sum_univ_three] at this
  rw [pe 0,pe 1,pe 2,← add_div,← add_div,div_eq_one_iff_eq mr.ne'];exact_mod_cast this
 have u0:0≤u:=by positivity
 have u1:u<1:=(div_lt_one mr).mpr (Nat.cast_lt.mpr (Nat.mod_lt y hM))
 have ns (s):(spreadPrefixCount π s r:ℝ)/spreadFreq π s ∈ Set.Icc 0 1 :=
  ⟨by positivity,(div_le_one (Nat.cast_pos.mpr (fp s))).mpr
   (Nat.cast_le.mpr (spreadPrefixCount_le_freq π s r))⟩
 have tm (s):q5K K*q5M (min (max 0 (u-cumFreq f s/M)) (p s)) (p s) ≤
     p s*chordGap K (spreadPrefixCount π s r/spreadFreq π s):=(le_of_eq (by
  have h':((spreadPrefixCount π s r:ℕ):ℝ)/spreadFreq π s=min (max 0 (u-cumFreq f s/M)) (p s)/p s:=by
   rw [contiguous_prefixCount hc s r,contiguous_freq hc s,
    ← div_div_div_cancel_right₀ mr.ne',q5k mr,← pe s]
  rw [h',q5M];field_simp [(pp s).ne'])).trans
  (q5X (chordGap_ge_parab kp (ns s)) (pp s).le)
 have nn (s):0≤p s*chordGap K (spreadPrefixCount π s r/spreadFreq π s) :=
  q51 (pp s).le (chordGap_nonneg kp (ns s))
 have cf:=q5j f;have pl:q5P (q5K K) (p 0) (p 1) (p 2) u ≤
     ∑ s,p s*chordGap K (spreadPrefixCount π s r/spreadFreq π s):=by
  rw [Fin.sum_univ_three];unfold q5P;split_ifs with c1 c2
  · have t:=tm 0;simp only [cf.1,Nat.cast_zero,zero_div,sub_zero,max_eq_right u0,
     min_eq_left c1] at t;linarith [nn 1,nn 2]
  · have t:=tm 1;simp only [cf.2.1,← pe 0,max_eq_right (by linarith:0≤u-p 0),
     min_eq_left (by linarith:u-p 0≤p 1)] at t;linarith [nn 0,nn 2]
  · have t:=tm 2;simp only [cf.2.2,Nat.cast_add,add_div,← pe 0,← pe 1,
     max_eq_right (by linarith:0≤u-(p 0+p 1)),min_eq_left (by linarith:u-(p 0+p 1)≤p 2)] at t
    rw [q5M,show u-(p 0+p 1)=u-p 0-p 1 by ring,
     show p 2-(u-p 0-p 1)=1-u by linarith] at t;linarith [nn 0,nn 1]
 have cw:chordGap K u≤chordGap K (min u (1-u)):=by
  by_cases h:u≤1/2; · rw [min_eq_left (by linarith)]
  rw [min_eq_right (by linarith)]
  simpa using (chordGap_symm_lt kp (sub_pos.mpr u1) (by linarith)).le
 refine ⟨by unfold q5Q;linarith [(chordGap_binary_quad h1
   ⟨le_min u0 (sub_nonneg.mpr u1.le),(q57 _ _).trans u1.le⟩).2],
  by linarith [chordGap_le_spechtNat kp ⟨u0,u1.le⟩],fun e1=>?_⟩
 subst e1;push_cast at rs pl ⊢;unfold q5T
 have ht:=chordGap_tangent_le one_pos (u₀:=3/5) ⟨by norm_num,by norm_num⟩ ⟨u0,u1.le⟩
 norm_num at ht;linarith

private lemma q5m {K : ℕ} {a : ℝ} (hK : 1 ≤ K) (ha : (K : ℝ) = a) {q r u e f : ℝ}
 (hq : 0 < q) (hr : 0 < r) (he : 0 ≤ e) (hf : 0 ≤ f) (ef : e * f = 0)
 (eq : e ≤ q) (fh : 2 * f ≤ r) (u1 : u < 1) (ue : u = q - e + f ∨ u = 1 - q + e - f)
 (br : 0 ≤ 4 * (q5S a * (min u (1 - u) - a / (2 * a + 1)) - q5R (q5K a) q r e f) +
 q5S a / (2 * a + 1)) : 4*q5R (q5K a) q r e f≤3*q5S a/(2*a+1) ∧
 (4*a-1)/(4*(2*a+1))≤min u (1-u)∧f<4/(3*(2*a+1)^2)∧2*e≤q ∧
 (2*e+2*f)*q5K a≤4*q5R (q5K a) q r e f∧e<4/(3*(2*a+1)^2)∧(2≤K→e<1/20∧f<1/20) ∧
 (K=1→e+f<37/250∧(1/2<q→f=0→e<99/1000)) := by
 have h1:1≤a:=ha▸Nat.one_le_cast.mpr hK;have cb:=q5h hK ha
 set d:=2*a+1;set m:=q5S a;set c:=q5K a;set p0:=q5R c q r e f
 have de:d=2*a+1:=rfl;have dp:0<d:=by positivity
 have mp:0<m:=binarySlope_pos h1;have cp:0<c:=parabCoeff_pos (by positivity)
 have p1:0≤q5M e q:=by rw [q5M];exact q53 (q51 he (by linarith)) hq.le
 have f2:=q5a hf hr (b:=2) (by linarith);have p2:0≤q5M f r:=by linarith
 have hi:4*p0≤3*m/d:=by linarith [q5X (q5b dp (x:=u)) mp.le,
   show 4*(m*(1/(2*d)))+m/d=3*m/d by ring_nf]
 have wl:(4*a-1)/(4*d)≤min u (1-u):=by
  have:0≤m*(4*(min u (1-u)-a/d)+1/d):=by
   unfold p0 q5R at br;linarith [q51 cp.le (add_nonneg p1 p2),show m/d=m*(1/d) by ring]
  linarith [nonneg_of_mul_nonneg_right this mp,show 4*((4*a-1)/(4*d)-a/d)+1/d=0 by field_simp;ring]
 have ub {x k:ℝ} (hx:0≤x) (kc:k*d*m<c) (xl:2*x*c≤4*p0) :
     2*k*d^2*x<3:=by
  rcases eq_or_lt_of_le hx with rfl|xp; · norm_num
  have:=(lt_div_iff₀ dp).mp ((q5Z kc (by positivity)).trans_le (xl.trans hi))
  exact lt_of_mul_lt_mul_right (by nlinarith only [this,dp]) mp.le
 have bd {x} (hx:0≤x) (xl:2*x*c≤4*p0):x<4/(3*d^2) :=
  (lt_div_iff₀ (by positivity)).mpr (by linarith [ub hx cb.2.1 xl])
 have eh:2*e≤q:=by
  rcases eq_or_lt_of_le he with rfl|ep; · linarith
  by_contra hg;have fz:=(q54 ef).resolve_left ep.ne'
  have qp:0<q-e:=lt_of_le_of_ne (by linarith) fun _=>by
   rcases ue with h|h<;>rw [h,show q=e by linarith,fz] at wl u1
   · norm_num at wl;linarith [div_pos (by linarith:0<4*a-1) (by positivity:0<4*d)]
   · linarith
  have c1:2*(q-e)<4*q5M e q:=by rw [q5M,← mul_div_assoc,lt_div_iff₀ hq];nlinarith
  have c2:min u (1-u)≤q-e:=by
   rcases ue with h|h<;>rw [h,fz]; · simp
   exact (q59 _ _).trans (by linarith)
  have c3:4/(3*d^2)<(4*a-1)/(4*d):=by field_simp;nlinarith only [h1,de]
  linarith [bd qp.le (by dsimp [p0,q5R];nlinarith only [c1,p2,cp])]
 have pl:(2*e+2*f)*c≤4*p0:=by dsimp [p0,q5R];nlinarith only [q5a he hq (b:=2) (by linarith),f2,cp]
 refine ⟨hi,wl,bd hf (by dsimp [p0,q5R];nlinarith only [f2,p1,cp]),eh,pl,
  bd he (by nlinarith only [pl,hf,cp]),fun h2=>?_,fun hk=>?_⟩
 · have a2:=q52 h2 ha;have c6:=cb.2.2.1 h2
   exact ⟨by nlinarith only [ub he c6 (by nlinarith only [pl,hf,cp]),he,a2,de],
    by nlinarith only [ub hf c6 (by nlinarith only [pl,he,cp]),hf,a2,de]⟩
 · subst hk;subst ha;norm_num [m,c,d] at hi pl mp cp
   have pc {x} (hx:0<x) (xl:x*q5K 1≤4*p0):3393/1000*x<1:=by
    nlinarith only [q5Z q5e.2.2.2.2.2.2.2.2.1 hx,xl,hi,mp]
   refine ⟨by rcases eq_or_lt_of_le (add_nonneg he hf) with h|h; · linarith
              linarith [pc (by linarith:0<2*(e+f)) (by linarith)],fun q2 fz=>?_⟩
   rcases eq_or_lt_of_le he with rfl|ep; · norm_num
   have p' {b} (hb:0<b) (h4:4*e≤(4-b)*q):3393/1000*(b*e)<1 :=
    pc (mul_pos hb ep) (by
     norm_num [p0,q5R,c];rw [fz,show q5M 0 r=0 by simp [q5M],add_zero]
     linarith [q5X (q5a he hq h4) cp.le,show q5K 1*(b*e)=b*e*q5K 1 by ring,
      show q5K 1*(4*q5M e q)=4*(q5K 1*q5M e q) by ring])
   have:=p' (b:=2) two_pos (by linarith);have:=p' (b:=8/3) (by norm_num) (by linarith)
   linarith [p' (b:=3) (by norm_num) (by linarith)]

private lemma q5n {K : ℕ} {a : ℝ} (h2 : 2 ≤ K) (ha : (K : ℝ) = a) (A : Bool) {q rA rB e f : ℝ}
 (hq : 0 < q) (hA : 0 < rA) (hB : 0 < rB) (hs : q + rA + rB = 1) (he : 0 ≤ e) (hf : 0 ≤ f)
 (ef : e * f = 0) (eq : e ≤ q) (fh : 2 * f ≤ rA) (u1 : q5u A q e f < 1)
 (br : 0 ≤ 4 * (q5S a * (min (q5u A q e f) (1 - q5u A q e f) - a / (2 * a + 1)) -
 q5R (q5K a) q rA e f) + q5S a / (2 * a + 1)) (hv : a ≤ 2 * q5s A a q e ∧ 2 * q5s A a q e < a + 1)
 (hz : 4 * min (q5A A a rA f) (q5B A a rB) < a ∧ a ≤ 4 * max (q5A A a rA f) (q5B A a rB) ∧
 4 * max (q5A A a rA f) (q5B A a rB) < a + 1 ∧
 ((if q5A A a rA f ≤ q5B A a rB then rA else rB) < 1 / 8 ∨
 8 * min (q5A A a rA f) (q5B A a rB) < a + 1)) :
 4*(q5S a*(min (q5u A q e f) (1-q5u A q e f)-a/(2*a+1))-q5R (q5K a) q rA e f) +
 5*(q*q5S a*(min (2*q5s A a q e-a) (1-(2*q5s A a q e-a))-a/(2*a+1)) +
 (if q5A A a rA f≤q5B A a rB then rB else rA)*q5S a*(min (4*max (q5A A a rA f) (q5B A a rB)-a)
 (1-(4*max (q5A A a rA f) (q5B A a rB)-a))-a/(2*a+1)) +
 (if q5A A a rA f≤q5B A a rB then rA else rB)*(q5S a/(5*(2*a+1))))<0 := by
 have hK:1≤K:=by omega
 have b1:=q5m hK ha hq hA he hf ef eq fh u1 (by cases A<;>simp [q5u]) br
 have a2:=q52 h2 ha;set d:=2*a+1;have de:d=2*a+1:=rfl;have dp:0<d:=by positivity
 set pm:=if q5A A a rA f≤q5B A a rB then rB else rA
 set pn:=if q5A A a rA f≤q5B A a rB then rA else rB
 set g:ℝ→ℝ:=fun x=>d*(min x (1-x)-a/d);set u:=q5u A q e f
 set s:=2*q5s A a q e-a;set t:=4*max (q5A A a rA f) (q5B A a rB)-a
 obtain ⟨ms,mp',np⟩ : q+pm+pn=1∧0<pm∧0<pn:=by
  dsimp [pm,pn];split_ifs<;>exact ⟨by linarith,by assumption,by assumption⟩
 have gl (x):g x≤d*x-a:=by dsimp [g];linarith [q5X (q57 x (1-x)) dp.le,mul_div_cancel₀ a dp.ne']
 have gr (x):g x≤a+1-d*x:=by dsimp [g];linarith [q5X (q59 x (1-x)) dp.le,mul_div_cancel₀ a dp.ne']
 have gh (x):g x≤1/2:=by linarith [gl x,gr x]
 suffices hl:4*g u+5*q*g s+5*pm*g t+pn<12*d*(e+f) by
  have mp:=binarySlope_pos (by linarith:1≤a)
  have c':6*q5S a<q5K a:=by nlinarith only [(q5h hK ha).2.2.1 h2,a2,mp]
  have hp:=(show 12*q5S a*(e+f)≤(2*e+2*f)*q5K a by
   linarith only [q5Y c'.le (add_nonneg he hf)]).trans b1.2.2.2.2.1
  have h1:=q5Z hl (div_pos mp dp);have e1:q5S a/d*(4*g u+5*q*g s+5*pm*g t+pn) =
   4*(q5S a*(min u (1-u)-a/d))+5*(q*q5S a*(min s (1-s)-a/d) +
   pm*q5S a*(min t (1-t)-a/d)+pn*(q5S a/(5*d))):=by dsimp [g];field_simp;ring
  have e2:q5S a/d*(12*d*(e+f))=12*q5S a*(e+f):=by field_simp
  linarith
 have m1:t<1:=by linarith only [hz.2.2.1]
 cases A
 · have fd:=b1.2.2.1;have f2:=(b1.2.2.2.2.2.2.1 h2).2
   have zl:4*(a+1)*pm-4*f≤t+a:=by
    change _≤4*max _ _-a+a;simp only [pm,q5A,q5B,Bool.false_eq_true,↓reduceIte]
    split_ifs with c<;>[rw [max_eq_right c];rw [max_eq_left (le_of_not_ge c)]]<;>linarith
   have pb:8*(a+1)*pn<a+1+8*f:=by
    simp only [pn,q5A,q5B,Bool.false_eq_true,↓reduceIte] at hz ⊢
    rcases hz.2.2.2 with h|h; · nlinarith only [h,a2,hf]
    split_ifs with c<;>[linarith [min_eq_left c];linarith [min_eq_right (le_of_not_ge c)]]
   simp only [q5s,Bool.false_eq_true,↓reduceIte] at hv;set x:=d*q-(a+1);have xq:d*q=a+1+x:=by ring
   have hu:g u≤-x+d*(e-f):=(gl u).trans (by dsimp [u,q5u,x];linarith)
   have gm:g t≤d*((a+1)*(1-4*pm)+4*f)-a :=
    (gr t).trans (by nlinarith only [zl,a2,de])
   have cs:d*(pm+pn)=a-x:=by linear_combination d*ms-xq
   have ve:s=2*(a*q+e)-a:=rfl;by_cases hx:0≤x
   · have hs':5*q*g s≤5*q-5*a*x-5*d*e:=by
      have c1:g s≤1-2*a*x-2*d*e:=(gr s).trans (by rw [ve];linarith only [xq,de])
      linarith [q5X c1 (by positivity:0≤5*q),q5Y (by nlinarith only [hx,xq,a2,de] :
       1/2≤q) (by positivity:0≤10*a*x+10*d*e)]
     by_cases x3:3/8≤x; · nlinarith only [hu,hs',gh t,ms,mp',np,xq,x3,a2,de,he,hf]
     by_cases k4:4≤K
     · nlinarith only [(ha▸Nat.ofNat_le_cast.mpr k4:4≤a),de,x3,pb,zl,m1,cs,f2]
     · have hm:=q5X gm (by positivity:0≤5*pm)
       rcases (by omega:K=2∨K=3) with rfl|rfl<;>subst ha <;>
        (norm_num [d] at hu hs' hm xq pb fd ⊢;nlinarith only [hu,hs',hm,ms,mp',np,xq,hx,
         x3,pb,fd,he,hf,q50 (pm-1/5)])
   · have hs':5*q*g s≤4*x+6*d*e:=by
      have c1:g s≤2*a*x+2*d*e:=(gl s).trans (by rw [ve];linarith only [xq,de])
      linarith [q5X c1 (by positivity:0≤5*q),mul_le_mul_of_nonpos_right
       (by nlinarith only [hv.1,b1.2.2.2.1,a2,he] : 2/5≤q)
       (by nlinarith only [hx,a2] : 10*a*x≤0),q5Y (by nlinarith only [hx,xq,a2,de] :
       q≤3/5) (by positivity:0≤10*d*e),(by nlinarith only [hx,a2] : 4*a*x≤4*x)]
     have mb:8*(a+1)*(a-x)-d*(a+1+8*f)<8*(a+1)*d*pm:=by nlinarith only [cs,pb,a2,de]
     have p4:1/4<pm:=by
      nlinarith only [mb,hx,f2,a2,de,q50 (a-2),
       mul_nonpos_of_nonneg_of_nonpos (by linarith:0≤a+1) (by linarith:x≤0)]
     have p5:pm<2/5:=by nlinarith only [zl,m1,f2,a2]
     have gn:g t < -13/10+8*d*f:=by nlinarith only [gm,mb,hx,a2,de,q50 (a-2)]
     nlinarith only [hu,hs',q5Z gn (by positivity:0<5*pm),q5Y p5.le (by positivity:0≤40*d*f),p4,
      (by nlinarith only [pb,f2,a2] : pn<1/6),dp,he,hf,hx]
 · have zl:4*a*pm≤t+a:=by
    change _≤4*max _ _-a+a;simp only [pm,q5A,q5B,↓reduceIte]
    split_ifs with c<;>[rw [max_eq_right c];rw [max_eq_left (le_of_not_ge c)]]<;>linarith
   have pb:8*a*pn<a+1:=by
    simp only [pn,q5A,q5B,↓reduceIte] at hz ⊢
    rcases hz.2.2.2 with h|h; · nlinarith only [h,a2]
    split_ifs with c<;>[linarith [min_eq_left c];linarith [min_eq_right (le_of_not_ge c)]]
   simp only [q5s,↓reduceIte] at hv;have p2:pm<1/2:=by nlinarith only [zl,m1,a2]
   have p3:pn<3/16:=by nlinarith only [pb,a2]
   set T:=d*(1/2-q)+d*e/(a+1);have Tp:0<T:=pos_of_mul_pos_right (by
    have:T*(a+1)=d*((a+1)/2+e-(a+1)*q):=by dsimp [T];field_simp;ring
    nlinarith only [this,hv.2,a2,de]) (by positivity:0≤a+1)
   have hu:g u≤1/2-T+d*f:=(gl u).trans (by
    linarith [show 0≤d*a*e/(a+1) by positivity,show d*u-a =
     1/2-T-d*a*e/(a+1)+d*f by dsimp [u,q5u,T,d];field_simp;ring])
   have gs:g s≤2*(a+1)*T-a:=(gr s).trans (by
    linarith [show a+1-d*s=2*(a+1)*T-a by dsimp [s,q5s,T,d];field_simp;ring])
   have gm:g t≤a+1-4*a*T-(a-1)*d/2+4*d*e:=(gr t).trans (by
    have e1:4*a*d*pm=a*d+4*a*T+d*(a-4*a*pn) -
     4*a*(d*e/(a+1)):=by dsimp [T,d];linear_combination 4*a*d*ms
    have e2:a*(d*e/(a+1))≤d*e:=by field_simp;nlinarith only [a2,de,he]
    nlinarith only [zl,pb,e1,e2,a2,de])
   have qh:q<1/2+e/3:=by
    have:0<1/2-q+e/(a+1) :=
     pos_of_mul_pos_right (by rwa [show d*(1/2-q+e/(a+1))=T by dsimp [T];ring]) dp.le
    linarith [div_le_div_of_nonneg_left he (by norm_num:(0:ℝ)<3) (by linarith:3≤a+1)]
   clear_value d pm pn u s t g;clear gl gr;have pl:5/16-e/3<pm:=by linarith only [ms,qh,p3]
   have me:20*pm*d*e≤10*d*e:=q5Y (q5Y (by linarith only [p2]) dp.le) he
   by_cases hT:T≤1/4
   · have m':=q5X (by nlinarith only [gm,Tp,a2,de,q50 (a-2)] :
      g t≤1/2-8*T+4*d*e) (by positivity:0≤5*pm)
     have h3:5*pm*g t<5/4-10*T+11*d*e:=by
      by_cases sb:1/2-8*T≤0<;>nlinarith only [m',pl,p2,sb,hT,Tp,he,a2,de,me,mp']
     have q9:9/20≤q:=by
      have c1:d*(1/2-q)≤1/4:=by
       linarith [show 0≤d*e/(a+1) by positivity,show T=d*(1/2-q)+d*e/(a+1) from rfl]
      by_cases q2:1/2≤q; · linarith
      nlinarith only [c1,q2,a2,de]
     have qg:=q5X (by nlinarith only [gs,hT,a2] : g s≤6*T-2) (by positivity:0≤5*q)
     nlinarith only [hu,qg,q9,h3,p3,hT,Tp,he,hf,a2,de]
   · have h3:5*pm*g t < -75/32+11*d*e:=by
      have:=q5Z (by nlinarith only [gm,hT,a2,de,q50 (a-2)] :
       g t < -3/2+4*d*e) (by positivity:0<5*pm)
      nlinarith only [this,pl,me,he,a2,de]
     by_cases t2:T≤7/20
     · have s1:g s≤1/10:=by nlinarith only [gs,t2,a2]
       have qg:5*q*g s<1/4+e/6 :=
        (q5X s1 (q51 (by norm_num) hq.le)).trans_lt (by linarith only [qh])
       have df:4*(d*f)≤12*d*f:=by linarith only [q51 dp.le hf]
       have de':11*d*e+e/6≤12*d*e:=by linarith only [q5Y (by linarith only [a2,de]:1/6≤d) he]
       linarith only [hu,qg,h3,p3,hT,df,de']
     · have qg:5*q*g s<5/4+5/6*e :=
        (q5X (gh s) (q51 (by norm_num) hq.le)).trans_lt (by linarith only [qh])
       have df:4*(d*f)≤12*d*f:=by linarith only [q51 dp.le hf]
       have de':11*d*e+5/6*e≤12*d*e:=by linarith only [q5Y (by linarith only [a2,de]:5/6≤d) he]
       linarith only [hu,qg,h3,p3,t2,df,de']

private lemma q5o {q r e f : ℝ} (hq : 0 < q) (hr : 0 < r)
 (he : 0 ≤ e) (hf : 0 ≤ f) (ef : e * f = 0) (eq : e ≤ q) (fh : 2 * f ≤ r) :
 (∀ v, 0≤v→q5U v≤-49/20000-681/10000*(v-3/5))∧(∀ v, q5U v≤569/10000*(v-1/3)+1/10000000 ∧
 q5U v≤569/10000*(2/3-v)+1/10000000∧(v≤1/3→q5U v≤71/1250*(v-1/3))) ∧
 (∀ u, u=q-e+f∨u=1-q+e-f→q5O q r e f u →
 u<619/1000∧1931/5000*(e+f)≤4*q5R (q5K 1) q r e f∧e+f<37/250) ∧
 (4*e≤q→1931/10000*(3*e+2*f)≤4*q5R (q5K 1) q r e f) := by
 obtain ⟨l1,l2,g1,c3,_,m1,m2,c1,_,_⟩:=q5e;have qf (v):q5U v≤q5Q 1 v:=(q57 _ _).trans (q57 _ _)
 refine ⟨fun v _=>((q57 _ _).trans (q59 _ _)).trans
  (by unfold q5T;by_cases h:v≤3/5<;>nlinarith),fun v=>?_,fun u ue h=>?_,fun h4=>?_⟩
 · have hb:q5U v≤q5S 1*(min v (1-v)-1/3):=(qf v).trans
    (by unfold q5Q;norm_num;linarith [q50 (min v (1-v)-1/3)])
   have:=q57 v (1-v);have:=q59 v (1-v)
   refine ⟨?_,?_,fun _=>by nlinarith⟩
   · by_cases h:1/3≤v; · nlinarith
     exact (qf v).trans (by
      unfold q5Q;norm_num;rw [min_eq_left (by linarith)];nlinarith [q50 (v-1/3+1/2500)])
   · by_cases h:v≤2/3; · nlinarith
     exact (qf v).trans (by
      unfold q5Q;norm_num;rw [min_eq_right (by linarith)];nlinarith [q50 (2/3-v+1/2500)])
 · have b1:=q5m (K:=1) le_rfl Nat.cast_one hq hr he hf ef eq fh (by linarith [h.2.1]) ue
    (by have h0:=h.2.2.1;unfold q5Q at h0;norm_num at h0 ⊢
        linarith [q50 (min u (1-u)-1/3)])
   have pl:=(show 1931/5000*(e+f)≤(2*e+2*f)*q5K 1 by
    nlinarith only [c1,he,hf]).trans b1.2.2.2.2.1
   have t0:=h.2.2.2;unfold q5T at t0
   exact ⟨by nlinarith only [t0,g1,c3,l1,pl,he,hf],pl,(b1.2.2.2.2.2.2.2 rfl).1⟩
 · unfold q5R;nlinarith only [c1,q5a he hq (b:=3) (by linarith),
    q5a hf hr (b:=2) (by linarith),he,hf]

private lemma q5pa {q e f w r Uu Us Ut P R W : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) (ef : e * f = 0)
 (wp : 0 < w) (rp : 0 < r) (wh : w < 1 / 4 + f / 2) (rh : r < 1 / 8 + f / 2)
 (wr : w + r = 1 - q) (f7 : f < 37 / 500) (_q5 : 11 / 20 < q)
 (vc : 1 - q ≤ 2 * (q + e) - 1) (v5 : 2 * (q + e) - 1 ≤ 1 / 2)
 (p3 : 1931 / 10000 * (3 * e + 2 * f) ≤ 4 * R)
 (u1 : Uu ≤ 1137 / 20000 * (1 - q + e - f - 1 / 3) + 1 / 60000 - (1 - q + e - f - 1 / 3) ^ 2 / 8)
 (qv : q * Us ≤ q * (1137 / 20000 * (2 * (q + e) - 1 - 1 / 3) + 1 / 60000) -
 11 / 160 * (2 * (q + e) - 1 - 1 / 3) ^ 2)
 (pv : 1931 / 10000 * (2 * (q + e) - 1 - (1 - q)) * (1 - (2 * (q + e) - 1)) ≤ q * P)
 (m0 : w * Ut ≤ w * (569 / 60000))
 (mg : w * Ut ≤ w * (569 / 10000 * (5 / 3 - 8 * w + 4 * f) + 1 / 10000000))
 (ng : r * W < 303 / 100000 * r)
 (hz : r < 1 / 16 + f / 2 ∨ r < 1 / 10 + f / 2 ∨ W ≤ -49 / 20000) :
 4*(Uu-R)+5*(q*(Us-P)+w*Ut+r*W)<0 := by
 have sq:=q50 (1-q+e-f-1/3);rcases hz with r1|r1|hW
 · set u:=1-q+e-f;set s:=2*(q+e)-1
   have ue:u=1-q+e-f:=rfl;have se:s=2*(q+e)-1:=rfl
   change Uu≤1137/20000*(u-1/3)+1/60000-(u-1/3)^2/8 at u1
   change q*Us≤q*(1137/20000*(s-1/3)+1/60000) -
    11/160*(s-1/3)^2 at qv
   change 1931/10000*(s-(1-q))*(1-s)≤q*P at pv
   change 0≤(u-1/3)^2 at sq;clear_value u s
   have ss:=q50 (s-1/3);rcases q54 ef with rfl|rfl<;>nlinarith only [u1,qv,pv,m0,mg,ng,p3,wh,r1,
    wr,wp,rp,vc,v5,he,hf,f7,_q5,se,ue,sq,ss]
 · have ss:=q50 (2*(q+e)-1-1/3)
   rcases q54 ef with rfl|rfl <;>
    nlinarith only [u1,qv,pv,mg,ng,p3,wh,r1,wr,wp,rp,vc,v5,he,hf,f7,_q5,sq,ss]
 · have n2:r*W≤-49/20000*r:=by nlinarith only [hW,rp]
   have ss:=q50 (2*(q+e)-1-1/3);rcases q54 ef with rfl|rfl <;>
    nlinarith only [u1,qv,pv,mg,n2,p3,wh,rh,wr,wp,rp,vc,v5,he,hf,f7,_q5,sq,ss]

private lemma q5pb {q e f w r Uu Us Ut P R W : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) (ef : e * f = 0)
 (wp : 0 < w) (rp : 0 < r) (wh : w < 1 / 4 + f / 2) (rh : r < 1 / 8 + f / 2)
 (wr : w + r = 1 - q) (f7 : f < 37 / 500) (h2 : 2 * (q + e) < 2)
 (vc : 1 - q ≤ 2 * (q + e) - 1) (v5 : ¬ 2 * (q + e) - 1 ≤ 1 / 2)
 (p3 : 1931 / 10000 * (3 * e + 2 * f) ≤ 4 * R)
 (u1 : Uu ≤ 1137 / 20000 * (1 - q + e - f - 1 / 3) + 1 / 60000 - (1 - q + e - f - 1 / 3) ^ 2 / 8)
 (qv : q * Us ≤ q * (1137 / 20000 * (2 / 3 - (2 * (q + e) - 1)) + 1 / 60000))
 (pv : 1931 / 10000 * (2 * (q + e) - 1 - (1 - q)) * (1 - (2 * (q + e) - 1)) ≤ q * P)
 (m0 : w * Ut ≤ w * (569 / 60000)) (ng : r * W < 303 / 100000 * r) :
 4*(Uu-R)+5*(q*(Us-P)+w*Ut+r*W)<0 := by
 have sq:=q50 (1-q+e-f-1/3);rcases q54 ef with rfl|rfl <;>
  nlinarith only [u1,qv,pv,m0,ng,p3,wh,rh,wr,wp,rp,vc,v5,h2,he,hf,f7,sq]

private lemma q5p {q a b e f : ℝ} (hq : 0 < q) (hA : 0 < a) (hB : 0 < b) (hs : q + a + b = 1)
 (he : 0 ≤ e) (hf : 0 ≤ f) (ef : e * f = 0) (eq : e ≤ q) (fh : 2 * f ≤ a)
 (ok : q5O q a e f (1 - q + e - f)) (h1 : 1 ≤ 2 * (q + e)) (h2 : 2 * (q + e) < 2)
 (n1 : 4 * min (2 * a - f) (2 * b) < 1) (m2' : 4 * max (2 * a - f) (2 * b) < 2) :
 4*(q5U (1-q+e-f)-q5R (q5K 1) q a e f)+5*(q*(q5U (2*(q+e)-1)-q5P (q5K 1) b a q (2*(q+e)-1)) +
 (if 2*a-f≤2*b then b else a)*q5U (4*max (2*a-f) (2*b)-1) +
 (if 2*a-f≤2*b then a else b)*q5W (min (2*a-f) (2*b)))<0 := by
 obtain ⟨_,_,hg,_,_,m1,m2,c1,_,_⟩:=q5e
 obtain ⟨ht,q0,op,pf⟩:=q5o hq hA he hf ef eq fh;obtain ⟨_,pl,sb⟩:=op _ (Or.inr rfl) ok
 set z:=min (2*a-f) (2*b);set t:=4*max (2*a-f) (2*b)-1
 set u:=1-q+e-f;set s:=2*(q+e)-1;set P:=q5P (q5K 1) b a q s;set W:=q5W z
 set w:=if 2*a-f≤2*b then b else a;set r:=if 2*a-f≤2*b then a else b
 have qf (v):q5U v≤q5Q 1 v:=(q57 _ _).trans (q57 _ _);have gh:q5W z<303/100000:=by
  unfold q5W;split_ifs; · exact (q59 _ _).trans_lt hg
  exact hg
 obtain ⟨wh,rh,wr,wp,rp,vl,zl⟩ : w<1/4+f/2∧r<1/8+f/2∧w+r=1-q∧0<w∧0<r∧8*w-4*f≤t+1∧16*r-8*f≤8*z:=by
  have:=m2';have:=n1;dsimp [w,r,t,z] at *;split_ifs with c
  · rw [max_eq_right c,min_eq_left c] at *
    exact ⟨by linarith,by linarith,by linarith,hB,hA,by linarith,by linarith⟩
  · rw [max_eq_left (le_of_not_ge c),min_eq_right (le_of_not_ge c)] at *
    exact ⟨by linarith,by linarith,by linarith,hA,hB,by linarith,by linarith⟩
 have f7:f<37/500:=by
  rcases eq_or_lt_of_le hf with rfl|fp; · norm_num
  have qu:q5Q 1 u≤q5S 1*(u-1/3):=by
   unfold q5Q;norm_num;nlinarith only [m1,q57 u (1-u),q50 (min u (1-u)-1/3)]
  nlinarith only [ok.2.2.1,qu,pl,m1,m2,(q54 ef).resolve_right fp.ne',wh,rh,wr,
   show u=1-q+e-f from rfl]
 have q5:11/20<q:=by linarith only [wh,rh,wr,f7]
 set p0:=q5R (q5K 1) q a e f;have p3:1931/10000*(3*e+2*f)≤4*p0:=pf (by
  rcases eq_or_ne e 0 with rfl|nz; · linarith
  linarith [wh,rh,wr,sb,(q54 ef).resolve_left nz])
 have pp:=q5c (by linarith:0<q5K 1) hB hA hq (by linarith) (by linarith:0≤s) (by linarith)
 have m0:=q5X ((qf t).trans (by
  unfold q5Q;norm_num;nlinarith only [m1,m2,q57 t (1-t),q59 t (1-t),
   q50 (min t (1-t)-1/3)] : q5Q 1 t≤569/60000)) wp.le
 have u1:q5U u≤1137/20000*(u-1/3)+1/60000-(u-1/3)^2/8:=(qf u).trans (by
  by_cases u3:u≤1/3
  · unfold q5Q;rw [min_eq_left (by linarith)];norm_num;nlinarith only [u3,ok.1,m1]
  · nlinarith only [(q5i le_rfl u).2,u3,ok.2.1,m1,m2,le_max_left 0 (u-1/2)])
 have vq:q5U s≤1137/20000*(min s (1-s)-1/3)+1/60000 -
     (min s (1-s)-1/3)^2/8:=(qf s).trans (by
  unfold q5Q;norm_num;nlinarith only [m1,m2,le_min (by linarith:0≤s) (by linarith:0≤1-s),
   q57 s (1-s),q59 s (1-s),q50 (min s (1-s)-1/3)])
 have se:s=2*(q+e)-1:=rfl;have ue:u=1-q+e-f:=rfl;have ng:r*W<303/100000*r:=by nlinarith only [gh,rp]
 have hW:1≤8*z→¬ 8*z<8/5→W≤-49/20000:=fun z1 z8=>by
  rw [show W=q5U (8*z-1) from if_pos ⟨z1,by linarith only [n1]⟩]
  exact (ht _ (by linarith only [z1])).trans (by linarith only [z8])
 have tq:=(q0 t).2.1;have tht:0≤t→q5U t≤-49/20000-681/10000*(t-3/5):=ht t
 set Uu:=q5U u;set Us:=q5U s;set Ut:=q5U t
 change w*Ut≤_ at m0;change Uu≤_ at u1;change Us≤_ at vq
 change Ut≤_ at tq;change 0≤t→Ut≤_ at tht
 clear_value t z w r p0 Uu Us Ut W
 by_cases vc:1-q≤s
 · have pv:1931/10000*(s-(1-q))*(1-s)≤q*P:=by
    rw [show 1-q=b+a by linarith,pp.2.2.2.1 (by linarith)]
    nlinarith only [c1,q51 (by linarith:0≤s-b-a) (by linarith:0≤1-s)]
   clear_value P;clear pp ok op pf pl ht gh q0 qf
   by_cases v5:s≤1/2
   · rw [min_eq_left (by linarith)] at vq
     have qv:q*Us≤q*(1137/20000*(s-1/3)+1/60000) -
         11/160*(s-1/3)^2:=by
      nlinarith only [q5X vq hq.le,q5,q50 (s-1/3)]
     have mg:=q5X (by linarith [tq,vl] :
      Ut≤569/10000*(5/3-8*w+4*f)+1/10000000) wp.le
     by_cases z1:1≤8*z
     · by_cases z8:8*z<8/5
       · exact q5pa he hf ef wp rp wh rh wr f7 q5 vc v5 p3 u1 qv pv m0 mg ng (Or.inr (Or.inl (by
           linarith only [zl,z8])))
       · exact q5pa he hf ef wp rp wh rh wr f7 q5 vc v5 p3 u1 qv pv m0 mg ng (Or.inr (Or.inr (hW z1
          z8)))
     · exact q5pa he hf ef wp rp wh rh wr f7 q5 vc v5 p3 u1 qv pv m0 mg ng (Or.inl (by
         linarith only [zl,z1]))
   · rw [min_eq_right (by linarith)] at vq
     exact q5pb he hf ef wp rp wh rh wr f7 h2 vc v5 p3 u1
      (q5X (by linarith [q50 (1-s-1/3)]) hq.le) pv m0 ng
 · rw [min_eq_left (by linarith only [vc,q5])] at vq
   have qv:q*Us≤q*(1137/20000*(s-1/3)+1/60000)-11/160*(s-1/3)^2:=by
    nlinarith only [q5X vq hq.le,q5,q50 (s-1/3)]
   have qp0:0≤q*P:=q51 hq.le pp.1;clear_value P
   have mt:=q5X ((tht (by linarith only [vl,vc,se,wr,rh,f7,he])).trans (by linarith only [vl]) :
    Ut≤-49/20000-681/10000*(8*w-4*f-8/5)) wp.le
   rw [se] at qv vc;rw [ue] at u1;have su:=q50 (1-q+e-f-1/3);have ss:=q50 (2*(q+e)-1-1/3)
   rcases q54 ef with rfl|rfl <;>
    nlinarith only [u1,qv,qp0,mt,p3,ng,wh,rh,wr,wp,rp,vc,he,hf,f7,q5,su,ss]

private lemma q5q {q a b e f : ℝ} (hq : 0 < q) (hA : 0 < a) (hB : 0 < b) (hs : q + a + b = 1)
 (he : 0 ≤ e) (hf : 0 ≤ f) (ef : e * f = 0) (eq : e ≤ q) (fh : 2 * f ≤ a) :
 (q5O q a e f (q-e+f)→1≤2*q-e→4*(q5U (q-e+f)-q5R (q5K 1) q a e f) +
 5*(q*q5U (2*q-e-1)+(1-q)*(q5H 1-q5N 1))<0)∧(q5O q a e f (1-q+e-f)→1≤4*(q+e)→4*(q+e)<2 →
 4*(q5U (1-q+e-f)-q5R (q5K 1) q a e f)+5*(q*q5U (4*(q+e)-1)+(1-q)*(q5H 1-q5N 1))<0) ∧
 (q5O q a e f (1-q+e-f)→1≤2*(q+e)→1≤max (2*a-f) (2*b) →
 4*(q5U (1-q+e-f)-q5R (q5K 1) q a e f)+5*(q*q5U (2*(q+e)-1) +
 (if 2*a-f≤2*b then b else a)*q5U (max (2*a-f) (2*b)-1) +
 (if 2*a-f≤2*b then a else b)*(q5H 1-q5N 1))<0)∧(q5O q a e f (q-e+f)→1≤2*(2*q-e)→2*(2*q-e)<2 →
 4*min (a+f) b<1→1≤4*max (a+f) b →
 4*(q5U (q-e+f)-q5R (q5K 1) q a e f)+5*(q*q5U (2*(2*q-e)-1) +
 (if a+f≤b then b else a)*q5U (4*max (a+f) b-1)+(if a+f≤b then a else b)*q5W (min (a+f) b))<0) := by
 obtain ⟨l1,l2,hg,c3,_,_,_,_,_,_⟩:=q5e
 obtain ⟨ht,q0,op,pf⟩:=q5o hq hA he hf ef eq fh;have q1:q≤1:=by linarith
 refine ⟨fun ok h1=>?_,fun ok h1 h2=>?_,fun ok h1 m1=>?_,fun ok h1 h2 n1 m1=>?_⟩
 · obtain ⟨u6,pl,sb⟩:=op _ (Or.inl rfl) ok;by_cases hv:2*q-e-1≤1/3
   · nlinarith only [(q0 (q-e+f)).2.1,ht _ ok.1,(q0 _).2.2 hv,pl,hg,h1,u6,q1,he,hf,sb]
   · nlinarith only [(q0 (q-e+f)).2.1,ht _ ok.1,(q0 (2*q-e-1)).1,pl,hg,h1,u6,q1,he,hf,sb,hv]
 · obtain ⟨u6,pl,sb⟩:=op _ (Or.inr rfl) ok;set u:=1-q+e-f
   have ue:u=1-q+e-f:=rfl;have t1:=ok.2.2.2;unfold q5T at t1
   have vr:=(q0 (4*(q+e)-1)).2.1;have vt:=ht (4*(q+e)-1) (by linarith)
   have ot:0≤4*(-251/100000-(if u≤3/5 then 682 else 681)/10000*(u-3/5)) -
    4*q5R (q5K 1) q a e f+1515/100000:=by split_ifs with h6<;>nlinarith only [t1,hg,c3,l1,l2,h6]
   split_ifs at ot with h6 <;>
    nlinarith only [(q0 u).2.1,ht _ ok.1,vr,vt,pl,hg,ot,h6,ue,h1,h2,u6,hq,q1,he,hf,sb]
 · obtain ⟨_,pl,sb⟩:=op _ (Or.inr rfl) ok;set t:=max (2*a-f) (2*b)-1
   set w:=if 2*a-f≤2*b then b else a;set r:=if 2*a-f≤2*b then a else b
   obtain ⟨b1,b2,b3,b4,b5⟩ : 2*w-f≤t+1∧t+1≤2*w∧w+r=1-q∧0<w∧0<r:=by
    dsimp [w,r,t];split_ifs with c <;>
     [rw [max_eq_right c];rw [max_eq_left (le_of_not_ge c)]] <;>
     exact ⟨by linarith,by linarith,by linarith,by assumption,by assumption⟩
   have v3:q5U (2*(q+e)-1)≤71/1250*(2*(q+e)-4/3)+2/10000*e:=by
    by_cases c:2*(q+e)-1≤1/3; · linarith [(q0 _).2.2 c]
    linarith [(q0 (2*(q+e)-1)).1]
   nlinarith only [(q0 (1-q+e-f)).1,(q0 (1-q+e-f)).2.1,v3,(q0 t).2.2 (by linarith),
    pl,hg,h1,m1,b1,b2,b3,b4,b5,he,hf,sb,hq]
 · obtain ⟨_,pl,sb⟩:=op _ (Or.inl rfl) ok;set s:=2*(2*q-e)-1
   set w:=if a+f≤b then b else a;set r:=if a+f≤b then a else b
   set t:=4*max (a+f) b-1;set z:=min (a+f) b
   obtain ⟨wl,rz,wr,wp,rp⟩ : 4*w≤t+1∧r≤z∧w+r=1-q∧0<w∧0<r:=by
    dsimp [w,r,t,z];split_ifs with c <;>
     [rw [max_eq_right c,min_eq_left c];rw [max_eq_left (le_of_not_ge c),
      min_eq_right (le_of_not_ge c)]] <;>
     exact ⟨by linarith,by linarith,by linarith,by assumption,by assumption⟩
   have vt:=q5X (ht s (by linarith)) hq.le;have mt:=q5X (ht t (by linarith)) wp.le
   have so:4*(q-2/5)^2+4*(q+r-3/5)^2+8/25-8/5*r-2*q*e≤q*(s-3/5)+w*(t-3/5):=by
     nlinarith only [wl,wr,wp,show s=2*(2*q-e)-1 from rfl]
   have ug:q5U (q-e+f)<303/100000:=(q59 _ _).trans_lt hg;unfold q5W;split_ifs with h8
   · have s1:q*q5U s+w*q5U t+r*q5U (8*z-1) ≤
      -49/20000+681/5000*q*e-681/2500*(q-2/5)^2:=by
      nlinarith only [vt,mt,q5X (ht (8*z-1) (by linarith)) rp.le,so,rz,wr,rp,
       q50 (q+r-3/5),q50 (r-1/5)]
     by_cases h4:4*e≤q
     · nlinarith only [ug,s1,pf h4,h2,he,hf,sb,q50 (q-2/5)]
     · nlinarith only [ht _ ok.1,(q0 (q-e+f)).1,s1,pl,h1,h2,h4,he,hf,sb,q50 (q-2/5)]
   · have p8:r<1/8:=by by_contra c;exact h8 ⟨by linarith,by linarith⟩
     have s1:q*q5U s+w*q5U t≤(1-r)*(-49/20000)-681/10000*(21/160-2*q*e):=by
       nlinarith only [vt,mt,so,wr,p8,q50 (2*q+r-1)]
     nlinarith only [ug,s1,pl,hg,p8,rp,h2,he,hf,sb]

private lemma q5r (v a : ℝ) : min v (1-v)-a=v-a-2*max 0 (v-1/2) := by
 by_cases h:v≤1/2<;>[rw [min_eq_left (by linarith),max_eq_left (by linarith)];
  rw [min_eq_right (by linarith),max_eq_right (by linarith)]]<;>ring

private lemma q5w {X Y t : ℝ} (hX : 0 ≤ X) (ht : 0 < t) :
 t/(1+t)*X^2-t*Y^2≤(max 0 (X-Y))^2 := by
 by_cases h:X-Y≤0
 · rw [max_eq_left h];nlinarith [pow_le_pow_left₀ hX (by linarith) 2,
    div_le_self ht.le (by linarith:1≤1+t)]
 · rw [max_eq_right (by linarith)]
   have:(1+t)*((X-Y)^2-(t/(1+t)*X^2-t*Y^2))=(X-(1+t)*Y)^2:=by
    field_simp [show 1+t≠0 by linarith];ring
   nlinarith only [this,ht,q50 (X-(1+t)*Y)]

private lemma q5x {k x e : ℝ} (hk : 1 ≤ k)
 (hx : 5 * k < (20 * k * (k + 1) - 4 * (2 * k + 1) - 5) * ((2 * k + 1) * x)) :
 4*x+10*(2*k+1)*x^2-20*(k/(2*k+1)+x)*e<10*(k/(2*k+1)+x)*(2*(k+1)*x-1/(2*(2*k+1))-2*e) := by
 set d:=2*k+1;have dp:0<d:=by positivity
 suffices 0<((20*k*(k+1)-4*d-5)*(d*x)-5*k)/d^2+10*x^2 by
  have id:10*(k/d+x)*(2*(k+1)*x-1/(2*d)-2*e)+20*(k/d+x)*e -
   (4*x+10*d*x^2)=((20*k*(k+1)-4*d-5)*(d*x)-5*k)/d^2+10*x^2:=by dsimp [d];field_simp;ring
  linarith
 linarith [div_pos (sub_pos.mpr hx) (sq_pos_of_pos dp),q50 x]

private lemma q5vb (B : Bool) {a b r x va vb ea eb em sb U : ℝ} (ha : 0 < a) (hr : 0 < r)
 (hd : 0 < x) (a0 : 0 ≤ ea) (b0 : 0 ≤ eb) (m0 : 0 ≤ em) (am : ea ≤ em) (v3 : va ≤ 3 / 5)
 (u0 : 0 ≤ U) (ve : va = 1 / 3 + 4 * x - 2 * ea) (we : vb = 1 / 3 - 2 * (x + r) + 2 * eb)
 (ae : a = 1 / 3 + x) (bl : 1 / 2 ≤ b + eb) (sh : x + r ≤ 1 / 6 + eb) (s1 : sb ≤ r)
 (b8 : 0 < eb → eb < 8 / 81 ∧ em = 0) (hu : 243 / 32 * a * max 0 (3 * x - 2 * ea - r) ≤ U)
 (sbe : sb = if B then r - 2 * max 0 (x + r - em + eb - 1 / 6) else 0) :
 4*(x+sb-em)+30*x^2+10*r*(2*x+r-2/3)+r/3-10*a*ea -
 10*a*max 0 (va-1/2)<20/3*b*(vb-1/3)^2+27/4*em+4/5*eb+U := by
 have mn:0≤10*a*max 0 (va-1/2):=q51 (by positivity) (le_max_left _ _)
 have an:0≤10*a*ea:=by positivity
 rcases eq_or_lt_of_le b0 with bz|bp
 · rw [← bz] at sh bl we ⊢;norm_num at sh bl we ⊢
   have q0:40/3*(x+r)^2≤20/3*b*(vb-1/3)^2:=by rw [we];nlinarith only [bl,q50 (x+r)]
   by_cases sp:3*x-2*ea-r≤0
   · nlinarith only [q0,s1,sp,am,sh,hd,hr,m0,mn,an,u0,q50 (r-2/15)]
   · rw [max_eq_right (by linarith)] at hu
     nlinarith only [q0,s1,sp,a0,am,m0,sh,hd,hr,mn,an,
      show 81/32*(3*x-2*ea-r)<U by nlinarith only [hu,ae,hd,sp]]
 · obtain ⟨e8,mz⟩:=b8 bp;have az:ea=0:=by linarith
   rw [sbe,mz,sub_zero,az];rw [az] at ve hu;simp only [mul_zero,sub_zero] at ve hu ⊢
   have q1:32/3*(x+r-eb)^2≤20/3*b*(vb-1/3)^2:=by rw [we];nlinarith only [bl,e8,q50 (x+r-eb)]
   have u2:81/32*(3*x-r)≤U:=by
    by_cases sp:3*x-r≤0; · linarith [sp,u0]
    rw [max_eq_right (by linarith)] at hu;nlinarith only [hu,ae,hd,sp]
   have sq:=q50 (x+r-eb-15/16*r)
   cases B<;>simp only [↓reduceIte,Bool.false_eq_true]
   · nlinarith only [q1,u0,u2,sh,ve,v3,hd,hr,bp,e8,mn]
   · by_cases mx:x+r+eb-1/6≤0
     · rw [max_eq_left mx];nlinarith only [q1,u0,u2,mx,ve,v3,hd,hr,bp,e8,mn,sq,q50 (r-3*x)]
     · rw [max_eq_right (by linarith)];by_cases sp:3*x-r≤0
       · nlinarith only [q1,u0,mx,sh,sp,hd,hr,bp,e8,mn,sq]
       · nlinarith only [q1,u2,mx,sh,sp,hd,hr,bp,e8,ve,v3,mn,q50 (eb-x-r+11/180)]

private lemma q5va {K : ℕ} {k a b r x va vb ea eb em sb X U : ℝ} (hK : 1 ≤ K) (hk : (K : ℝ) = k)
 {d o : ℝ} (hd' : d = 2 * k + 1) (ho' : o = k / d) (ha : 0 < a) (hb : 0 < b) (hr : 0 <
 r) (a0 : 0 ≤ ea)
 (b0 : 0 ≤ eb) (m0 : 0 ≤ em) (am : ea ≤ em) (ve : va = o + 2 * (k + 1) * x - 2 * ea)
 (we : vb = o - 2 * k * (x + r) + 2 * eb) (ae : a = o + x) (be : b = 1 - o - x - r) (v0 : 0 ≤ va)
 (bl : 1 / 2 - eb / k ≤ b) (sh : x + r ≤ 1 / (2 * d) + eb / k)
 (b8 : 0 < eb → eb < 8 / (9 * d ^ 2) ∧ em = 0) (u0 : 0 ≤ U)
 (ul : va ≤ 3 / 5 → 81 / 32 * d * a * max 0 (d * x - 2 * ea - r) ≤ U)
 (xe : X = if K = 1 ∧ b < 2 / 3 then 4 / 5 * eb else 0) (B : Bool)
 (se : sb = if B then r - 2 * max 0 (x + r - em + eb - 1 / (2 * d)) else 0) :
 4*(x+sb-em)+10*d*x^2+10*k*r*(2*x+r-(k+1)/d)+r/d-10*a*ea-10*a*max 0 (va-1/2) <
 20/3*k*b*(vb-o)^2+9/4*d*em+X+U := by
 subst hd' ho';set d:=2*k+1;set o:=k/d;have de:d=2*k+1:=rfl;have k1:1≤k:=hk▸by exact_mod_cast hK
 have dp:0<d:=by linarith
 have ds (h2:2≤K):d*(eb/k)<1/10∧d*(x+r)<3/5:=by
  have k2:=q52 h2 hk;have e1:d*(eb/k)<1/10:=by
   rcases eq_or_lt_of_le b0 with rfl|bp; · norm_num
   have:d*(eb/k)<8/(9*k*d):=by
    rw [show 8/(9*k*d)=d*(8/(9*d^2)/k) by field_simp]
    exact q5Z (div_lt_div_of_pos_right (b8 bp).1 (by positivity)) dp
   exact this.trans_le (q5V (by positivity) (by norm_num) (by nlinarith only [k2,de]))
  have:=q5X sh dp.le
  have d2:d*(1/(2*d))=1/2:=by rw [mul_one_div,div_eq_iff (by positivity)];ring
  rw [mul_add d (1/(2*d)),d2] at this;exact ⟨e1,by linarith⟩
 have sl:sb≤r:=by
  rw [se];split_ifs; · linarith [le_max_left 0 (x+r-em+eb-1/(2*d))]
  exact hr.le
 have pk (h2:2≤K):10*k*r*(2*x+r-(k+1)/d)+r/d+4*r≤-(k+1)*r:=by
  have k2:=q52 h2 hk;have s2:2*x+r<6/(5*d):=(lt_div_iff₀ (by positivity)).mpr
   (by nlinarith only [(ds h2).2,dp,hr])
  have cf:10*k*(6/(5*d)-(k+1)/d)+1/d+4≤-(k+1):=by field_simp;nlinarith only [k2,de,q50 (k-2)]
  linarith [q5X (sub_le_sub_right s2.le ((k+1)/d)) (by positivity:0≤10*k*r),
   q5Y cf hr.le,show (10*k*(6/(5*d)-(k+1)/d)+1/d+4)*r=10*k*r*(6/(5*d)-(k+1)/d)+r/d+4*r by ring]
 have xn:0≤X:=by rw [xe];split_ifs<;>positivity
 have qn:0≤20/3*k*b*(vb-o)^2:=q51 (by positivity) (q50 _)
 have mn:0≤10*a*max 0 (va-1/2):=q51 (by positivity) (le_max_left _ _)
 have an:0≤10*a*ea:=by positivity
 have en:0≤9/4*d*em:=by positivity
 have pc:4*sb+10*k*r*(2*x+r-(k+1)/d)+r/d<20/3*k*b*(vb-o)^2:=by
  by_cases h2:2≤K; · linarith [pk h2,show 0<(k+1)*r by positivity]
  obtain rfl:K=1:=by omega
  subst hk;have s4:sb≤r:=sl;norm_num [d,o] at bl we b8 ⊢;have e8:eb<8/81:=by
   rcases eq_or_lt_of_le b0 with rfl|bp; · norm_num
   exact (b8 bp).1
  have q1:32/3*(x+r-eb)^2≤20/3*b*(vb-1/3)^2:=by rw [we];nlinarith only [bl,e8,q50 (x+r-eb)]
  set V:=(vb-1/3)^2;change 32/3*(x+r-eb)^2≤20/3*b*V at q1
  nlinarith only [q1,s4,hr,e8,q50 (x+r-eb-15/16*r)]
 by_cases hd:x≤0
 · by_cases d2:-2/5≤d*x; · nlinarith only [hd,d2,pc,xn,mn,an,en,m0,u0]
   have dl:-k/(2*(k+1))≤d*x:=by
    have:=q5X (by linarith:0≤o+2*(k+1)*x-2*ea) dp.le
    rw [show d*(o+2*(k+1)*x-2*ea)=k+2*(k+1)*(d*x)-2*d*ea by
     dsimp only [o];rw [mul_sub,mul_add,mul_div_cancel₀ k dp.ne'];ring] at this
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [this,dp,a0,k1])
   have h2:2≤K:=by
    by_contra c;obtain rfl:K=1:=by omega
    subst hk;norm_num [d] at dl d2;linarith
   have k2:=q52 h2 hk;have d':-1/2≤d*x :=
    (q5V two_pos (by positivity) (by linarith)).trans dl
   have sr:4*x+10*d*x^2≤1/(2*d) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith only [d2,d'])
   by_cases p5:1/(5*d)≤r
   · have:1/(2*d)<(k+1)*r:=lt_of_lt_of_le
      (by rw [div_lt_div_iff₀ (by positivity) (by positivity)];linarith only [dp])
      ((by ring:3*(1/(5*d))=3/(5*d)) ▸
       mul_le_mul (by linarith:(3:ℝ)≤k+1) p5 (by positivity) (by linarith))
     linarith [pk h2]
   · have p':x+r < -1/(5*d):=(lt_div_iff₀ (by positivity)).mpr (by
      have:=(lt_div_iff₀ (by positivity)).mp (lt_of_not_ge p5);nlinarith only [this,hd,d2,dp])
     have vl:2/5*k/d<vb-o:=by
      linarith [q5Z p' (by positivity:0<2*k),show 2*k*(-1/(5*d)) = -(2/5*k/d) by ring_nf]
     have b3:3/8<b:=by
      linarith [((lt_div_iff₀' dp).mpr (ds h2).1).trans_le
       (by rw [div_le_iff₀ dp];linarith only [k2,de]:1/10/d≤1/50)]
     have c1:=mul_lt_mul_of_nonneg_of_pos' b3.le (pow_lt_pow_left₀ vl (by positivity) two_ne_zero)
      (by positivity) (by positivity)
     have c2:1/(2*d)≤20/3*k*(3/8*(2/5*k/d)^2):=by field_simp;nlinarith only [k2,de,q50 (k-2)]
     linarith [pk h2,show 0<(k+1)*r by positivity,q5Z c1 (by positivity:0<20/3*k)]
 · push Not at hd;by_cases v3:va≤3/5
   · have hu:=ul v3;by_cases e1:K=1
     · subst e1;subst hk;have s1:sb≤r:=sl
       rw [xe,if_pos ⟨rfl,by norm_num [d,o] at sh be;linarith⟩]
       norm_num [d,o] at sh bl ve we ae hu s1 b8 se ⊢
       exact q5vb B ha hr hd a0 b0 m0 am v3 u0 ve we ae bl sh s1 b8 hu se
     · have h2:2≤K:=by omega
       have k2:=q52 h2 hk;have p0':=pk h2
       have d0:4*x+10*d*x^2<10*x:=by nlinarith only [hd,hr,dp,(ds h2).2]
       by_cases sp:d*x-2*ea-r≤0
       · nlinarith only [d0,p0',sl,sp,hd,hr,k2,de,am,a0,m0,qn,mn,an,xn,u0]
       · rw [max_eq_right (by linarith)] at hu
         have ka:k<d*a:=by rw [ae,mul_add,mul_div_cancel₀ k dp.ne'];nlinarith only [hd,dp]
         have u1':k*(d*x-2*ea-r)<U:=by nlinarith only [ka,sp,k2,hu]
         nlinarith only [d0,p0',sl,u1',hd,hr,k2,de,am,a0,m0,qn,mn,an,xn,q50 (k-2)]
   · rw [max_eq_right (by linarith only [v3])]
     have eo:10*a*ea≤(9/4*d+4)*em:=by
      nlinarith only [show a<1 by linarith only [ae,be,hb,hr],k1,de,a0,am,m0]
     rcases eq_or_ne K 1 with rfl|ne
     · subst hk;norm_num [d,o] at ve ae eo ⊢
       nlinarith only [v3,ve,ae,a0,hd,eo,pc,xn,u0]
     have k2:2≤k:=q52 (by omega) hk;have od:d*o=k:=mul_div_cancel₀ k dp.ne'
     have oh:o-1/2 = -(1/(2*d)):=by
      rw [neg_div',eq_div_iff (mul_ne_zero two_ne_zero dp.ne')];linarith only [od,de]
     have w1:va-1/2=2*(k+1)*x-1/(2*d)-2*ea:=by linarith only [ve,oh]
     have dl:(5+d)/(20*(k+1))<d*x:=(div_lt_iff₀ (by positivity)).mpr (by
      have i1:=q5Z (by linarith only [v3,w1,a0] : 1/10<2*(k+1)*x-1/(2*d))
       (by positivity:0<10*d)
      have i2:10*d*(1/(2*d))=5:=by rw [mul_one_div,div_eq_iff (mul_ne_zero two_ne_zero dp.ne')];ring
      nlinarith only [i1,i2])
     have hx:=lt_of_le_of_lt (by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)];nlinarith only [k2,de,q50 (k-2)] :
      5*k≤(20*k*(k+1)-4*d-5)*((5+d)/(20*(k+1)))) (q5Z dl (by nlinarith only [k2,de]))
     have qx:=q5x (e:=ea) k1 hx;rw [← ae,← w1] at qx;linarith only [qx,eo,pc,xn,u0]

private lemma q5v {K : ℕ} {k : ℝ} (hK : 1 ≤ K) (hk : (K : ℝ) = k) (B : Bool)
 {a b r ep em rp rm ea eb : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : a + b + r = 1)
 (p0 : 0 ≤ ep) (m0 : 0 ≤ em) (pm : ep * em = 0) (hrp : 0 < rp) (hrm : 0 < rm)
 (pl : ep ≤ rp) (ml : em ≤ rm)
 (md : if B then rp = b ∧ (rm = a ∧ ea = em ∨ rm = r ∧ ea = 0) ∧ eb = ep ∧ 2 * em ≤ rm
 else rm = a ∧ ea = em ∧ (rp = b ∧ eb = ep ∨ rp = r ∧ eb = 0) ∧ 2 * ep ≤ rp)
 (u1 : (if B then 1 - b + ep - em else a + ep - em) < 1)
 (br : 0 ≤ 4 * (q5S k * (min (if B then 1 - b + ep - em else a + ep - em)
 (1 - (if B then 1 - b + ep - em else a + ep - em)) - k / (2 * k + 1)) -
 q5R (q5K k) rm rp em ep) + q5S k / (2 * k + 1))
 (va0 : 0 ≤ 2 * (k + 1) * a - 2 * ea - k) (vb0 : 0 ≤ 2 * k * b + 2 * eb - k) :
 4*(q5Q k (if B then 1-b+ep-em else a+ep-em)-q5R (q5K k) rm rp em ep) +
 5*(a*(q5Q k (2*(k+1)*a-2*ea-k) -
 q5K k*max 0 ((2*k+1)*(a-k/(2*k+1))-2*ea-r)*max 0 (1-(2*(k+1)*a-2*ea-k)-r)/b) +
 b*q5Q k (2*k*b+2*eb-k)+r*(q5S k/(5*(2*k+1))))<0 := by
 set d:=2*k+1;set o:=k/d;set m:=q5S k;set c:=q5K k
 set r0:=q5R c rm rp em ep;set u:=if B then 1-b+ep-em else a+ep-em
 set va:=2*(k+1)*a-2*ea-k;set vb:=2*k*b+2*eb-k;set x:=a-o
 set up:=c*max 0 (d*x-2*ea-r)*max 0 (1-va-r)/b
 have k1:1≤k:=hk▸Nat.one_le_cast.mpr hK;have de:d=2*k+1:=rfl;have dp:0<d:=by positivity
 have mp:0<m:=binarySlope_pos k1
 have cp:0<c:=parabCoeff_pos (by positivity);have cb:=q5h hK hk;have c9:=cb.2.1
 obtain ⟨ph,mh,h0',pd⟩ : 2*ep≤rp∧2*em≤rm∧4*r0≤3*m/d∧ep<4/(3*d^2) :=
  by
  cases B<;>simp only [↓reduceIte,Bool.false_eq_true] at md u
  · have w:=q5m hK hk hrm hrp m0 p0 (mul_comm ep em▸pm) ml md.2.2.2 u1
     (Or.inl (by change a+ep-em=_;rw [md.1];ring)) br
    exact ⟨md.2.2.2,w.2.2.2.1,w.1,w.2.2.1⟩
  · have e0:q5R c b rm ep em=r0:=by dsimp [r0,q5R];rw [md.1];ring
    have w:=q5m hK hk hb hrm p0 m0 pm (md.1▸pl) md.2.2.2 u1 (Or.inr rfl) (by rwa [e0])
    exact ⟨md.1▸w.2.2.2.1,md.2.2.2,e0▸w.1,w.2.2.2.2.2.1⟩
 obtain ⟨a0,am,b0,bep,brp⟩ : 0≤ea∧ea≤em∧0≤eb∧eb≤ep∧(0<eb → rp=b∧eb=ep):=by
  cases B<;>simp only [↓reduceIte,Bool.false_eq_true] at md
  · rcases md.2.2.1 with ⟨h1,rfl⟩|⟨_,rfl⟩
    · exact ⟨md.2.1▸m0,md.2.1.le,p0,le_rfl,fun _=>⟨h1,rfl⟩⟩
    · exact ⟨md.2.1▸m0,md.2.1.le,le_rfl,p0,fun h=>(lt_irrefl 0 h).elim⟩
  · rcases md.2.1 with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
     exact ⟨by linarith,by linarith,md.2.2.1▸p0,md.2.2.1.le,fun _=>⟨md.1,md.2.2.1⟩⟩
 have ae:a=o+x:=by ring
 have be:b=1-o-x-r:=by dsimp [x];linarith
 have ve:va=o+2*(k+1)*x-2*ea:=by dsimp [va,x,o,d];field_simp;ring
 have we:vb=o-2*k*(x+r)+2*eb:=by dsimp [vb,o,d] at be ⊢;rw [be];field_simp;ring
 have sh:x+r≤1/(2*d)+eb/k:=le_of_mul_le_mul_left
  (by linarith [show 2*k*(1/(2*d)+eb/k)=o+2*eb by dsimp [o];field_simp])
  (by positivity:0<2*k)
 have bl:1/2-eb/k≤b:=by linarith [show 1-o-1/(2*d)=1/2 by dsimp [o,d];field_simp;ring]
 have pi:0≤q5M em rm:=by rw [q5M];exact q53 (q51 m0 (by linarith)) hrm.le
 have pp:0≤q5M ep rp:=by rw [q5M];exact q53 (q51 p0 (by linarith)) hrp.le
 have hb4 (bp:0<eb):4*ep≤b∧ep<8/(9*d^2):=by
  obtain ⟨rb,eb'⟩:=brp bp;have h0:=h0';dsimp [r0,q5R] at h0;rw [rb] at h0;have h4:4*ep≤b:=by
   by_cases h2:2≤K
   · have k2:=q52 h2 hk
     have c2:(4+1/k)*(4/(3*d^2))≤1/2:=by field_simp;nlinarith only [k2,de,q50 (k-2)]
     linarith [q5Z pd (by positivity:0<4+1/k),eb'▸bl,show ep/k=1/k*ep by ring]
   · obtain rfl:K=1:=by omega
     subst hk;norm_num [d] at ph pd h0 c9 bl;rw [eb'] at bl;have c1:27/2*q5M ep b≤1:=by
       have i1:=q5Y c9.le (rb▸pp:0≤q5M ep b);have i2:=q51 cp.le pi
       have i3:27/2*m*q5M ep b≤4*(c*q5M ep b):=by dsimp [m,c] at i1 ⊢;linarith [i1]
       have i4:4*(c*(q5M em rm+q5M ep b))≤m:=by dsimp [m,c] at h0 ⊢;linarith [h0]
       exact le_of_mul_le_mul_right (show 27/2*q5M ep b*m≤1*m by
        linarith [i2,i3,i4]) mp
     rw [q5M,← mul_div_assoc,div_le_one hb] at c1;nlinarith only [c1,bl,rb▸ph,pd,p0,hb]
  refine ⟨h4,(lt_div_iff₀ (by positivity)).mpr ?_⟩
  have:=(lt_div_iff₀ dp).mp (show 27/8*d*m*ep<3*m/d by
   nlinarith only [h0,q5a p0 hb (b:=3) (by linarith),c9,pi,bp,bep,mul_pos dp mp])
  nlinarith only [this,mp,dp]
 set X:=if K=1∧b<2/3 then 4/5*eb else 0;have ek:m*(10*b*eb+4*ep+X)+9/4*d*m*em≤4*r0:=by
  have c2:10*b*eb+4*ep+X≤9/2*d*q5M ep rp:=by
   rcases eq_or_lt_of_le b0 with bz|bp
   · simp only [X,← bz,mul_zero,add_zero,zero_add,ite_self]
     nlinarith only [q5a p0 hrp (b:=2) (by linarith),k1,de,p0,pp]
   · obtain ⟨rb,eb'⟩:=brp bp;obtain ⟨h4,h8⟩:=hb4 bp
     rw [q5M,rb,eb',← mul_div_assoc,le_div_iff₀ hb];have mz:=(q54 pm).resolve_left (by linarith)
     have b3:b<3/4:=by linarith [show 1/4≤a by nlinarith only [va0,a0,am,mz,k1]]
     by_cases e1:K=1
     · subst e1;subst hk;dsimp [X];rw [eb'] at bl ⊢;norm_num [d] at h8 bl ⊢
       split_ifs with h2<;>[nlinarith only [p0,show 0<(87/10-10*b)*b-27/2*ep by
        nlinarith only [bl,h2,h8]];nlinarith only [p0,show 0<(19/2-10*b)*b -
        27/2*ep by nlinarith only [h2,b3,h8]]]
     · have d5:5≤d:=by linarith [q52 (by omega) hk]
       rw [show X=0 from if_neg fun h=>e1 h.1,add_zero]
       nlinarith only [p0,show (10*b+4)*b<27/8*d*b by nlinarith only [d5,b3,hb],
        show 27/8*d*b≤9/2*d*(b-ep) by nlinarith only [h4,d5]]
  dsimp [r0,q5R];linarith [q5Y c9.le (add_nonneg pi pp),
   q5X (q5a m0 hrm (b:=2) (by linarith)) (mul_pos dp mp).le,q5X c2 mp.le]
 set U:=5*a*up/m;have u0:0≤U:=by positivity
 have ul (v3:va≤3/5):81/32*d*a*max 0 (d*x-2*ea-r)≤U:=by
  by_cases sp:d*x-2*ea-r≤0; · rw [max_eq_left sp,mul_zero];exact u0
  push Not at sp;rw [max_eq_right sp.le];have fc:9/20*b≤1-va-r:=by
   by_cases e1:K=1
   · subst e1;subst hk;norm_num [d,o] at sh be pd sp ⊢;linarith
   · have k2:=q52 (by omega) hk
     have dk:d*(eb/k)≤2/15:=(q5X (q5J (bep.trans pd.le) (by positivity)) dp.le).trans
      (by field_simp;nlinarith only [k2,de])
     have h':=q5X sh dp.le;rw [show d*(1/(2*d)+eb/k)=1/2+d*(eb/k) by field_simp] at h'
     have xp:0<x:=by nlinarith only [sp,a0,hr,dp]
     have kd:2/5≤k/d:=q5V (by norm_num) dp (by linarith [k2,de]);have od:o=k/d:=rfl
     nlinarith only [v3,be,od,h',dk,xp,kd,hr,b0,k2,de]
  have c1:81/160*d*m*(d*x-2*ea-r)≤up:=by
   dsimp [up];rw [max_eq_right sp.le,max_eq_right (by linarith),le_div_iff₀ hb]
   nlinarith only [q5X fc (q51 cp.le sp.le),q5Y c9.le (q51 sp.le (by positivity:0≤9/20*b))]
  dsimp [U];rw [le_div_iff₀ mp];nlinarith only [c1,ha]
 set sb:=if B then r-2*max 0 (x+r-em+eb-1/(2*d)) else 0
 suffices cr:4*(x+sb-em)+10*d*x^2+10*k*r*(2*x+r-(k+1)/d)+r/d-10*a*ea-10*a*max 0 (va-1/2) <
     20/3*k*b*(vb-o)^2+9/4*d*em+X+U by
  have ln:5*a*(va-o)+5*b*(vb-o)=10*d*x^2+10*k*r*(2*x+r-(k+1)/d)-10*a*ea+10*b*eb:=by
   rw [ve,we,ae,be];dsimp [o,d];field_simp;ring
  have qu:q5Q k u≤m*(x+sb-em+ep):=(sub_le_self _ (by positivity)).trans (q5X (by
   cases B<;>simp only [u,sb,↓reduceIte,Bool.false_eq_true]
   · linarith [q57 (a+ep-em) (1-(a+ep-em)),ae]
   · have eu:1-b+ep-em=o+x+r-em+eb:=by rw [md.2.2.1,be];ring
     have oh:o-1/2 = -(1/(2*d)):=by dsimp [o,d];field_simp;ring
     rw [q5r,eu,show o+x+r-em+eb-1/2=x+r-em+eb-1/(2*d) by
      linarith [oh]]
     linarith) mp.le)
  have qa:5*a*q5Q k va≤5*a*(m*(va-o-2*max 0 (va-1/2))) :=
   q5X ((sub_le_self _ (by positivity)).trans_eq (by rw [q5r])) (by positivity)
  have qb:5*b*q5Q k vb≤5*b*(m*(vb-o)-4/3*k*m*(vb-o)^2):=q5X (by
   have i1:=(q5i k1 vb).1;have i2:=q5Y cb.2.2.2.2.2.1.le (q50 (vb-o));dsimp [m]
   have e3:2/3*(1/(2*(k+1)^2)*(vb-o)^2)=(vb-o)^2/(3*(k+1)^2):=by field_simp
   have e4:2/3*(2*k*q5S k*(vb-o)^2)=4/3*k*q5S k*(vb-o)^2:=by ring
   linarith [i1,i2,e3,e4]) (by positivity)
  have um:m*U=5*a*up:=mul_div_cancel₀ _ mp.ne';have rm:m*(r/d)=5*(r*(m/(5*d))):=by ring_nf
  linarith [q5Z cr mp,congrArg (m * ·) ln,qu,ek,qa,qb,um,rm]
 exact q5va hK hk rfl rfl ha hb hr a0 b0 m0 am ve we ae be va0 bl sh
  (fun bp=>⟨bep.trans_lt (hb4 bp).2,(q54 pm).resolve_left (by linarith)⟩)
  u0 ul rfl B rfl

private lemma q5Cc {q rA rB e f u vs vA vB ps U : ℝ} (hq : 0 < q) (hrA : 0 < rA) (hrB : 0 < rB)
 (he0 : 0 ≤ e) (hf0 : 0 ≤ f) (heq : e ≤ q) (hfh : 2 * f ≤ rA) (hU0 : 0 ≤ U) (hUc : q * U ≤
 q * (ps / q5K 1))
 (hlt : 4 * (u - 1 / 3) + 5 * (q * (vs - 1 / 3) + rA * (vA - 1 / 3) + rB * (vB - 1 / 3)) -
 10 * q * max 0 (vs - 1 / 2) - 8 * max 0 (u - 1 / 2) -
 5 / 2 * (rA * max 0 (vA - 1 / 2) + rB * max 0 (vB - 1 / 2)) <
 5 * q * (2196 / 1000) * (min vs (1 - vs) - 1 / 3) ^ 2 +
 4 * (2196 / 1000) * (min u (1 - u) - 1 / 3) ^ 2 +
 549 / 50 * (rA * (vA - 1 / 3) ^ 2 + rB * (vB - 1 / 3) ^ 2) +
 4 * (3393 / 1000) * (q5M e q + q5M f rA) + 5 * q * (3393 / 1000) * U) :
 4*(q5Q 1 u-q5R (q5K 1) q rA e f)+5*(q*(q5Q 1 vs-ps)+rA*q5Q 1 vA+rB*q5Q 1 vB)<0 := by
 have cp:0<q5K 1:=q5y;have mp:0<q5S 1:=binarySlope_pos le_rfl
 have ⟨mc,mQ⟩:=q5e.2.2.2.2.2.2.2.2;have qs (v):q5Q 1 v≤q5S 1*(v-1/3-2*max 0 (v-1/2)) -
     2196/1000*q5S 1*(min v (1-v)-1/3)^2:=by
  unfold q5Q;norm_num;linarith [q5Y mQ.le (q50 (min v (1-v)-1/3)),
   congrArg (q5S 1 * ·) (q5r v (1/3))]
 have E0:0≤q5M e q+q5M f rA:=by
  simp only [q5M];exact add_nonneg (q53 (q51 he0 (by linarith)) hq.le)
   (q53 (q51 hf0 (by linarith)) hrA.le)
 have p1:=q5X hUc cp.le;rw [show q5K 1*(q*(ps/q5K 1))=q*ps by field_simp] at p1
 unfold q5R;linarith [q5Z hlt mp,qs u,q5X (qs vs) hq.le,q5X (q5i le_rfl vA).2 hrA.le,
  q5X (q5i le_rfl vB).2 hrB.le,q5Y mQ.le (by positivity:0≤rA*(vA-1/3)^2 +
  rB*(vB-1/3)^2),q5Y mc.le E0,p1,q5Y mc.le (q51 hq.le hU0)]

private lemma q5Cu (c m v : ℝ) : c*(v-1/3)^2+(m-2/3*c)*max 0 (v-1/2) =
 m*max 0 (v-1/2)+c*(min v (1-v)-1/3)^2 := by
 by_cases h:v≤1/2
 · rw [max_eq_left (by linarith),min_eq_left (by linarith)];ring
 · rw [max_eq_right (by linarith),min_eq_right (by linarith)];ring

private lemma q5Cv {r v : ℝ} (h8 : 1 ≤ 8 * r) (hv : v ≤ 8 * r - 1) :
 (if v≤1/2 then 549/400*(v-1/3)^2
 else 1647/800*(v-1/3)^2+15/32*(v-1/2))≤5/2*(r*max 0 (v-1/2))+549/50*(r*(v-1/3)^2) := by
 split_ifs with h
 · have:=le_max_left 0 (v-1/2);nlinarith only [h8,q50 (v-1/3),this]
 · rw [max_eq_right (by linarith)]
   have r3:3/16<r:=by linarith [h,hv]
   nlinarith only [r3,h,q50 (v-1/3)]

private noncomputable abbrev q5Cj (v : ℝ) : ℝ :=
 if v-1≤1/2 then 549/400*(v-4/3)^2 else 1647/800*(v-4/3)^2+15/32*(v-3/2)

private lemma q5Cw (v : ℝ) : 549/400*(v-4/3)^2≤q5Cj v := by
 dsimp only [q5Cj];split_ifs with h<;>[exact le_rfl;nlinarith only [h,q50 (v-4/3)]]

private lemma q5Ck {q a e f : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) (ef : e * f = 0) (f6 : f ≤ 1 / 16)
 (h1 : 1 ≤ 2 * (q + e)) (c2 : a < 2 - 3 * q - 2 * e) :
 4*(2/3-q+e-f)+5*(q*(2*(q+e)-4/3)+a*(4*(2*a-f)-4/3)+(1-q-a)*(8*(1-q-a)-4/3)) <
 549/50*(1/2)*(2*(q+e)-4/3)^2+1098/125*(2/3-q+e-f)^2+q5Cj (4*(2*a-f))+q5Cj (8*(1-q-a)) +
 3393/250*(e-2*e^2+f-8*f^2)+3393/100*((2*(q+e)-1)*(1-q-a-(2*(q+e)-1))) := by
 dsimp only [q5Cj];rcases q54 ef with rfl|rfl
 · simp only [mul_zero,zero_pow two_ne_zero,add_zero,zero_add,sub_zero] at c2 h1 ⊢
   split_ifs with a5 b5 b5
   · linarith only [c2,a5,b5,f6]
   · nlinarith only [c2,h1,a5,hf,f6]
   · nlinarith only [c2,h1,b5,hf,f6]
   · nlinarith only [c2,h1,a5,b5,hf,f6]
 · simp only [zero_pow two_ne_zero,mul_zero,add_zero,sub_zero];split_ifs with a5 b5 b5
   · linarith only [c2,a5,b5,he]
   · nlinarith only [c2,h1,a5,he]
   · nlinarith only [c2,h1,b5,he]
   · nlinarith only [c2,h1,a5,b5,he]

private lemma q5Ch {q a f : ℝ} (hf : 0 ≤ f) (f6 : f ≤ 1 / 16) (l1 : 0 < 2 - 3 * q)
 (l2 : 2 - 3 * q ≤ a) :
 4*(2/3-q-f)+5*(q*(2*q-4/3)+a*(4*(2*a-f)-4/3)+(1-q-a)*(8*(1-q-a)-4/3)) <
 549/50*(1/2)*(2*q-4/3)^2+1098/125*(2/3-q-f)^2 +
 q5Cj (4*(2*a-f)) +
 q5Cj (8*(1-q-a)) +
 3393/250*(f-8*f^2)+3393/200*(3/2*((2-3*q)*(a-(2-3*q)))) := by
 dsimp only [q5Cj];split_ifs with a5 b5 b5
 · nlinarith only [l1,a5,b5,hf,f6,q50 (2*a+q-f/2-1)]
 · nlinarith only [l1,l2,a5,b5,hf,f6]
 · nlinarith only [l1,l2,a5,b5,hf,f6]
 · nlinarith only [l2,a5,b5,hf]

private lemma q5Ci {q a e : ℝ} (he : 0 ≤ e) (e9 : e ≤ 99 / 1000) (l1 : 0 < 2 - 3 * q - 2 * e)
 (l2 : 2 - 3 * q - 2 * e ≤ a) :
 4*(2/3-q+e)+5*(q*(2*(q+e)-4/3)+a*(4*(2*a)-4/3)+(1-q-a)*(8*(1-q-a)-4/3)) <
 549/50*(1/2)*(2*(q+e)-4/3)^2+1098/125*(2/3-q+e)^2 +
 q5Cj (4*(2*a)) +
 q5Cj (8*(1-q-a)) +
 3393/250*(e-2*e^2)+3393/200*(3/2*((2-3*q-2*e)*(a-(2-3*q-2*e)))) := by
 dsimp only [q5Cj];split_ifs with a5 b5 b5
 · nlinarith only [l1,a5,b5,he,q50 (2*a+q-1)]
 · nlinarith only [l1,l2,a5,b5,he]
 · nlinarith only [l1,l2,a5,b5,he]
 · nlinarith only [l1,l2,a5,b5,he,e9]

private lemma q5Ca {q a b e f : ℝ} (hq : 0 < q) (hA : 0 < a) (hB : 0 < b) (hs : q + a + b = 1)
 (he : 0 ≤ e) (hf : 0 ≤ f) (ef : e * f = 0) (eh : 2 * e ≤ q) (fh : 2 * f ≤ a)
 (ee : e + f < 37 / 250) (h9 : 1 / 2 < q → f = 0 → e < 99 / 1000)
 (nq : ¬ (q = 2 / 3 ∧ a = b ∧ e = 0 ∧ f = 0)) (hv : 1 ≤ 2 * (q + e) ∧ 2 * (q + e) < 2)
 (hz : 1 ≤ 4 * (2 * a - f) ∧ 4 * (2 * a - f) < 2 ∧ 1 ≤ 8 * b ∧ 8 * b < 2) :
 ∃ U : ℝ, 0≤U∧U≤q5P (q5K 1) b a q (2*(q+e)-1)/q5K 1 ∧
 4*(1-q+e-f-1/3)+5*(q*(2*(q+e)-4/3)+a*(4*(2*a-f)-4/3)+b*(8*b-4/3))-10*q*max 0 (2*(q+e)-3/2) -
 8*max 0 (1-q+e-f-1/2) -
 5/2*(a*max 0 (4*(2*a-f)-3/2)+b*max 0 (8*b-3/2))<549/50*q*(min (2*(q+e)-1) (2-2*(q+e))-1/3)^2 +
 1098/125*(min (1-q+e-f) (q-e+f)-1/3)^2+549/50*(a*(4*(2*a-f)-4/3)^2+b*(8*b-4/3)^2) +
 3393/250*(e*(q-e)/q+f*(a-f)/a)+3393/200*q*U := by
 have cp:0<q5K 1:=q5y
 have pp:=q5c (v:=2*(q+e)-1) cp hB hA hq (by linarith) (by linarith [hv.1]) (by linarith [hv.2])
 set s:=2-3*q-2*e
 set U:=if 0<s∧s≤a then s*(a-s)/a else if a<s then (2*(q+e)-1)*(b-(2*(q+e)-1))/b else 0
 have u0:0≤U:=by
  dsimp only [U];split_ifs with c1 c2
  · exact q53 (q51 c1.1.le (by linarith)) hA.le
  · exact q53 (q51 (by linarith) (by dsimp [s] at c2;linarith)) hB.le
  · exact le_rfl
 refine ⟨U,u0,?_,?_⟩
 · dsimp only [U];split_ifs with c1 c2
   · rw [le_div_iff₀ cp,pp.2.2.1 (by dsimp [s] at c1;linarith) (by dsimp [s] at c1;linarith)]
     exact le_of_eq (by dsimp only [s];rw [show b=1-q-a by linarith only [hs]];ring)
   · rw [le_div_iff₀ cp];refine le_of_mul_le_mul_left (le_of_eq ?_) hB
     rw [← mul_assoc,mul_div_cancel₀ _ hB.ne',pp.2.1 (by dsimp [s] at c2;linarith)];ring
   · exact q53 pp.1 cp.le
 · clear cp pp
   have ql:213/500<q:=by linarith only [hs,hz.2.1,hz.2.2.2,ee,he]
   have e9:e≤99/1000:=by
    rcases eq_or_lt_of_le he with rfl|ep; · norm_num
    have fz:=(q54 ef).resolve_left ep.ne'
    exact (h9 (by linarith only [hs,hz.2.1,hz.2.2.2,fz]) fz).le
   have pe:e-2*e^2≤e*(q-e)/q:=by
    rcases eq_or_lt_of_le he with rfl|ep; · simp
    have fz:=(q54 ef).resolve_left ep.ne'
    rw [le_div_iff₀ hq];nlinarith only [hs,hz.2.1,hz.2.2.2,fz,q50 e]
   have pf1:f/2≤f*(a-f)/a:=(le_div_iff₀ hA).mpr (by nlinarith only [hf,fh])
   have pf2:f-8*f^2≤f*(a-f)/a:=(le_div_iff₀ hA).mpr (by nlinarith only [hz.1,hf,q50 f])
   have qu:1098/125*(2/3-q+e-f)^2≤8*max 0 (1-q+e-f-1/2)+1098/125*(min (1-q+e-f) (q-e+f)-1/3)^2:=by
    have:=q5Cu (1098/125) 8 (1-q+e-f)
    rw [show 1-(1-q+e-f)=q-e+f by ring,show 1-q+e-f-1/3=2/3-q+e-f by ring] at this
    linarith only [this,le_max_left 0 (1-q+e-f-1/2)]
   have ga:=q5Cv (r:=a) (v:=4*(2*a-f)-1) (by linarith only [hz.1,hf]) (by linarith only [hf])
   have gb:=q5Cv (r:=b) (v:=8*b-1) hz.2.2.1 le_rfl;have q2s:0<s→1/2≤q:=fun _=>by
    rcases eq_or_ne e 0 with rfl|nz; · linarith only [hv.1]
    linarith only [hs,hz.2.1,hz.2.2.2,(q54 ef).resolve_left nz]
   have qvs (c:ℝ) (hc:c≤q) (h5:2*c*(549/50)≤30*c) (h2:1/2≤q∨c≤1/2) :
    549/50*c*(2*(q+e)-4/3)^2≤10*q*max 0 (2*(q+e)-3/2) +
    549/50*q*(min (2*(q+e)-1) (2-2*(q+e))-1/3)^2:=by
    have m5:10*c*max 0 (2*(q+e)-3/2)≤10*q*max 0 (2*(q+e)-3/2):=by
     by_cases h:2*(q+e)-3/2≤0; · rw [max_eq_left h,mul_zero,mul_zero]
     have:1/2≤q:=h2.elim id fun _=>by linarith only [h,eh]
     nlinarith only [hc,this,le_max_left 0 (2*(q+e)-3/2)]
    have id:=q5Cu (549/50*c) (10*c) (2*(q+e)-1)
    rw [show 1-(2*(q+e)-1)=2-2*(q+e) by ring,show 2*(q+e)-1-1/3=2*(q+e)-4/3 by ring,
     show 2*(q+e)-1-1/2=2*(q+e)-3/2 by ring] at id
    nlinarith only [id,m5,hc,h5,q50 (min (2*(q+e)-1) (2-2*(q+e))-1/3),le_max_left 0 (2*(q+e)-3/2)]
   set G:=3393/250*(e-2*e^2+max (f/2) (f-8*f^2))
   have hG:G≤3393/250*(e*(q-e)/q+f*(a-f)/a):=by dsimp [G];linarith only [pe,max_le pf1 pf2]
   suffices lt:4*(2/3-q+e-f)+5*(q*(2*(q+e)-4/3)+a*(4*(2*a-f)-4/3)+b*(8*b-4/3)) <
    549/50*(if 0<s then 1/2 else 213/500)*(2*(q+e)-4/3)^2+1098/125*(2/3-q+e-f)^2 +
    q5Cj (4*(2*a-f)) +
    q5Cj (8*b) +
    G+3393/200*(q*U) by
    have qv:549/50*(if 0<s then 1/2 else 213/500)*(2*(q+e)-4/3)^2 ≤
     10*q*max 0 (2*(q+e)-3/2)+549/50*q*(min (2*(q+e)-1) (2-2*(q+e))-1/3)^2:=by
     split_ifs with sp
     · exact qvs (1/2) (q2s sp) (by norm_num) (Or.inl (q2s sp))
     · exact qvs (213/500) ql.le (by norm_num) (Or.inr (by norm_num))
    simp only [show 4*(2*a-f)-1-1/3=4*(2*a-f)-4/3 by ring,
     show 4*(2*a-f)-1-1/2=4*(2*a-f)-3/2 by ring,show 8*b-1-1/3=8*b-4/3 by ring,
     show 8*b-1-1/2=8*b-3/2 by ring] at ga gb
    dsimp only [q5Cj] at lt;linarith only [lt,qv,qu,ga,gb,hG,
     show 1-q+e-f-1/3=2/3-q+e-f by ring,
     show 3393/200*(q*U)=3393/200*q*U by ring]
   have rb:b=1-q-a:=by linarith only [hs]
   by_cases f6:f≤1/16;swap
   · have ez:e=0:=(q54 ef).resolve_right (by linarith only [f6])
     have g1:3393/500*f≤G:=by dsimp only [G];rw [ez];linarith only [le_max_left (f/2) (f-8*f^2)]
     have cq:549/50*(213/500:ℝ)≤549/50*(if 0<s then 1/2 else 213/500):=by split_ifs<;>norm_num
     have h0:4*(2/3-q-f)+5*(q*(2*q-4/3)+a*(4*(2*a-f)-4/3)+(1-q-a)*(8*(1-q-a)-4/3)) <
      549/50*(213/500)*(2*q-4/3)^2+1098/125*(2/3-q-f)^2+549/400*(4*(2*a-f)-4/3)^2 +
      549/400*(8*(1-q-a)-4/3)^2+3393/500*f:=by
      nlinarith only [f6,q50 (2*a+q-212/299*f-1),q50 (q+160900/258837*f-160058/258837)]
     have uw:=q51 hq.le u0;have p1:=q5Cw (4*(2*a-f));have p2:=q5Cw (8*(1-q-a))
     have qm:=q5Y cq (q50 (2*q-4/3));subst ez rb;simp only [add_zero]
     linarith only [h0,g1,p1,p2,uw,qm]
   have g2:3393/250*(e-2*e^2+f-8*f^2)≤G:=by
    dsimp only [G];linarith only [le_max_right (f/2) (f-8*f^2)]
   refine lt_of_lt_of_le ?_ (add_le_add_left (add_le_add_right g2 _) _)
   clear G g2 hG pe pf1 pf2 qu ga gb qvs u0;by_cases c1:0<s∧s≤a
   · rw [show U=s*(a-s)/a from if_pos c1,if_pos c1.1,rb]
     have sn:0≤s*(a-s):=q51 c1.1.le (by linarith only [c1.2])
     have:3*(s*(a-s))≤s*(a-s)/a:=(le_div_iff₀ hA).mpr (by nlinarith only [sn,hz.2.1,ee,he])
     refine lt_of_lt_of_le ?_ (add_le_add_right (show 3393/200*(3/2*(s*(a-s))) ≤
      3393/200*(q*(s*(a-s)/a)) by nlinarith only [this,q2s c1.1,q53 sn hA.le]) _)
     obtain ⟨l1,l2⟩:=c1;dsimp only [s] at l1 l2 ⊢;rcases q54 ef with rfl|rfl
     · simp only [mul_zero,zero_pow two_ne_zero,add_zero,zero_add,sub_zero] at l1 l2 ⊢
       exact q5Ch hf f6 l1 l2
     · simp only [zero_pow two_ne_zero,mul_zero,add_zero,sub_zero];exact q5Ci he e9 l1 l2
   · by_cases c2:a<s
     · have sp:0<s:=hA.trans c2
       rw [show U=(2*(q+e)-1)*(b-(2*(q+e)-1))/b by dsimp [U];rw [if_neg c1,if_pos c2],if_pos sp]
       have sn:0≤(2*(q+e)-1)*(b-(2*(q+e)-1)):=
        q51 (by linarith only [hv.1]) (by dsimp [s] at c2;linarith only [c2,hs])
       have:4*((2*(q+e)-1)*(b-(2*(q+e)-1)))≤(2*(q+e)-1)*(b-(2*(q+e)-1))/b:=
        (le_div_iff₀ hB).mpr (by nlinarith only [sn,hz.2.2.2])
       have up:3393/100*((2*(q+e)-1)*(1-q-a-(2*(q+e)-1))) ≤
        3393/200*(q*((2*(q+e)-1)*(b-(2*(q+e)-1))/b)):=by
        rw [← rb];nlinarith only [this,q2s sp,q53 sn hB.le]
       refine lt_of_lt_of_le ?_ (add_le_add_right up _);rw [rb]
       exact q5Ck he hf ef f6 hv.1 c2
     · have sn:2-3*q-2*e≤0:=le_of_not_gt fun p=>c1 ⟨p,le_of_not_gt c2⟩
       rw [show U=0 by dsimp [U];rw [if_neg c1,if_neg c2],
        if_neg (show ¬ 0<s by dsimp [s];linarith only [sn]),mul_zero,mul_zero,add_zero,rb]
       suffices 4*(2/3-q+e-f)+5*(q*(2*(q+e)-4/3)+a*(4*(2*a-f)-4/3)+(1-q-a)*(8*(1-q-a)-4/3)) <
        549/50*(213/500)*(2*(q+e)-4/3)^2+1098/125*(2/3-q+e-f)^2+549/400*(4*(2*a-f)-4/3)^2 +
        549/400*(8*(1-q-a)-4/3)^2+3393/250*(e-2*e^2+f-8*f^2) by
        linarith only [this,q5Cw (4*(2*a-f)),q5Cw (8*(1-q-a))]
       have nt (z1:e=0) (z2:f=0):0<(q-2/3)^2+(2*a+q-1)^2:=by
        by_contra z;have s1:=q50 (q-2/3);have s2:=q50 (2*a+q-1)
        exact nq ⟨by nlinarith only [z,s1,s2],by nlinarith only [z,hs,s1,s2],z1,z2⟩
       have q2:=q50 (q-2/3);rcases q54 ef with rfl|rfl
       · simp only [mul_zero,zero_pow two_ne_zero,add_zero,zero_add,sub_zero] at sn ⊢
         rcases eq_or_lt_of_le hf with rfl|fp
         · nlinarith only [nt rfl rfl,sn]
         · nlinarith only [fp,sn,f6,q50 (2*a+q-212/299*f-1),q2]
       · simp only [zero_pow two_ne_zero,mul_zero,add_zero,sub_zero]
         rcases eq_or_lt_of_le he with rfl|ep
         · nlinarith only [nt rfl rfl,sn]
         · nlinarith only [ep,sn,e9,q50 (2*a+q-1),q2]

private lemma q5Cf {q a f : ℝ} (hf : 0 ≤ f) (fh : 2 * f ≤ a) (r6 : 1 / 6 ≤ a) (r4 : a < 1 / 4)
 (hc : ¬ (0 < 3 * q - 1 ∧ 3 * q - 1 ≤ a)) :
 4*(q+f-1/3)+5*(q*(2*(2*q)-4/3)+a*(4*(a+f)-4/3)+(1-q-a)*(4*(1-q-a)-4/3))<549/200*(2*(2*q)-4/3)^2 +
 1098/125*(q+f-1/3)^2+549/50*(8/3)*(a+f-1/3)^2+1098/25*(1-q-a-1/3)^2 +
 (if 2*(2*q)-3/2≤0 then 0 else (10*q-183/100)*(2*(2*q)-3/2)) +
 (if f≤1/12 then 0 else if q+f-1/2≤0 then 0 else 268/125*(q+f-1/2)) +
 (if 4*(1-q-a)-3/2≤0 then 0 else 15/16*(4*(1-q-a)-3/2)) +
 3393/250*(if f≤1/12 then f-6*f^2 else (a+f)/6) := by
 by_cases s0:3*q-1≤0
 · rw [if_pos (by linarith only [s0])];by_cases f1:f≤1/12
   · rw [if_pos f1,if_pos f1,if_neg (by linarith only [s0,r4])];nlinarith only [s0,hf,f1,r4]
   · rw [if_neg f1,if_neg f1,if_pos (by linarith only [s0,fh,r4]),if_neg (by linarith only [s0,r4])]
     nlinarith only [s0,fh,r4]
 · have sr:a<3*q-1:=lt_of_not_ge fun h=>hc ⟨by linarith only [s0],h⟩
   rw [if_neg (by linarith only [sr,r6])];by_cases f1:f≤1/12
   · rw [if_pos f1,if_pos f1];split_ifs with b5
     · nlinarith only [b5,sr,hf,f1,r4]
     · nlinarith only [b5,sr,hf,f1,r6]
   · rw [if_neg f1,if_neg f1];split_ifs with u5 b5 b5<;>nlinarith only [u5,b5,sr,f1,fh]

private lemma q5Ce {q a f : ℝ} (hf : 0 ≤ f) (fh : 2 * f ≤ a) (r6 : 1 / 6 ≤ a) (r4 : a < 1 / 4) :
 4*(q+f-1/3)+5*(q*(2*(2*q)-4/3)+a*(4*(a+f)-4/3)+(1-q-a)*(4*(1-q-a)-4/3))<549/200*(2*(2*q)-4/3)^2 +
 1098/125*(q+f-1/3)^2+549/50*(8/3)*(a+f-1/3)^2+1098/25*(1-q-a-1/3)^2 +
 (if 2*(2*q)-3/2≤0 then 0 else (10*q-183/100)*(2*(2*q)-3/2)) +
 (if f≤1/12 then 0 else if q+f-1/2≤0 then 0 else 268/125*(q+f-1/2)) +
 (if 4*(1-q-a)-3/2≤0 then 0 else 15/16*(4*(1-q-a)-3/2)) +
 3393/250*(if f≤1/12 then f-6*f^2 else (a+f)/6) +
 (if 0<3*q-1∧3*q-1≤a then 3393/150*((3*q-1)*(a-(3*q-1)))
 else 0) := by
 by_cases hc:0<3*q-1∧3*q-1≤a;swap
 · rw [if_neg hc,add_zero];exact q5Cf hf fh r6 r4 hc
 rw [if_pos hc];by_cases f1:f≤1/12
 · rw [if_pos f1,if_pos f1];by_cases v5:2*(2*q)-3/2≤0
   · rw [if_pos v5,if_neg (by linarith only [v5,r4])];nlinarith only [v5,hc.1,hf,f1,r4]
   · rw [if_neg v5];split_ifs with b5<;>nlinarith only [v5,b5,hc.2,hf,f1,r4]
 · rw [if_neg f1,if_neg f1];by_cases v5:2*(2*q)-3/2≤0
   · rw [if_pos v5,if_pos (by linarith only [v5,fh,r4]),if_neg (by linarith only [v5,r4])]
     nlinarith only [v5,hc.1,f1,fh,r4]
   · rw [if_neg v5];split_ifs with u5 b5 b5<;>nlinarith only [v5,u5,b5,hc.2,f1,fh]

private lemma q5Cd {q a e f : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) (ef : e * f = 0) (fh : 2 * f ≤ a)
 (r4 : 1 / 4 ≤ a) (r4b : 1 ≤ 4 * (1 - q - a)) (h1 : 0 < 3 * q - 1 - 2 * e)
 (h2 : 3 * q - 1 - 2 * e ≤ a) :
 4*(q-e+f-1/3)+5*(q*(2*(2*q-e)-4/3)+a*(4*(a+f)-4/3) +
 (1-q-a)*(4*(1-q-a)-4/3))<549/200*(2*(2*q-e)-4/3)^2+1098/125*(q-e+f-1/3)^2+1098/25*(a+f-1/3)^2 +
 1098/25*(1-q-a-1/3)^2+(if 2*(2*q-e)-3/2≤0 then 0 else (10*q-183/100)*(2*(2*q-e)-3/2)) +
 (if 4*(1-q-a)-3/2≤0 then 0 else 15/16*(4*(1-q-a)-3/2)) +
 (3393/500*e+3393/250*(if f≤1/8 then f-4*f^2 else f/2))+3393/250*((3*q-1-2*e)*(a-(3*q-1-2*e))) := by
 have kb:0 ≤ if 4*(1-q-a)-3/2≤0 then (0:ℝ) else 15/16*(4*(1-q-a)-3/2):=by
  split_ifs with h<;>[exact le_rfl;linarith only [h]]
 rcases q54 ef with rfl|rfl
 · simp only [mul_zero,zero_add,sub_zero] at h1 h2 ⊢
   by_cases f9:f≤1/9
   · rw [if_pos (by linarith only [f9]:f≤1/8)]
     refine lt_of_lt_of_le ?_ (add_le_add_left (add_le_add_left (add_le_add_right kb _) _) _)
     have s1:=q50 (2*a+q+7/5*f-1);split_ifs with v5
     · nlinarith only [v5,h1,hf,f9,r4,s1]
     · nlinarith only [v5,h2,hf,f9,r4,s1]
   · by_cases v5:2*(2*q)-3/2≤0
     · rw [if_pos v5];by_cases f8:f≤1/8
       · rw [if_pos f8];split_ifs with b5<;>nlinarith only [v5,b5,h1,f9,f8,r4]
       · rw [if_neg f8];split_ifs with b5<;>nlinarith only [v5,b5,h1,f8,fh]
     · rw [if_neg v5,if_pos (by linarith only [v5,r4])];by_cases f8:f≤1/8
       · rw [if_pos f8];nlinarith only [v5,h2,f9,f8,r4]
       · rw [if_neg f8];nlinarith only [v5,h2,f8,fh]
 · rw [if_pos (by norm_num:(0:ℝ)≤1/8)];simp only [zero_pow two_ne_zero,mul_zero,add_zero,sub_zero]
   refine lt_of_lt_of_le ?_ (add_le_add_left (add_le_add_left (add_le_add_right kb _) _) _)
   split_ifs with v5
   · nlinarith only [v5,h1,he,r4,q50 (2*a+q-1)]
   · nlinarith only [v5,he,r4,r4b]

private lemma q5Cg {q a e f : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) (ef : e * f = 0) (eh : 2 * e ≤ q)
 (fh : 2 * f ≤ a)
 (r4 : 1 / 4 ≤ a) (nt : e = 0 → f = 0 → 0 < (q - 1 / 3) ^ 2 + (2 * a + q - 1) ^ 2)
 (hc : ¬ (0 < 3 * q - 1 - 2 * e ∧ 3 * q - 1 - 2 * e ≤ a)) :
 4*(q-e+f-1/3)+5*(q*(2*(2*q-e)-4/3)+a*(4*(a+f)-4/3) +
 (1-q-a)*(4*(1-q-a)-4/3))<549/200*(2*(2*q-e)-4/3)^2+1098/125*(q-e+f-1/3)^2+1098/25*(a+f-1/3)^2 +
 1098/25*(1-q-a-1/3)^2+(if 2*(2*q-e)-3/2≤0 then 0 else (10*q-183/100)*(2*(2*q-e)-3/2)) +
 (if 4*(1-q-a)-3/2≤0 then 0 else 15/16*(4*(1-q-a)-3/2)) +
 (3393/500*e+3393/250*(if f≤1/8 then f-4*f^2 else f/2)) := by
 have kb:0 ≤ if 4*(1-q-a)-3/2≤0 then (0:ℝ) else 15/16*(4*(1-q-a)-3/2):=by
  split_ifs with h<;>[exact le_rfl;linarith only [h]]
 by_cases s0:3*q-1-2*e≤0
 · rcases q54 ef with rfl|rfl
   · simp only [mul_zero,zero_add,sub_zero] at s0 ⊢;rw [if_pos (by linarith only [s0])]
     rcases eq_or_lt_of_le hf with rfl|fp
     · have h0:=nt rfl rfl;rw [if_pos (by norm_num:(0:ℝ)≤1/8)]
       refine lt_of_lt_of_le ?_ (add_le_add_left (add_le_add_right kb _) _)
       nlinarith only [h0,s0]
     · by_cases f9:f≤1/9
       · rw [if_pos (by linarith only [f9]:f≤1/8)]
         refine lt_of_lt_of_le ?_ (add_le_add_left (add_le_add_right kb _) _)
         nlinarith only [s0,fp,f9,r4,q50 (2*a+q+7/5*f-1)]
       · by_cases f8:f≤1/8
         · rw [if_pos f8];split_ifs with b5<;>nlinarith only [b5,s0,f9,f8,r4]
         · rw [if_neg f8];split_ifs with b5<;>nlinarith only [b5,s0,f8,fh]
   · rw [if_pos (by norm_num:(0:ℝ)≤1/8)];simp only [zero_pow two_ne_zero,mul_zero,add_zero,sub_zero]
     rw [if_pos (by linarith only [s0,eh])]
     refine lt_of_lt_of_le ?_ (add_le_add_left (add_le_add_right kb _) _)
     rcases eq_or_lt_of_le he with rfl|ep
     · nlinarith only [nt rfl rfl,s0]
     · nlinarith only [s0,ep,q50 (2*a+q-1),q50 (q-1/3)]
 · have sr:a<3*q-1-2*e:=lt_of_not_ge fun h=>hc ⟨by linarith only [s0],h⟩
   rw [if_neg (by linarith only [sr,r4,he]),if_pos (by linarith only [sr,r4,he])]
   rcases q54 ef with rfl|rfl
   · simp only [mul_zero,zero_add,sub_zero] at sr ⊢;by_cases f8:f≤1/8
     · rw [if_pos f8];by_cases f9:f≤1/9
       · nlinarith only [sr,hf,f9,r4]
       · have:f/2≤f-4*f^2:=by nlinarith only [f9,f8]
         nlinarith only [this,sr,f9,fh]
     · rw [if_neg f8];nlinarith only [sr,f8,fh]
   · rw [if_pos (by norm_num:(0:ℝ)≤1/8)];simp only [zero_pow two_ne_zero,mul_zero,add_zero,sub_zero]
     nlinarith only [sr,he,r4]

private lemma q5Cb {q a b e f : ℝ} (hq : 0 < q) (hA : 0 < a) (hB : 0 < b) (hs : q + a + b = 1)
 (he : 0 ≤ e) (hf : 0 ≤ f) (ef : e * f = 0) (eh : 2 * e ≤ q) (fh : 2 * f ≤ a)
 (nq : ¬ (q = 1 / 3 ∧ a = b ∧ e = 0 ∧ f = 0)) (hv : 1 ≤ 2 * (2 * q - e) ∧ 2 * (2 * q - e) < 2)
 (hz : 1 ≤ 4 * (a + f) ∧ 4 * (a + f) < 2 ∧ 1 ≤ 4 * b ∧ 4 * b < 2) :
 ∃ U : ℝ, 0≤U∧U≤q5P (q5K 1) q a b (2*(2*q-e)-1)/q5K 1 ∧
 4*(q-e+f-1/3)+5*(q*(2*(2*q-e)-4/3)+a*(4*(a+f)-4/3)+b*(4*b-4/3))-10*q*max 0 (2*(2*q-e)-3/2) -
 8*max 0 (q-e+f-1/2) -
 5/2*(a*max 0 (4*(a+f)-3/2)+b*max 0 (4*b-3/2))<549/50*q*(min (2*(2*q-e)-1) (2-2*(2*q-e))-1/3)^2 +
 1098/125*(min (q-e+f) (1-(q-e+f))-1/3)^2+549/50*(a*(4*(a+f)-4/3)^2+b*(4*b-4/3)^2) +
 3393/250*(e*(q-e)/q+f*(a-f)/a)+3393/200*q*U := by
 have cp:0<q5K 1:=parabCoeff_pos one_pos
 have pp:=q5c (v:=2*(2*q-e)-1) cp hq hA hB hs (by linarith [hv.1]) (by linarith [hv.2])
 set s:=3*q-1-2*e;set U:=if 0<s∧s≤a then s*(a-s)/a else 0;refine ⟨U,by
  dsimp only [U];split_ifs with c
  · exact q53 (q51 c.1.le (by linarith)) hA.le
  · exact le_rfl,?_,?_⟩
 · dsimp only [U];split_ifs with c
   · rw [le_div_iff₀ cp,pp.2.2.1 (by dsimp [s] at c;linarith) (by dsimp [s] at c;linarith),
      show 2*(2*q-e)-1-q=s by dsimp [s];ring,show q+a-(2*(2*q-e)-1)=a-s by dsimp [s];ring]
     ring_nf;exact le_rfl
   · exact q53 pp.1 cp.le
 · clear cp pp;have r6:1/6≤a:=by linarith only [hz.1,fh]
   have q4:1/4≤q:=by linarith only [hv.1,he]
   have qu:=q5Cu (1098/125) 8 (q-e+f)
   have qv:549/200*(2*(2*q-e)-4/3)^2+(10*q-183/100)*max 0 (2*(2*q-e)-3/2) ≤
    10*q*max 0 (2*(2*q-e)-3/2)+549/50*q*(min (2*(2*q-e)-1) (2-2*(2*q-e))-1/3)^2:=by
    have id:=q5Cu (549/200) (10*q) (2*(2*q-e)-1)
    rw [show 1-(2*(2*q-e)-1)=2-2*(2*q-e) by ring,show 2*(2*q-e)-1-1/3=2*(2*q-e)-4/3 by ring,
     show 2*(2*q-e)-1-1/2=2*(2*q-e)-3/2 by ring] at id
    nlinarith only [id,q4,q50 (min (2*(2*q-e)-1) (2-2*(2*q-e))-1/3)]
   have qb:1098/25*(b-1/3)^2≤549/50*(b*(4*b-4/3)^2):=by nlinarith only [hz.2.2.1,q50 (b-1/3)]
   have vb:15/16*max 0 (4*b-3/2)≤5/2*(b*max 0 (4*b-3/2)):=by
    by_cases c:4*b-3/2≤0; · rw [max_eq_left c];norm_num
    nlinarith only [c,le_max_left 0 (4*b-3/2)]
   set Ku:=if q-e+f-1/2≤0 then 0 else 268/125*(q-e+f-1/2)
   set Kb:=if 4*b-3/2≤0 then 0 else 15/16*(4*b-3/2)
   set K:=(if 2*(2*q-e)-3/2≤0 then 0 else (10*q-183/100)*(2*(2*q-e)-3/2))+Ku+Kb
   have hK:K=(10*q-183/100)*max 0 (2*(2*q-e)-3/2)+268/125*max 0 (q-e+f-1/2) +
    15/16*max 0 (4*b-3/2):=by
    have mx (c x:ℝ):(if x≤0 then 0 else c*x)=c*max 0 x:=by
     split_ifs with h<;>[rw [max_eq_left h,mul_zero];rw [max_eq_right (le_of_not_ge h)]]
    dsimp only [K,Ku,Kb];rw [mx,mx,mx]
   set P:=3393/250*(e*(q-e)/q+f*(a-f)/a)
   have p0:2*e≤4*(e*(q-e)/q):=q5a he hq (b:=2) (by linarith only [eh,he])
   have pfn (c:ℝ) (hc:1≤c*a):3393/500*e+3393/250*(f-c*f^2)≤P:=by
    have:f-c*f^2≤f*(a-f)/a:=(le_div_iff₀ hA).mpr (by nlinarith only [hc,q50 f])
    dsimp only [P];linarith only [p0,this]
   suffices lt:4*(q-e+f-1/3)+5*(q*(2*(2*q-e)-4/3)+a*(4*(a+f)-4/3)+b*(4*b-4/3)) <
    549/200*(2*(2*q-e)-4/3)^2+1098/125*(q-e+f-1/3)^2 +
    549/50*(if 1/4≤a then 4 else 8/3)*(a+f-1/3)^2+1098/25*(b-1/3)^2+K+P+3393/200*(q*U) by
    have qa:549/50*(if 1/4≤a then 4 else 8/3)*(a+f-1/3)^2≤549/50*(a*(4*(a+f)-4/3)^2):=by
     split_ifs with h<;>nlinarith only [h,r6,q50 (a+f-1/3)]
    rw [hK] at lt;linarith only [lt,qu,qv,qa,qb,vb,show 0≤5/2*(a*max 0 (4*(a+f)-3/2)) by positivity,
     show (8-2/3*(1098/125))*max 0 (q-e+f-1/2)=268/125*max 0 (q-e+f-1/2) by ring,
     show 5/2*(a*max 0 (4*(a+f)-3/2)+b*max 0 (4*b-3/2)) =
      5/2*(a*max 0 (4*(a+f)-3/2))+5/2*(b*max 0 (4*b-3/2)) by ring,
     show 549/50*(a*(4*(a+f)-4/3)^2+b*(4*b-4/3)^2) =
      549/50*(a*(4*(a+f)-4/3)^2)+549/50*(b*(4*b-4/3)^2) by ring,
     show 3393/200*(q*U)=3393/200*q*U by ring]
   have ku:0≤Ku:=by dsimp [Ku];split_ifs with h<;>[exact le_rfl;linarith only [h]]
   have rb:b=1-q-a:=by linarith only [hs]
   have r4b:=hz.2.2.1;clear hK qu qv qb vb;by_cases r4:1/4≤a
   · have hp:3393/500*e+3393/250*(if f≤1/8 then f-4*f^2 else f/2)≤P:=by
      split_ifs; · exact pfn 4 (by linarith only [r4])
      have:2*f≤4*(f*(a-f)/a):=q5a hf hA (b:=2) (by linarith only [fh,hf])
      dsimp only [P];linarith only [p0,this]
     rw [if_pos r4];dsimp only [K,Kb,U];by_cases hc:0<s∧s≤a
     · rw [if_pos hc]
       have sn:0≤s*(a-s):=q51 hc.1.le (by linarith only [hc.2])
       have:12/5*(s*(a-s))≤s*(a-s)/a:=(le_div_iff₀ hA).mpr
        (by dsimp only [s] at hc;nlinarith only [sn,hs,hc.1,he,r4b])
       have up:3393/250*((3*q-1-2*e)*(a-(3*q-1-2*e)))≤3393/200*(q*(s*(a-s)/a)):=by
        dsimp only [s] at hc this ⊢;nlinarith only [this,sn,hc.1,he]
       have cd:=q5Cd he hf ef fh r4 (rb▸r4b) hc.1 hc.2;rw [← rb] at cd;linarith only [cd,ku,hp,up]
     · rw [if_neg hc,mul_zero,mul_zero,add_zero]
       have cg:=q5Cg (q:=q) (a:=a) he hf ef eh fh r4 (fun z1 z2=>by
        by_contra z;have q1:=q50 (q-1/3);have q2:=q50 (2*a+q-1)
        exact nq ⟨by nlinarith only [z,q1,q2],by nlinarith only [z,hs,q1,q2],z1,z2⟩) hc
       rw [← rb] at cg;linarith only [cg,ku,hp]
   · have ez:e=0:=(q54 ef).resolve_right (by linarith only [r4,hz.1])
     have pf:=pfn 6 (by linarith only [r6]);have h1:=q5Ce (q:=q) hf fh r6 (lt_of_not_ge r4)
     have h2:(if f≤1/12 then 0 else if q+f-1/2≤0 then 0 else 268/125*(q+f-1/2)) ≤
      if q+f-1/2≤0 then 0 else 268/125*(q+f-1/2):=by
      split_ifs with _ u5<;>[exact le_rfl;linarith only [u5];exact le_rfl;exact le_rfl]
     have h3:3393/250*(if f≤1/12 then f-6*f^2 else (a+f)/6)≤P:=by
      split_ifs with f1; · rw [ez,mul_zero,zero_add] at pf;exact pf
      have:(a+f)/6≤f*(a-f)/a:=(le_div_iff₀ hA).mpr (by nlinarith only [f1,r4,fh])
      dsimp only [P];linarith only [p0,he,this]
     have h4:(if 0<3*q-1∧3*q-1≤a then 3393/150*((3*q-1)*(a-(3*q-1))) else 0)≤3393/200*(q*U):=by
      dsimp only [U,s];simp only [ez,mul_zero,sub_zero];split_ifs with hc;swap; · norm_num
      have sn:0≤(3*q-1)*(a-(3*q-1)):=q51 hc.1.le (by linarith only [hc.2])
      have:4*((3*q-1)*(a-(3*q-1)))≤(3*q-1)*(a-(3*q-1))/a:=
       (le_div_iff₀ hA).mpr (by nlinarith only [sn,r4])
      nlinarith only [this,sn,hc.1]
     rw [if_neg r4];dsimp only [K,Ku,Kb];subst ez rb
     simp only [sub_zero];linarith only [h1,h2,h3,h4]

private lemma q5C (A : Bool) {q a b e f : ℝ} (hq : 0 < q) (hA : 0 < a) (hB : 0 < b)
 (hs : q + a + b = 1) (he : 0 ≤ e) (hf : 0 ≤ f) (ef : e * f = 0) (fh : 2 * f ≤ a)
 (eh : 2 * e ≤ q) (ee : e + f < 37 / 250) (h9 : 1 / 2 < q → f = 0 → e < 99 / 1000)
 (nq : ¬ (q = (if A then 1 / 3 else 2 / 3) ∧ a = b ∧ e = 0 ∧ f = 0))
 (hv : 1 ≤ 2 * q5s A 1 q e ∧ 2 * q5s A 1 q e < 2)
 (hz : 1 ≤ 4 * q5A A 1 a f ∧ 4 * q5A A 1 a f < 2 ∧ 1 ≤ 4 * q5B A 1 b ∧ 4 * q5B A 1 b < 2) :
 4*(q5Q 1 (q5u A q e f)-q5R (q5K 1) q a e f)+5*(q*(q5Q 1 (2*q5s A 1 q e-1) -
 (if A then q5P (q5K 1) q a b else q5P (q5K 1) b a q) (2*q5s A 1 q e-1)) +
 a*q5Q 1 (4*q5A A 1 a f-1)+b*q5Q 1 (4*q5B A 1 b-1))<0 := by
 have go {u vs vA vB ps U} (h0:0≤U) (hc:U≤ps/q5K 1)
     (lt:4*(u-1/3)+5*(q*(vs-1/3)+a*(vA-1/3)+b*(vB-1/3)) - 10*q*max 0 (vs-1/2)-8*max 0 (u-1/2) -
       5/2*(a*max 0 (vA-1/2)+b*max 0 (vB-1/2))<549/50*q*(min vs (1-vs)-1/3)^2 +
       1098/125*(min u (1-u)-1/3)^2+549/50*(a*(vA-1/3)^2+b*(vB-1/3)^2) +
       3393/250*(q5M e q+q5M f a)+3393/200*q*U) :=
  q5Cc (u:=u) (vs:=vs) (vA:=vA) (vB:=vB) hq hA hB he hf (by linarith) fh h0
   (q5X hc hq.le) (by
   have e1:5*q*(2196/1000)*(min vs (1-vs)-1/3)^2=549/50*q*(min vs (1-vs)-1/3)^2:=by ring
   have e2:5*q*(3393/1000)*U=3393/200*q*U:=by ring
   have e3:4*(3393/1000)*(q5M e q+q5M f a)=3393/250*(q5M e q+q5M f a):=by ring
   have e4:4*(2196/1000)*(min u (1-u)-1/3)^2=1098/125*(min u (1-u)-1/3)^2:=by ring
   linarith [lt,e1,e2,e3,e4])
 have t2:(1:ℝ)+1=2:=by norm_num
 cases A<;>simp only [q5u,q5s,q5A,q5B,one_mul,t2,↓reduceIte,Bool.false_eq_true] at nq hv hz ⊢
 · rw [show 4*(2*b)=8*b by ring] at hz ⊢
   obtain ⟨U,h0,hc,lt⟩:=q5Ca hq hA hB hs he hf ef eh fh ee h9 nq hv hz;refine go h0 hc ?_
   rw [show 1-(2*(q+e)-1)=2-2*(q+e) by ring,show 1-(1-q+e-f)=q-e+f by ring,
    show 2*(q+e)-1-1/3=2*(q+e)-4/3 by ring,show 2*(q+e)-1-1/2=2*(q+e)-3/2 by ring,
    show 4*(2*a-f)-1-1/3=4*(2*a-f)-4/3 by ring,show 4*(2*a-f)-1-1/2=4*(2*a-f)-3/2 by ring,
    show 8*b-1-1/3=8*b-4/3 by ring,show 8*b-1-1/2=8*b-3/2 by ring,q5M,q5M]
   exact lt
 · obtain ⟨U,h0,hc,lt⟩:=q5Cb hq hA hB hs he hf ef eh fh nq hv hz
   refine go h0 hc ?_
   rw [show 1-(2*(2*q-e)-1)=2-2*(2*q-e) by ring,show 2*(2*q-e)-1-1/3=2*(2*q-e)-4/3 by ring,
    show 2*(2*q-e)-1-1/2=2*(2*q-e)-3/2 by ring,show 4*(a+f)-1-1/3=4*(a+f)-4/3 by ring,
    show 4*(a+f)-1-1/2=4*(a+f)-3/2 by ring,show 4*b-1-1/3=4*b-4/3 by ring,
    show 4*b-1-1/2=4*b-3/2 by ring,q5M,q5M]
   exact lt

private lemma q5De {K : ℕ} {k a f d o S : ℝ} (h2 : 2 ≤ K) (hk : (K : ℝ) = k) (hA : 0 < a)
 (hf : 0 ≤ f) (aS : a ≤ S) (Sp : 0 < S) (ka : 4 * (k + 1) * a < 2 * k + 1 / 5)
 (fd : f < 4 / (3 * d ^ 2)) (de : d = 2 * k + 1) (oe : o = k / d) :
 432*k*a^2*f^2/S≤(12/5*d+20*a)*f∧(10+480/13)*d<72/5*k^3+108/5*k*(k+1)^2*o := by
 have k2:=q52 h2 hk;have dp:0<d:=by linarith
 refine ⟨?_,by
  refine lt_of_mul_lt_mul_right ?_ dp.le
  rw [add_mul (72/5*k^3),oe,show 108/5*k*(k+1)^2*(k/d)*d=108/5*k*(k+1)^2*(k/d*d) by ring,
   div_mul_cancel₀ k dp.ne']
  subst de;have t:0≤k-2:=by linarith [k2]
  have:0<11734/65+94376/65*(k-2)+90292/65*(k-2)^2+2304/5*(k-2)^3+252/5*(k-2)^4:=by positivity
  linarith [this,show 72/5*k^3*(2*k+1)+108/5*k*(k+1)^2*k-(10+480/13)*(2*k+1)^2 =
   11734/65+94376/65*(k-2)+90292/65*(k-2)^2+2304/5*(k-2)^3+252/5*(k-2)^4 by ring]⟩
 have c1:432*k*a^2*f^2/S≤432*k*a*f^2:=(div_le_iff₀ Sp).mpr
  (by nlinarith only [aS,q51 (by positivity:0≤432*k*a) (q50 f)])
 have c3:432*k*(4/(3*d^2))*a≤12/5*d+20*a:=by
  rw [show 432*k*(4/(3*d^2))*a=576*k*a/d^2 by ring,div_le_iff₀ (sq_pos_of_pos dp)]
  rcases eq_or_ne K 2 with rfl|ne; · subst hk;subst de;norm_num at ka ⊢;linarith [hA,ka]
  have k3:3≤k:=hk▸Nat.ofNat_le_cast.mpr (by omega);have d2:49≤d^2:=by nlinarith only [k3,de]
  have d3:343≤d^3:=by nlinarith only [k3,de,d2]
  have da:(576*k-20*d^2)*a≤750*a:=q5Y (by nlinarith only [de,q50 (d-36/5)]) hA.le
  nlinarith only [d3,da,show a<11/20 by nlinarith only [ka,k2]]
 have:=q5Y (q5X fd.le (by positivity:0≤432*k)) (q51 hA.le hf)
 exact c1.trans ((by linarith [this,show 432*k*f*(a*f)=432*k*a*f^2 by ring,
  show 432*k*(4/(3*d^2))*(a*f)=432*k*(4/(3*d^2))*a*f by ring]:
  432*k*a*f^2≤432*k*(4/(3*d^2))*a*f).trans (q5Y c3 hf))

private lemma q5Dc {K : ℕ} {k q a b e f d o S vs vA vB x h : ℝ} (h2 : 2 ≤ K) (hk : (K : ℝ) = k)
 (hq : 0 < q) (hA : 0 < a) (hB : 0 < b) (hs : q + a + b = 1) (he : 0 ≤ e) (hf : 0 ≤ f)
 (ef : e * f = 0) (eh : 2 * e ≤ q) (fh : 2 * f ≤ a) (e2 : e < 1 / 20) (ed : e < 4 / (3 * d ^ 2))
 (f2 : f < 1 / 20) (fd : f < 4 / (3 * d ^ 2)) (ra : k / (4 * (k + 1)) ≤ a) (hv : k ≤
 2 * (k * q + e) ∧ 2 * (k * q + e) < k + 1)
 (hz : k ≤ 4 * ((k + 1) * a - f) ∧ 4 * ((k + 1) * a - f) < 2 * k ∧
 k ≤ 4 * ((k + 1) * b) ∧ 4 * ((k + 1) * b) < 2 * k) (hd : x < 0)
 (vk : 40 * (k + 1) * h ^ 2 - 20 * f ^ 2 / (k + 1) ≤ 27 / 4 * k * (a * b / S * (vA - vB) ^ 2))
 (hd' : d = 2 * k + 1) (ho' : o = k / d) (hS' : S = 1 - q)
 (hvs' : vs = 2 * (k * q + e) - k) (hA' : vA = 4 * ((k + 1) * a - f) - k)
 (hB' : vB = 4 * ((k + 1) * b) - k) (hx' : x = q - (k + 1) / d) (hh' : h = (a - b) / 2) :
 (-4+10*d*x)*x+40*(k+1)*h^2+(4+10*q)*e-(4+20*a)*f -
 10*q*max 0 (vs-1/2)<10*q*k*(min vs (1-vs)-o)^2+27/4*k*((a*(vA-o)+b*(vB-o))^2/S+a*b/S*(vA-vB)^2) +
 24/5*d*(q5M e q+q5M f a)+6*q*d*(q5P (q5K k) b a q vs/q5K k) := by
 subst hd' ho' hS' hvs' hA' hB' hx' hh';set d:=2*k+1;set o:=k/d;set S:=1-q;set vs:=2*(k*q+e)-k
 set vA:=4*((k+1)*a-f)-k;set vB:=4*((k+1)*b)-k;set h:=(a-b)/2;set x:=q-(k+1)/d
 have k2:=q52 h2 hk;have de:d=2*k+1:=rfl;have dp:0<d:=by positivity
 have Sp:0<S:=by linarith
 have cp:0<q5K k:=parabCoeff_pos (by positivity);have qe:q=(k+1)/d+x:=by ring
 have ve:vs=o+2*k*x+2*e:=by
  dsimp [vs,o];rw [qe];refine mul_left_cancel₀ dp.ne' ?_
  have h1:d*((k+1)/d)=k+1:=mul_div_cancel₀ _ dp.ne';have h2':d*(k/d)=k:=mul_div_cancel₀ _ dp.ne'
  linear_combination 2*k*h1-h2' - k*de
 have pp:=q5c (v:=vs) cp hB hA hq (by linarith) (by linarith) (by linarith)
 have up:0≤6*q*d*(q5P (q5K k) b a q vs/q5K k) :=
  q51 (by positivity) (q53 pp.1 cp.le)
 have mn:0≤10*q*max 0 (vs-1/2):=by positivity
 have qn:0≤10*q*k*(min vs (1-vs)-o)^2:=by positivity
 have Sn:0≤27/4*k*((a*(vA-o)+b*(vB-o))^2/S):=by positivity
 have pe:12/5*d*e≤24/5*d*q5M e q:=by nlinarith only [q5a he hq (b:=2) (by linarith),dp]
 have pf:12/5*d*f≤24/5*d*q5M f a:=by nlinarith only [q5a hf hA (b:=2) (by linarith),dp]
 have s7 {P s} (s0:0<s) (sr:s≤13/20*a)
     (pe':P=q5K k*((a-s)*s/a)):7/20*s≤P/q5K k:=by
  rw [pe',mul_div_cancel_left₀ _ cp.ne',le_div_iff₀ hA];nlinarith only [s0,sr]
 set s:=-d*x-2*e;have es:s = -d*x-2*e:=rfl
 have xn:0≤-2*(k+1)*S*x:=by nlinarith only [mul_pos (by linarith:0<k+1) Sp,hd]
 have mb:27/4*k*(max 0 (-2*(k+1)*S*x-4*a*f))^2/S≤27/4*k*((a*(vA-o)+b*(vB-o))^2/S):=by
  rw [← mul_div_assoc];refine q5J (q5X ?_ (by positivity)) Sp.le;by_cases p:-2*(k+1)*S*x-4*a*f≤0
  · rw [max_eq_left p,zero_pow two_ne_zero];exact q50 _
  have od':d*o=k:=mul_div_cancel₀ k dp.ne';have so:S=o-x:=by
   have:1-(k+1)/d=o:=by rw [sub_eq_iff_eq_add,eq_comm,← add_div,div_eq_iff dp.ne'];linarith
   linarith only [show S=1-q from rfl,qe,this]
  have id:a*(vA-o)+b*(vB-o) = -2*(k+1)*S*x+8*(k+1)*h^2-4*a*f:=by
   dsimp only [vA,vB];have a1:a=S/2+h:=by dsimp only [S,h];linarith only [hs]
   have b1:b=S/2-h:=by dsimp only [S,h];linarith only [hs]
   have s1:2*(k+1)*S-(k+o) = -2*(k+1)*x:=by
    refine mul_left_cancel₀ dp.ne' ?_
    rw [so];linear_combination (2*k+1)*od'-k*de
   have e0:a*(4*((k+1)*a)-k-o)=(S/2+h)*(4*((k+1)*(S/2+h))-k-o):=by rw [a1]
   have e1:b*(4*((k+1)*b)-k-o)=(S/2-h)*(4*((k+1)*(S/2-h))-k-o):=by rw [b1]
   linear_combination e0+e1+S*s1
  rw [max_eq_right (by linarith),id]
  exact pow_le_pow_left₀ (by linarith) (by linarith [show 0≤8*(k+1)*h^2 by positivity]) 2
 have q6:q<3/5:=(by linarith:q<(k+1)/d).trans_le (q5V dp (by norm_num) (by
   linarith))
 have od:d*o=k:=mul_div_cancel₀ k dp.ne';have Sl:o<S:=by
  have:1-(k+1)/d=o:=by rw [sub_eq_iff_eq_add,eq_comm,← add_div,div_eq_iff dp.ne'];linarith
  linarith
 have q9:9/20<q:=by
  have:k≤2*k*q+2*e:=by linarith [hv.1]
  nlinarith only [this,e2,k2]
 have p7:21/5*d*e≤24/5*d*q5M e q:=by nlinarith only [q5a he hq (b:=7/2) (by linarith),dp]
 have fk:20*f^2/(k+1)≤4*f:=(div_le_iff₀ (by positivity)).mpr (by
   nlinarith only [hf,f2,k2])
 have se:b+a-vs=s:=by
  have:1-q=o-x:=by
   have:1-(k+1)/d=o:=by rw [sub_eq_iff_eq_add,eq_comm,← add_div,div_eq_iff dp.ne'];linarith
   linarith only [qe,this]
  rw [show b+a=1-q by linarith only [hs],this,ve,es,de];ring
 clear_value d vA vB h x s;by_cases s0:s≤0
 · have ep:0<e:=by nlinarith only [s0,es,hd,k2,de]
   have fz:=(q54 ef).resolve_left ep.ne';have c1:10*d≤27*k*(k+1)^2*o:=by
    dsimp only [o];rw [← mul_div_assoc,le_div_iff₀ dp];nlinarith only [k2,de,q50 (k-2),q50 k]
   have c2:=q5Y (c1.trans (q5X Sl.le (by positivity))) (q50 x)
   have m0:27*k*(k+1)^2*S*x^2≤27/4*k*((a*(vA-o)+b*(vB-o))^2/S) :=
    (le_of_eq (by
     rw [fz,mul_zero,sub_zero,max_eq_right xn,eq_div_iff Sp.ne'];ring)).trans mb
   have d1:10*d*x^2≤27/4*k*((a*(vA-o)+b*(vB-o))^2/S) :=
    c2.trans m0
   have e1:(4+10*q)*e-4*x<21/5*d*e:=by nlinarith only [s0,es,hd,k2,de,q6,ep]
   have mf:q5M 0 a=0:=by simp [q5M]
   rw [fz] at vk ⊢;rw [mf];have z2:20*(0:ℝ)^2/(k+1)=0:=by norm_num
   have x1:(-4+10*d*x)*x=10*d*x^2-4*x:=by ring
   have d2:27/4*k*((a*(vA-o)+b*(vB-o))^2/S+a*b/S*(vA-vB)^2) =
    27/4*k*((a*(vA-o)+b*(vB-o))^2/S)+27/4*k*(a*b/S*(vA-vB)^2):=by ring
   linarith only [x1,z2,d2,d1,e1,p7,vk,mn,qn,up,
    show (4+20*a)*0=0 by ring,show q5M e q+0=q5M e q by ring]
 · push Not at s0;by_cases sr:s≤13/20*a
   · have us:=s7 (P:=q5P (q5K k) b a q vs) s0 sr (by
       rw [pp.2.2.1 (by linarith) (by linarith),se,show vs-b=a-s by linarith])
     clear mb;have c1:=q5X (by linarith only [hv.1] : 0≤vs) dp.le
     have ed':d*(o+2*k*x+2*e)=k+2*k*(d*x)+2*d*e:=by
      linarith only [od,show d*(o+2*k*x+2*e)=d*o+2*k*(d*x)+2*d*e by ring]
     rw [ve,ed'] at c1;clear pp se;have c2:d*e<4/15:=by
      have i1:=(lt_div_iff₀ (by positivity:0<3*d^2)).mp ed;nlinarith only [i1,k2,de,he,dp]
     have b1':(-4+10*d*x)*x<21/25*d^2*(-x):=by
      have dx:-2/3<d*x:=by nlinarith only [c1,c2,k2]
      have d2:25≤d^2:=by rw [sq];linarith only [q5Y (by linarith only [k2,de]:5≤d) dp.le,k2,de]
      nlinarith only [dx,d2,hd]
     have b2:21/25*d*s<6*q*d*(q5P (q5K k) b a q vs/q5K k) :=
      lt_of_lt_of_le (by nlinarith only [q9,mul_pos dp s0]) (q5X us (by positivity))
     have e1:(4+10*q)*e+42/25*d*e≤21/5*d*e:=by nlinarith only [q6,k2,de,he]
     have f1:20*f^2/(k+1)-(4+20*a)*f≤24/5*d*q5M f a:=by nlinarith only [pf,fk,hf,hA,k2,de]
     have ds:21/25*d^2*(-x)=21/25*d*s+42/25*d*e:=by rw [es];ring
     have dm:24/5*d*(q5M e q+q5M f a)=24/5*d*q5M e q+24/5*d*q5M f a:=by ring
     have da:27/4*k*((a*(vA-o)+b*(vB-o))^2/S+a*b/S*(vA-vB)^2) =
      27/4*k*((a*(vA-o)+b*(vB-o))^2/S)+27/4*k*(a*b/S*(vA-vB)^2):=by ring
     linarith only [b1',b2,ds,e1,p7,f1,dm,da,vk,mn,qn,Sn]
   · have sl:13/120<s:=by
      have a6:1/6≤a:=(q5V (by norm_num) (by positivity) (by linarith only [k2])).trans ra
      linarith only [sr,a6]
     have qs:72/5*k^3*x^2-72*k*e^2≤10*q*k*(min vs (1-vs)-o)^2 :=
      by
      have v2:0≤2*k*(-x)-2*e:=by nlinarith only [hd,k2,de,sl,es,e2]
      have:o<1/2:=(div_lt_div_iff₀ dp two_pos).mpr (by linarith)
      rw [min_eq_left (by linarith),show (vs-o)^2=(max 0 (2*k*(-x)-2*e))^2 by
       rw [max_eq_right v2,show vs-o = -(2*k*(-x)-2*e) by linarith];ring]
      have y0:=q5X (q5w (X:=2*k*(-x)) (Y:=2*e) (t:=4)
       (q51 (by positivity) (neg_nonneg.mpr hd.le)) (by norm_num)) (by positivity:0≤9/2*k)
      have q0:=q5Y (q5Y q9.le (by positivity:0≤k)) (q50 (max 0 (2*k*(-x)-2*e)))
      linarith only [y0,q0,show 9/2*k*(4/(1+4)*(2*k*(-x))^2-4*(2*e)^2) =
       72/5*k^3*x^2-72*k*e^2 by ring]
     have ek:72*k*e^2+(4+10*q)*e≤21/5*d*e:=by
      have c1:72*k*e≤21/5*d-10:=(q5X ed.le (by positivity)).trans
       (by rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
           nlinarith only [k2,de,q50 (k-2)])
      rw [sq,← mul_assoc];linarith only [q5Y c1 he,q5Y (by linarith only [q6]:4+10*q≤10) he]
     have y2:=(q5J (q5X (q5w (X:=-2*(k+1)*S*x) (Y:=4*a*f) (t:=4) xn (by norm_num))
      (by positivity:0≤27/4*k)) Sp.le).trans mb
     rw [show 27/4*k*(4/(1+4)*(-2*(k+1)*S*x)^2-4*(4*a*f)^2)/S =
      108/5*k*(k+1)^2*S*x^2-432*k*a^2*f^2/S by
       rw [div_eq_iff Sp.ne',sub_mul,div_mul_cancel₀ _ Sp.ne'];ring] at y2
     clear mb pp s7 se;obtain ⟨f3,cf⟩:=q5De h2 hk hA hf (by dsimp only [S];linarith only [hs,hB]) Sp
      (by linarith only [hz.2.1,f2]) fd de rfl
     clear_value S vs;have k0:0≤k:=by linarith only [k2]
     have s1:=q5Y (q5X Sl.le (q51 (by linarith only [k0]:0≤108/5*k) (q50 (k+1))))
      (q50 x)
     dsimp [o] at s1;clear_value o;have m1:=mul_lt_mul_of_pos_right cf (sq_pos_of_ne_zero hd.ne)
     rw [add_mul (72/5*k^3)] at m1
     have m2:=mul_lt_mul_of_pos_right (by linarith only [sl,es,he]:13/120 < -d*x)
      (by linarith only [hd]:0<480/13*(-x))
     rw [mul_add (24/5*d),mul_add (27/4*k)]
     have r1:(-4+10*d*x)*x=10*d*x^2+13/120*(480/13*(-x)):=by ring
     have r2:(10+480/13)*d*x^2=10*d*x^2 + -d*x*(480/13*(-x)):=by ring
     linarith only [m1,m2,s1,r1,r2,qs,ek,y2,f3,fk,p7,pf,vk,mn,up]

private lemma q5Da {K : ℕ} {k q a b e f d o S u vs vA vB : ℝ} (h2 : 2 ≤ K) (hk : (K : ℝ) = k)
 (hq : 0 < q) (hA : 0 < a) (hB : 0 < b) (hs : q + a + b = 1) (he : 0 ≤ e) (hf : 0 ≤ f)
 (ef : e * f = 0) (eh : 2 * e ≤ q) (fh : 2 * f ≤ a) (e2 : e < 1 / 20) (ed : e < 4 / (3 * d ^ 2))
 (f2 : f < 1 / 20) (fd : f < 4 / (3 * d ^ 2)) (nq : ¬ (q = (k + 1) / d ∧ a = b ∧ e = 0 ∧ f = 0))
 (hv : k ≤ 2 * (k * q + e) ∧ 2 * (k * q + e) < k + 1)
 (hz : k ≤ 4 * ((k + 1) * a - f) ∧ 4 * ((k + 1) * a - f) < 2 * k ∧
 k ≤ 4 * ((k + 1) * b) ∧ 4 * ((k + 1) * b) < 2 * k)
 (hd' : d = 2 * k + 1) (ho' : o = k / d) (hS' : S = 1 - q) (hu' : u = 1 - q + e - f)
 (hvs' : vs = 2 * (k * q + e) - k) (hA' : vA = 4 * ((k + 1) * a - f) - k)
 (hB' : vB = 4 * ((k + 1) * b) - k) :
 4*(u-o)+5*(q*(vs-o)+a*(vA-o)+b*(vB-o)) -
 10*q*max 0 (vs-1/2)<10*q*k*(min vs (1-vs)-o)^2+27/4*k*((a*(vA-o)+b*(vB-o))^2/S+a*b/S*(vA-vB)^2) +
 24/5*d*(q5M e q+q5M f a)+6*q*d*(q5P (q5K k) b a q vs/q5K k) := by
 subst hd' ho' hS' hu' hvs' hA' hB';set d:=2*k+1;set o:=k/d;set S:=1-q
 set u:=1-q+e-f;set vs:=2*(k*q+e)-k;set vA:=4*((k+1)*a-f)-k;set vB:=4*((k+1)*b)-k
 have k2:=q52 h2 hk;set h:=(a-b)/2;set x:=q-(k+1)/d;have de:d=2*k+1:=rfl;have dp:0<d:=by positivity
 have Sp:0<S:=by linarith
 have cp:0<q5K k:=parabCoeff_pos (by positivity)
 have ql {M C x y:ℝ} (hC:0<C) (hM:2*C≤M):C*x^2-2*C*y^2≤M*(x+y)^2:=by
  nlinarith only [hC,hM,q50 (x+y),q50 (x+2*y)]
 have r2 {r} (h0:0<r) (h1:r≤a) (h2':r≤b):r/2≤a*b/S :=
  q5V two_pos Sp (by
   have se:S=1-q:=rfl;nlinarith only [h0,h1,h2',hs,se,q51 (sub_nonneg.mpr h1) (sub_nonneg.mpr h2')])
 have pe:12/5*d*e≤24/5*d*q5M e q:=by nlinarith only [q5a he hq (b:=2) (by linarith),dp]
 have pf:12/5*d*f≤24/5*d*q5M f a:=by nlinarith only [q5a hf hA (b:=2) (by linarith),dp]
 have qe:q=(k+1)/d+x:=by ring
 have ve:vs=o+2*k*x+2*e:=by dsimp [vs];rw [qe];dsimp [o,d];field_simp;ring
 have pp:=q5c (v:=vs) cp hB hA hq (by linarith) (by linarith) (by linarith)
 have up:0≤6*q*d*(q5P (q5K k) b a q vs/q5K k):=q51 (by
   positivity) (q53 pp.1 cp.le)
 have ln:4*(u-o)+5*(q*(vs-o)+a*(vA-o)+b*(vB-o))=(-4+10*d*x)*x+40*(k+1)*h^2+(4+10*q)*e-(4+20*a)*f:=by
  dsimp [u,vs,vA,vB,o,d];rw [show a=(1-q)/2+h by dsimp [h];linarith,
   show b=(1-q)/2-h by dsimp [h];linarith,qe];dsimp [d];field_simp;ring
 have dv:vA-vB=8*(k+1)*(h + -f/(2*(k+1))):=by dsimp [vA,vB,h];field_simp;ring
 have r0:k/(4*(k+1))≤a∧k/(4*(k+1))≤b :=
  ⟨(div_le_iff₀ (by positivity)).mpr (by linarith),(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
 have hM:2*(40*(k+1))≤27/4*k*(a*b/S)*(8*(k+1))^2:=le_trans (by
  rw [show 27/4*k*(k/(4*(k+1))/2)*(8*(k+1))^2=54*k^2*(k+1) by
   field_simp;ring];nlinarith only [k2,q50 (k-2)])
  (q5Y (q5X (r2 (by positivity) r0.1 r0.2) (by positivity)) (by positivity))
 have vk:40*(k+1)*h^2-20*f^2/(k+1)≤27/4*k*(a*b/S*(vA-vB)^2) :=
  by
  have:k+1≠0:=by positivity
  rw [dv];exact (le_of_eq (by field_simp;ring)).trans
   ((ql (x:=h) (y:=-f/(2*(k+1))) (by positivity) hM).trans_eq (by ring))
 have mn:0≤10*q*max 0 (vs-1/2):=by positivity
 have qn:0≤10*q*k*(min vs (1-vs)-o)^2:=by positivity
 have Sn:0≤27/4*k*((a*(vA-o)+b*(vB-o))^2/S):=by positivity
 rw [ln];by_cases hd:0≤x
 · by_cases z0:x=0∧e=0∧f=0
   · have hp:0<h^2:=sq_pos_of_ne_zero fun c =>
      nq ⟨by linarith [z0.1],by dsimp [h] at c;linarith,z0.2⟩
     have v0:=q5Y hM hp.le
     rw [show 27/4*k*(a*b/S)*(8*(k+1))^2*h^2=27/4*k*(a*b/S*(vA-vB)^2) by rw [dv,z0.2.2];ring] at v0
     rw [z0.1,z0.2.1,z0.2.2];norm_num [q5M]
     linarith [v0,mul_pos (by positivity:0<40*(k+1)) hp,mn,qn,Sn,up]
   · have fk:f=0∨20*f^2/(k+1)-(4+20*a)*f<24/5*d*q5M f a:=by
      rcases eq_or_lt_of_le hf with rfl|fp; · exact Or.inl rfl
      have:20*f^2/(k+1)<4*f:=(div_lt_iff₀ (by positivity)).mpr (by
        nlinarith only [fp,f2,k2])
      exact Or.inr (by nlinarith only [this,pf,hA,fp,dp])
     have ek:e=0∨(4+10*q)*e<24/5*d*q5M e q:=by
      rcases eq_or_lt_of_le he with rfl|ep; · exact Or.inl rfl
      have q4:q<3/4:=by nlinarith only [hv.2,he,k2]
      exact Or.inr (by nlinarith only [pe,q4,k2,de,ep])
     have dl (p:0<x):(-4+10*d*x)*x<10*q*max 0 (vs-1/2):=by
      by_cases c4:10*d*x<4; · nlinarith only [c4,p,mn]
      have vp:2*k*x-1/(2*d)≤max 0 (vs-1/2):=(le_max_right _ _).trans' (by
        have oh:o-1/2 = -(1/(2*d)):=by dsimp [o,d];field_simp;ring
        linarith [ve,he,oh])
      have mx:=q5X vp (by positivity:0≤10*q)
      have df:d*(10*q*(2*k*x-1/(2*d))-(-4+10*d*x)*x)=(20*k*(k+1)+4*d-5)*x-5*(k+1)/d-10*d*x^2:=by
       rw [qe];dsimp [d];field_simp;ring
      have dh:2*k*d*x<k+1:=by
       have:=q5Z (show 2*k*x<(k+1)/d by
        linarith [show 1-o=(k+1)/d by dsimp [o,d];field_simp;ring]) dp
       field_simp at this;linarith
      have c1:10*k*d*x^2<5*(k+1)*x:=by nlinarith only [dh,p]
      have km:k*(5*(k+1)/d)<5*(k+1)/2:=by field_simp;linarith
      have kx:3/2<10*k*x:=by nlinarith only [c4,p,k2,de]
      have c5:3*(k+1)<20*k*(k+1)*x:=by nlinarith only [kx,k2]
      have c5':6*(k+1)<20*k^2*(k+1)*x:=by nlinarith only [c5,k2]
      have c6:0<k*(4*d-5)*x:=mul_pos (by nlinarith only [k2,de]) p;have c1':10*k*d*x^2<5/2*(k+1):=by
       have x1:x<1/2:=by
        have dx:4*d*x<2*d:=by nlinarith only [dh,mul_pos dp p,k2,de]
        nlinarith only [dx,dp]
       nlinarith only [c1,x1,k2]
      have kp:0<k*(d*(10*q*(2*k*x-1/(2*d))-(-4+10*d*x)*x)):=by
       rw [df];have id:k*((20*k*(k+1)+4*d-5)*x-5*(k+1)/d - 10*d*x^2)=20*k^2*(k+1)*x+k*(4*d-5)*x -
        k*(5*(k+1)/d)-10*k*d*x^2:=by ring
       linarith [id,c1',c5',c6,km,k2]
      have dp':=pos_of_mul_pos_right kp (by positivity:0≤k)
      linarith [pos_of_mul_pos_right dp' dp.le]
     have d0:(-4+10*d*x)*x≤10*q*max 0 (vs-1/2):=by
      rcases eq_or_lt_of_le hd with h0|p; · rw [← h0];simpa using mn
      exact (dl p).le
     have e0:(4+10*q)*e≤24/5*d*q5M e q:=by
      rcases ek with rfl|h; · simp [q5M]
      exact h.le
     have f0:20*f^2/(k+1)-(4+20*a)*f≤24/5*d*q5M f a:=by
      rcases fk with rfl|h; · simp [q5M]
      exact h.le
     rcases ek with rfl|ek
     · rcases fk with rfl|fk
       · linarith [dl (lt_of_le_of_ne hd fun c=>z0 ⟨c.symm,rfl,rfl⟩)]
       · linarith
     · linarith
 · exact q5Dc h2 hk hq hA hB hs he hf ef eh fh e2 ed f2 fd r0.1 hv hz (lt_of_not_ge hd) vk
    rfl rfl rfl rfl rfl rfl rfl rfl

private lemma q5Dd {K : ℕ} {k q a b e f d o S vs vA vB x s h : ℝ} (h2 : 2 ≤ K) (hk : (K : ℝ) = k)
 (hq : 0 < q) (hA : 0 < a) (hB : 0 < b) (hs : q + a + b = 1) (he : 0 ≤ e)
 (eh : 2 * e ≤ q) (e2 : e < 1 / 20) (a9 : 2 / 9 < a) (hd : 0 < x) (d1 : d * x < 1)
 (hv : k ≤ 2 * ((k + 1) * q - e) ∧ 2 * ((k + 1) * q - e) < k + 1)
 (fl : (4 + 20 * a) * f + 20 * f ^ 2 / k ≤ 24 / 5 * d * q5M f a)
 (vk : 40 * k * h ^ 2 - 20 * f ^ 2 / k ≤ 27 / 4 * k * (a * b / S * (vA - vB) ^ 2))
 (hd' : d = 2 * k + 1) (ho' : o = k / d) (hS' : S = 1 - q)
 (hvs' : vs = 2 * ((k + 1) * q - e) - k) (hA' : vA = 4 * (k * a + f) - k)
 (hB' : vB = 4 * (k * b) - k) (hx' : x = q - o) (hs' : s = d * x - 2 * e) (hh' : h = (a - b) / 2) :
 (4+10*d*x)*x+40*k*h^2-(4+10*q)*e+(4+20*a)*f -
 10*q*max 0 (vs-1/2)<10*q*k*(min vs (1-vs)-o)^2+27/4*k*((a*(vA-o)+b*(vB-o))^2/S+a*b/S*(vA-vB)^2) +
 24/5*d*(q5M e q+q5M f a)+6*q*d*(q5P (q5K k) q a b vs/q5K k) := by
 subst hd' ho' hS' hvs' hA' hB' hx' hs' hh'
 set d:=2*k+1;set o:=k/d;set S:=1-q;set vs:=2*((k+1)*q-e)-k;set vA:=4*(k*a+f)-k;set vB:=4*(k*b)-k
 set x:=q-o;set s:=d*x-2*e;set h:=(a-b)/2;have k2:=q52 h2 hk
 have de:d=2*k+1:=rfl;have dp:0<d:=by positivity
 have Sp:0<S:=by linarith
 have cp:0<q5K k:=parabCoeff_pos (by positivity);have qe:q=o+x:=by ring
 have es:s=d*x-2*e:=rfl;have od:o*d=k:=div_mul_cancel₀ k dp.ne';have ve:vs=o+2*(k+1)*x-2*e:=by
  have:2*(k+1)*o-k=o:=by linarith only [od,de]
  dsimp only [vs];rw [qe];linarith only [this]
 have se:vs-q=s:=by rw [ve,qe];dsimp only [s];linarith only [de]
 have pp:=q5c (v:=vs) cp hq hA hB hs (by linarith) (by linarith)
 have up:0≤6*q*d*(q5P (q5K k) q a b vs/q5K k) :=
  q51 (by positivity) (q53 pp.1 cp.le)
 have mn:0≤10*q*max 0 (vs-1/2):=by positivity
 have qn:0≤10*q*k*(min vs (1-vs)-o)^2:=by positivity
 clear_value S vA vB x s h;have Sn:0≤27/4*k*((a*(vA-o)+b*(vB-o))^2/S):=by positivity
 have pe:12/5*d*e≤24/5*d*q5M e q:=by nlinarith only [q5a he hq (b:=2) (by linarith),dp]
 have sl7 {P s} (s0:0<s) (sr:s≤13/20*a)
     (pe':P=q5K k*((a-s)*s/a)):7/20*s≤P/q5K k:=by
  rw [pe',mul_div_cancel_left₀ _ cp.ne',le_div_iff₀ hA];nlinarith only [s0,sr]
 have l4:(4+10*d*x)*x<14*x:=by rw [add_mul];linarith only [mul_lt_mul_of_pos_right d1 hd]
 by_cases s0:s≤0; · nlinarith only [l4,s0,es,pe,fl,vk,k2,de,hd,he,hq,mn,qn,Sn,up]
 push Not at s0;by_cases sr:s≤13/20*a
 · have us:=sl7 (P:=q5P (q5K k) q a b vs) s0 sr (by
     rw [pp.2.2.1 (by linarith) (by linarith),se,show q+a-vs=a-s by linarith,mul_comm s])
   have kq:k<q*d:=by rw [qe,add_mul,div_mul_cancel₀ k dp.ne'];linarith only [mul_pos hd dp]
   have ub:21/10*k*s<6*q*d*(q5P (q5K k) q a b vs/q5K k) :=
    lt_of_lt_of_le (by nlinarith only [kq,s0]) (q5X us (by positivity))
   nlinarith only [l4,ub,es,s0,k2,de,hd,he,hq,pe,fl,vk,mn,qn,Sn]
 · have sl:13/90<s:=by linarith
   by_cases v5:vs≤1/2
   · rw [min_eq_left (by linarith)]
     have c1:13/90*s<(vs-o)^2:=by
      nlinarith only [sl,s0,pow_lt_pow_left₀ (by linarith:s<vs-o) s0.le two_ne_zero]
     have c2:13/9*k^2/d*s<10*q*k*(vs-o)^2:=by
      linarith [q5Z (mul_lt_mul'' (by linarith:o<q) c1 (by positivity) (by positivity))
       (by positivity:0<10*k),show 13/9*k^2/d*s=10*k*(o*(13/90*s)) by
         dsimp [o];ring]
     have d2:d*x<1/2+2*e:=by
      have:=q5X (show 2*(k+1)*x-2*e≤1/(2*d) by
       have:1/2-o=1/(2*d):=by rw [eq_div_iff (mul_ne_zero two_ne_zero dp.ne')];linarith only [od,de]
       linarith only [ve,v5,this]) dp.le
      rw [show d*(1/(2*d))=1/2 by
       rw [mul_one_div,div_eq_iff (mul_ne_zero two_ne_zero dp.ne')];ring] at this
      nlinarith only [this,de,k2,hd,he]
     have c3:9*x≤13/9*k^2*x:=by
      rcases eq_or_ne K 2 with rfl|ne; · subst hk;norm_num [d,o] at ve es;linarith
      have k3:3≤k:=hk▸Nat.ofNat_le_cast.mpr (by omega);nlinarith only [k3,hd,q50 (k-3)]
     have c4:=q5Y ((div_le_iff₀ dp).mpr (by
       linarith only [k2,q50 k,show d*d=4*k^2+4*k+1 by rw [de];ring] : 26/9*k^2≤12/5*d*d)) he
     have x5:5*x<1:=(q5Y (by linarith only [k2,de]) hd.le).trans_lt d1
     have l9:(4+10*d*x)*x<9*x+4*e:=by nlinarith only [x5,d2,hd,he]
     rw [es,mul_sub,show 13/9*k^2/d*(d*x)=13/9*k^2*x by
      rw [div_mul_eq_mul_div,mul_div_assoc,mul_div_cancel_left₀ _ dp.ne']] at c2
     linarith [q51 hq.le he,show 13/9*k^2/d*(2*e)=26/9*k^2/d*e by
       ring]
   · clear_value vs;clear sl7 pp l4 sr
     rw [max_eq_right (by linarith only [v5])];have w1:vs-1/2=2*(k+1)*x-1/(2*d)-2*e:=by
      have oh:2*d*(o-1/2) = -1:=by linarith only [od,de]
      have d2n:(2*d)≠0:=mul_ne_zero two_ne_zero dp.ne'
      have o2:2*d * -(1/(2*d)) = -1:=by rw [mul_neg,mul_one_div_cancel d2n]
      linarith only [ve,mul_left_cancel₀ d2n (oh.trans o2.symm)]
     have i1:450/13*k<20*k*(k+1)-4*d-5:=by nlinarith only [k2,de]
     have i2:13/90<d*x:=by linarith only [sl,es,he]
     have hx:=mul_lt_mul'' i1 i2 (by linarith only [k2]) (by norm_num)
     have qx:=q5x (e:=e) (by linarith only [k2] : 1≤k) (by
      linarith only [hx] : 5*k<(20*k*(k+1)-4*d-5)*(d*x))
     rw [← qe,← w1] at qx;have q1:q<1:=by linarith only [hs,hA,hB]
     rw [← de] at qx;clear_value d o;have e0:10*q*e≤12/5*d*e:=q5Y (by linarith only [q1,k2,de]) he
     have he4:0≤4*e:=by linarith only [he]
     linarith only [qx,e0,pe,fl,vk,qn,Sn,up,he4]

private lemma q5Db {K : ℕ} {k q a b e f d o S u vs vA vB : ℝ} (h2 : 2 ≤ K) (hk : (K : ℝ) = k)
 (hq : 0 < q) (hA : 0 < a) (hB : 0 < b) (hs : q + a + b = 1) (he : 0 ≤ e) (hf : 0 ≤ f)
 (ef : e * f = 0) (eh : 2 * e ≤ q) (fh : 2 * f ≤ a) (e2 : e < 1 / 20) (f2 : f < 1 / 20)
 (wl0 : (4 * k - 1) / (4 * d) ≤ min u (1 - u))
 (pb : ∀ {w}, 0 ≤ w → q5K k * w ≤ 4 * q5R (q5K k) q a e f → d ^ 2 * w ≤ 5 / 2)
 (nq : ¬ (q = o ∧ a = b ∧ e = 0 ∧ f = 0))
 (hv : k ≤ 2 * ((k + 1) * q - e) ∧ 2 * ((k + 1) * q - e) < k + 1)
 (hz : k ≤ 4 * (k * a + f) ∧ 4 * (k * a + f) < 2 * k ∧ k ≤ 4 * (k * b) ∧ 4 * (k * b) < 2 * k)
 (hd' : d = 2 * k + 1) (ho' : o = k / d) (hS' : S = 1 - q) (hu' : u = q - e + f)
 (hvs' : vs = 2 * ((k + 1) * q - e) - k) (hA' : vA = 4 * (k * a + f) - k)
 (hB' : vB = 4 * (k * b) - k) : 4*(u-o)+5*(q*(vs-o)+a*(vA-o)+b*(vB-o)) -
 10*q*max 0 (vs-1/2)<10*q*k*(min vs (1-vs)-o)^2+27/4*k*((a*(vA-o)+b*(vB-o))^2/S+a*b/S*(vA-vB)^2) +
 24/5*d*(q5M e q+q5M f a)+6*q*d*(q5P (q5K k) q a b vs/q5K k) := by
 subst hd' ho' hS' hu' hvs' hA' hB';set d:=2*k+1;set o:=k/d;set S:=1-q
 set u:=q-e+f;set vs:=2*((k+1)*q-e)-k;set vA:=4*(k*a+f)-k;set vB:=4*(k*b)-k
 have k2:=q52 h2 hk;set h:=(a-b)/2;set x:=q-o;have de:d=2*k+1:=rfl;have dp:0<d:=by positivity
 have Sp:0<S:=by linarith
 have cp:0<q5K k:=parabCoeff_pos (by positivity)
 have ql {M C x y:ℝ} (hC:0<C) (hM:2*C≤M):C*x^2-2*C*y^2≤M*(x+y)^2:=by
  nlinarith only [hC,hM,q50 (x+y),q50 (x+2*y)]
 have r2 {r} (h0:0<r) (h1:r≤a) (h2':r≤b):r/2≤a*b/S :=
  q5V two_pos Sp (by
   have se:S=1-q:=rfl;nlinarith only [h0,h1,h2',hs,se,q51 (sub_nonneg.mpr h1) (sub_nonneg.mpr h2')])
 have pe:12/5*d*e≤24/5*d*q5M e q:=by nlinarith only [q5a he hq (b:=2) (by linarith),dp]
 have qe:q=o+x:=by ring
 have ve:vs=o+2*(k+1)*x-2*e:=by dsimp [vs];rw [qe];dsimp [o,d];field_simp;ring
 have pp:=q5c (v:=vs) cp hq hA hB hs (by linarith) (by linarith)
 have up:0≤6*q*d*(q5P (q5K k) q a b vs/q5K k):=q51 (by
   positivity) (q53 pp.1 cp.le)
 have ln:4*(u-o)+5*(q*(vs-o)+a*(vA-o)+b*(vB-o))=(4+10*d*x)*x+40*k*h^2-(4+10*q)*e+(4+20*a)*f:=by
  dsimp [u,vs,vA,vB,o,d];rw [show a=(1-q)/2+h by dsimp [h];linarith,
   show b=(1-q)/2-h by dsimp [h];linarith,qe];dsimp [o,d];field_simp;ring
 have dv:vA-vB=8*k*(h+f/(2*k)):=by dsimp [vA,vB,h];field_simp;ring
 have r9:2/9<1/4-f/k:=by linarith [(div_lt_iff₀ (by positivity:0<k)).mpr (by linarith:f<1/40*k)]
 have ra:1/4-f/k≤a:=by field_simp;linarith [hz.1]
 have hM:2*(40*k)≤27/4*k*(a*b/S)*(8*k)^2:=by
  have fk:0≤f/k:=by positivity
  have rb:1/9≤a*b/S:=(by linarith [r9] : 1/9≤(1/4-f/k)/2).trans
   (r2 (by linarith) ra (by nlinarith only [hz.2.2.1,k2,fk]))
  have:=q5Y rb (by positivity:0≤432*k^3)
  linarith [this,show 80*k≤48*k^3 by nlinarith only [k2,q50 (k-2)],
   show 27/4*k*(a*b/S)*(8*k)^2=a*b/S*(432*k^3) by ring]
 have vk:40*k*h^2-20*f^2/k≤27/4*k*(a*b/S*(vA-vB)^2):=by
  have kn:k≠0:=by positivity
  rw [dv];exact (le_of_eq (by field_simp;ring)).trans
   ((ql (x:=h) (y:=f/(2*k)) (by positivity) hM).trans_eq (by ring))
 have mn:0≤10*q*max 0 (vs-1/2):=by positivity
 have qn:0≤10*q*k*(min vs (1-vs)-o)^2:=by positivity
 have Sn:0≤27/4*k*((a*(vA-o)+b*(vB-o))^2/S):=by positivity
 rw [ln];by_cases z0:x=0∧e=0∧f=0
 · have hp:0<h^2:=sq_pos_of_ne_zero fun c =>
    nq ⟨by linarith [z0.1],by dsimp [h] at c;linarith,z0.2⟩
   have v0:=q5Y hM hp.le
   rw [show 27/4*k*(a*b/S)*(8*k)^2*h^2=27/4*k*(a*b/S*(vA-vB)^2) by rw [dv,z0.2.2];ring] at v0
   rw [z0.1,z0.2.1,z0.2.2];norm_num [q5M]
   linarith [v0,mul_pos (by positivity:0<40*k) hp,mn,qn,Sn,up]
 · have a2:a<1/2:=by nlinarith only [hz.2.1,hf,k2]
   have f3:=q5a hf hA (b:=3) (by linarith);have e2':=q5a he hq (b:=2) (by linarith)
   have fk:f=0∨(4+20*a)*f+20*f^2/k<24/5*d*q5M f a:=by
    rcases eq_or_lt_of_le hf with rfl|fp; · exact Or.inl rfl
    have:20*f^2/k<f:=(div_lt_iff₀ (by positivity)).mpr (by nlinarith only [fp,f2,k2])
    exact Or.inr (by nlinarith only [this,f3,a2,k2,de,fp])
   have fl:(4+20*a)*f+20*f^2/k≤24/5*d*q5M f a:=by
    rcases fk with rfl|h'; · simp [q5M]
    exact h'.le
   by_cases hd:x≤0
   · have df:d*f≤1/6:=by
      nlinarith only [pb (w:=3*f) (by positivity) (by
        unfold q5R;nlinarith only [f3,e2',he,cp]),k2,de,hf]
     have dd:-1/4-d*f≤d*x:=by
      have:=q5X (show -1/(4*d)-f≤x by linarith [wl0.trans (q57 u (1-u)),
       show (4*k-1)/(4*d)-o = -1/(4*d) by dsimp [o];field_simp;ring]) dp.le
      rwa [show d*(-1/(4*d)-f) = -1/4-d*f by field_simp] at this
     have el:0≤(4+10*q)*e:=q51 (by positivity) he
     have er:0≤24/5*d*q5M e q:=le_trans (q51 (by positivity) he) pe
     clear pp ql r2 hM dv r9 ra pb e2';by_cases d4:0<4+10*d*x
     · rcases eq_or_lt_of_le hd with xz|lt
       · rcases fk with rfl|h'
         · have ep:0<e:=lt_of_le_of_ne he fun c=>z0 ⟨xz,c.symm,rfl⟩
           have el':0<(4+10*q)*e:=mul_pos (by positivity) ep;have zf:24/5*d*q5M 0 a=0:=by simp [q5M]
           have zx:(4+10*d*x)*x=0:=by rw [xz,mul_zero]
           linarith [zx,zf,vk,el',er,mn,qn,Sn,up,
            show (4+20*a)*0=0 by ring,show 20*(0:ℝ)^2/k=0 by ring]
         · have zx:(4+10*d*x)*x=0:=by rw [xz,mul_zero]
           linarith [zx,h',vk,el,er,mn,qn,Sn,up]
       · linarith [mul_neg_of_pos_of_neg d4 lt,fl,vk,el,er,mn,qn,Sn,up]
     · have qd:d*((4+10*d*x)*x)≤5/72:=by
        have:d*((4+10*d*x)*x)=(4+10*(d*x))*(d*x):=by ring
        rw [this];nlinarith only [d4,dd,df]
       have dfp:3/20≤d*f:=by linarith [d4,dd]
       have c1:20*f^2/k≤f:=(div_le_iff₀ (by positivity)).mpr (by
         nlinarith only [hf,f2,k2])
       have c2:=q5X (show 3*f≤24/5*d*q5M f a-(4+20*a)*f-20*f^2/k by
        nlinarith only [f3,c1,a2,k2,de,hf]) dp.le
       have c3:9/20≤d*(3*f):=by linarith [dfp]
       have c4:=lt_of_mul_lt_mul_left (show d*((4+10*d*x)*x) <
        d*(24/5*d*q5M f a-(4+20*a)*f-20*f^2/k) by
        linarith [qd,c2,c3]) dp.le
       linarith [c4,vk,el,er,mn,qn,Sn,up]
   · push Not at hd
     have d1:d*x<1:=by
      have de':d*e≤1/4:=by
       nlinarith only [pb (w:=2*e) (by positivity) (by
         unfold q5R;nlinarith only [e2',f3,hf,cp]),k2,de,he]
      have:=q5Z (show 2*(k+1)*x-2*e<(k+1)/d by
       linarith [show 1-o=(k+1)/d by dsimp [o,d];field_simp;ring]) dp
      rw [mul_div_cancel₀ _ dp.ne'] at this;nlinarith only [this,de',k2,de]
     exact q5Dd h2 hk hq hA hB hs he eh e2 (by linarith [r9,ra]) hd d1 hv fl vk rfl rfl rfl rfl
       rfl rfl rfl rfl rfl

private lemma q5D {K : ℕ} {k : ℝ} (hK : 1 ≤ K) (hk : (K : ℝ) = k) (A : Bool) {q a b e f : ℝ}
 (hq : 0 < q) (hA : 0 < a) (hB : 0 < b) (hs : q + a + b = 1) (he : 0 ≤ e) (hf : 0 ≤ f)
 (ef : e * f = 0) (eq : e ≤ q) (fh : 2 * f ≤ a)
 (nq : ¬ (q = (if A then k else k + 1) / (2 * k + 1) ∧ a = b ∧ e = 0 ∧ f = 0))
 (u1 : q5u A q e f < 1) (br : 0 ≤ 4 * (q5S k * (min (q5u A q e f) (1 - q5u A q e f) -
 k / (2 * k + 1)) - q5R (q5K k) q a e f) + q5S k / (2 * k + 1))
 (hv : k ≤ 2 * q5s A k q e ∧ 2 * q5s A k q e < k + 1)
 (hz : k ≤ 4 * q5A A k a f ∧ 4 * q5A A k a f < 2 * k ∧ k ≤ 4 * q5B A k b ∧ 4 * q5B A k b < 2 * k) :
 4*(q5Q k (q5u A q e f)-q5R (q5K k) q a e f)+5*(q*(q5Q k (2*q5s A k q e-k) -
 (if A then q5P (q5K k) q a b else q5P (q5K k) b a q) (2*q5s A k q e-k)) +
 a*q5Q k (4*q5A A k a f-k)+b*q5Q k (4*q5B A k b-k))<0 := by
 have b1:=q5m hK hk hq hA he hf ef eq fh u1 (by cases A<;>simp [q5u]) br
 obtain ⟨p4,wl0,fd,eh,_,ed,ef2,k1s⟩:=b1;rcases eq_or_ne K 1 with rfl|ne1
 · subst hk;obtain ⟨ee,h9⟩:=k1s rfl;norm_num at hv hz ⊢
   exact q5C A hq hA hB hs he hf ef fh eh ee h9
    (fun h=>nq ⟨by cases A<;>simp at h ⊢<;>linarith [h.1],h.2⟩)
    ⟨hv.1,by linarith⟩ ⟨hz.1,by linarith,hz.2.2.1,by linarith⟩
 have h2:2≤K:=by omega
 have k2:=q52 h2 hk;obtain ⟨e2,f2⟩:=ef2 h2;have cb:=q5h hK hk;have c6:=cb.2.2.1 h2
 set d:=2*k+1;set o:=k/d;set S:=1-q;have dp:0<d:=by positivity
 have cp:0<q5K k:=parabCoeff_pos (by positivity);have mp:0<q5S k:=binarySlope_pos (by linarith)
 have pe:12/5*d*e≤24/5*d*q5M e q:=by nlinarith only [q5a he hq (b:=2) (by linarith),dp]
 have pf:12/5*d*f≤24/5*d*q5M f a:=by nlinarith only [q5a hf hA (b:=2) (by linarith),dp]
 have rx {P u vs vA vB} (p0:0≤P)
     (lt:4*(u-o)+5*(q*(vs-o)+a*(vA-o)+b*(vB-o)) - 10*q*max 0 (vs-1/2)<10*q*k*(min vs (1-vs)-o)^2 +
       27/4*k*((a*(vA-o)+b*(vB-o))^2/S+a*b/S*(vA-vB)^2)+24/5*d*(q5M e q+q5M f a)+6*q*d*(P/q5K k)) :
     4*(q5Q k u-q5R (q5K k) q a e f)+5*(q*(q5Q k vs-P)+a*q5Q k vA+b*q5Q k vB)<0:=by
  have qs (v):q5Q k v≤q5S k*(v-o-2*max 0 (v-1/2)-2*k*(min v (1-v)-o)^2):=by
   unfold q5Q;linarith [q5Y cb.2.2.2.2.2.1.le (q50 (min v (1-v)-o)),
    congrArg (q5S k * ·) (q5r v o),show 1/(2*(k+1)^2)*(min v (1-v)-o)^2 =
    (min v (1-v)-o)^2/(2*(k+1)^2) by ring]
  have vr:a*(vA-o)^2+b*(vB-o)^2=(a*(vA-o)+b*(vB-o))^2/S+a*b/S*(vA-vB)^2:=by
   rw [show S=a+b by linarith];field_simp [show a+b≠0 by linarith];ring
  have E0:0≤q5M e q+q5M f a:=by nlinarith only [pe,pf,he,hf,dp]
  have g1:=q5Y (cb.2.2.2.2.2.2 h2).le (by positivity:0≤a*(vA-o)^2+b*(vB-o)^2)
  have p1:=q5Y c6.le (q51 hq.le (q53 p0 cp.le))
  rw [show q5K k*(q*(P/q5K k))=q*P by field_simp] at p1;have k1:1≤k:=by linarith
  rw [← vr] at lt;unfold q5R;linarith [q5Z lt mp,qs u,q5X (qs vs) hq.le,
   q5X (q5i k1 vA).1 hA.le,q5X (q5i k1 vB).1 hB.le,g1,q5Y c6.le E0,p1,
   show 5/(3*(k+1)^2)*(a*(vA-o)^2+b*(vB-o)^2) =
    5*(a*((vA-o)^2/(3*(k+1)^2))+b*((vB-o)^2/(3*(k+1)^2))) by ring,
   show q5S k*(6*q*d*(P/q5K k))=5*(6/5*d*q5S k*(q*(P/q5K k))) by ring,
   show q5S k*(24/5*d*(q5M e q+q5M f a))=4*(6/5*d*q5S k*(q5M e q +
    q5M f a)) by ring,show 0≤q5S k*(8*max 0 (u-1/2)+8*k*(min u (1-u)-o)^2) by positivity]
 cases A<;>simp only [q5u,q5s,q5A,q5B,Bool.false_eq_true,↓reduceIte] at wl0 nq hv hz ⊢
 · refine rx (q5c cp hB hA hq (by linarith) (by linarith) (by linarith)).1
    (q5Da h2 hk hq hA hB hs he hf ef eh fh e2 ed f2 fd (by simpa using nq) hv hz rfl rfl rfl rfl rfl
      rfl rfl)
 · refine rx (q5c cp hq hA hB hs (by linarith) (by linarith)).1
    (q5Db h2 hk hq hA hB hs he hf ef eh fh e2 f2 wl0 (fun {w} hw hl=>by
      have:=(le_div_iff₀ dp).mp (((q5Y c6.le hw).trans hl).trans p4)
      have e1:6/5*d*q5S k*w*d=6/5*(d^2*w*q5S k):=by ring
      exact le_of_mul_le_mul_right (by linarith [this,e1]) mp)
     (by simpa using nq) hv hz rfl rfl rfl rfl rfl rfl rfl)

private lemma q5E {M K : ℕ} {π : Fin M → Fin 3} (hv : ValidPeriodSpread 2 K M 3 π)
 {y : ℕ} (hy : y ∈ Finset.Ico (K * M) (2 * (K * M))) (s : Fin 3) (j : ℕ)
 (h1 : K * M ≤ 2 ^ j * boundaryPre π s y) (h2 : 2 ^ j * boundaryPre π s y < 2 * (K * M)) :
 boundaryNext 2 K π s y=2^j*boundaryPre π s y := by
 obtain ⟨gm,pr⟩:=boundaryNext_spec hv s hy;rw [Finset.mem_Ico] at gm;unfold boundaryNext at gm ⊢
 suffices boundaryShift 2 K π s y=j by rw [this]
 by_contra ne;rcases lt_or_gt_of_ne ne with h|h;swap; · exact h1.not_gt (pr j h)
 have c1:=Nat.mul_le_mul_right (boundaryPre π s y)
  (by simpa [pow_succ'] using Nat.pow_le_pow_right two_pos h:2*2^boundaryShift 2 K π s y≤2^j)
 rw [Nat.mul_assoc] at c1;have:=(Nat.mul_le_mul_left 2 gm.1).trans c1;omega

private lemma q5F {c k a b r v e : ℝ} (hc : 0 < c) (hd : 0 < 2 * k + 1) (ha : 0 < a) (hb : 0 < b)
 (hr : 0 < r) (hs : a + b + r = 1) (v0 : 0 ≤ v) (v1 : v ≤ 1) (ve : v = 2 * (k +
 1) * a - 2 * e - k) :
 c*max 0 ((2*k+1)*(a-k/(2*k+1))-2*e-r)*max 0 (1-v-r)/b ≤
 min (min (q5P c a b r v) (q5P c a r b v)) (q5P c r a b v) := by
 set s:=(2*k+1)*(a-k/(2*k+1))-2*e-r;have e1:v-a-r=s:=by rw [ve];dsimp [s];field_simp;ring
 by_cases h:s≤0∨1-v-r≤0
 · have:max 0 s*max 0 (1-v-r)=0:=by rcases h with h|h<;>simp [max_eq_left h]
   rw [mul_assoc,this,mul_zero,zero_div]
   exact le_min (le_min (q5c hc ha hb hr hs v0 v1).1 (q5c hc ha hr hb (by linarith) v0 v1).1)
    (q5c hc hr ha hb (by linarith) v0 v1).1
 push Not at h;rw [max_eq_right h.1.le,max_eq_right h.2.le]
 refine le_min (le_min ?_ ?_) ?_<;>unfold q5P
 · rw [if_neg (by linarith),if_pos (by linarith),q5M,← mul_div_assoc,show b-(v-a)=1-v-r by linarith]
   exact q5J (by nlinarith [mul_pos hc h.2]) hb.le
 · rw [if_neg (by linarith),if_neg (by linarith),e1,← mul_div_assoc]
   exact q5J (by nlinarith [mul_pos hc h.1]) hb.le
 · rw [if_neg (by linarith),if_neg (by linarith),show v-r-a=s by linarith,← mul_div_assoc]
   exact q5J (by nlinarith [mul_pos hc h.1]) hb.le

private lemma q5Ga {M K : ℕ} {f : Fin 3 → ℕ} {π : Fin M → Fin 3} (M0 : 0 < M)
 (hc : IsContiguousRansSpread f π) {y : ℕ} (yK : y / M = K) {p : Fin 3 → ℝ}
 (pp : ∀ s, 0 < p s) (ps : p 0 + p 1 + p 2 = 1) (pe : ∀ s, (f s : ℝ) / M = p s)
 {u c e ef : ℝ} {z : Fin 3 → ℝ} {A : Bool} {s0 sB : Fin 3} (u0 : 0 ≤ u) (u1 : u < 1)
 (hu : u = (y % M : ℕ) / (M : ℝ)) (hA : A = if u ≤ p 0 + p 1 / 2 then true else false)
 (h0s : s0 = if A then 0 else 2) (hBs : sB = if A then 2 else 0)
 (he : e = if A then max 0 (p 0 - u) else max 0 (u - (p 0 + p 1)))
 (hf : ef = if A then max 0 (u - p 0) else max 0 (p 0 + p 1 - u))
 (hz : ∀ s, z s = (q58 π s y : ℕ) / (M : ℝ)) :
 0≤e∧0≤ef∧e*ef=0∧e≤p s0∧2*ef≤p 1 ∧
 u=q5u A (p s0) e ef∧q5R c (p s0) (p 1) e ef=q5P c (p 0) (p 1) (p 2) u ∧
 z s0=q5s A K (p s0) e∧z 1=q5A A K (p 1) ef∧z sB=q5B A K (p sB) := by
 subst he hf h0s hBs;have m0:(0:ℝ)<M:=Nat.cast_pos.mpr M0
 have zb (s):z s=K*p s+min (max 0 (u-(cumFreq f s:ℝ)/M)) (p s):=by
  simp only [hz s,hu,boundaryPre,yK,contiguous_freq hc s,contiguous_prefixCount hc s]
  rw [Nat.cast_add,add_div,Nat.cast_mul,mul_div_assoc,pe s,q5k m0,pe s]
 have cf:=q5j f;have h0:=pp 0;have h1:=pp 1;have h2:=pp 2
 have z0:z 0=K*p 0+min u (p 0):=by rw [zb 0,cf.1];simp [max_eq_right u0]
 have z1:z 1=K*p 1+min (max 0 (u-p 0)) (p 1):=by rw [zb 1,cf.2.1,← pe 0]
 have z2:z 2=K*p 2+min (max 0 (u-(p 0+p 1))) (p 2):=by
  rw [zb 2,cf.2.2,Nat.cast_add,add_div,← pe 0,← pe 1]
 by_cases ca:u≤p 0+p 1/2
 · simp only [hA.trans (if_pos ca),↓reduceIte,q5R,q5P,q5M,q5u,q5s,q5A,q5B,
    z0,z1,z2,max_eq_left (by linarith:u-(p 0+p 1)≤0),min_eq_left h2.le]
   by_cases hp:u≤p 0
   · rw [if_pos hp,max_eq_right (by linarith),max_eq_left (by linarith),min_eq_left hp,
     min_eq_left h1.le]
     exact ⟨by linarith,le_rfl,by ring,by linarith,by linarith,by ring,by ring,by ring,by
       ring,by ring⟩
   · rw [if_neg hp,if_pos (by linarith),max_eq_left (by linarith),max_eq_right (by linarith),
      min_eq_right (by linarith),min_eq_left (by linarith)]
     exact ⟨le_rfl,by linarith,by ring,h0.le,by linarith,by ring,by ring,by ring,by
       ring,by ring⟩
 · simp only [hA.trans (if_neg ca),Bool.false_eq_true,↓reduceIte,q5R,q5P,q5M,
    q5u,q5s,q5A,q5B,z0,z1,z2,min_eq_right (by linarith:p 0≤u),max_eq_right (by linarith:0≤u-p 0)]
   by_cases hp:u≤p 0+p 1
   · rw [if_neg (by linarith),if_pos hp,max_eq_left (by linarith),max_eq_right (by linarith),
      min_eq_left h2.le,min_eq_left (by linarith)]
     exact ⟨le_rfl,by linarith,by ring,h2.le,by linarith,by linarith,by ring,by ring,by
       ring,by ring⟩
   · rw [if_neg (by linarith),if_neg hp,max_eq_right (by linarith),max_eq_left (by linarith),
      min_eq_left (by linarith),min_eq_right (by linarith)]
     exact ⟨by linarith,le_rfl,by ring,by linarith,by linarith,by linarith,
      by rw [show 1-u=p 2-(u-(p 0+p 1)) by linarith];ring,by ring,by ring,by ring⟩

private lemma q5Gc {M K : ℕ} {f : Fin 3 → ℕ} {k D : ℝ} (hK : 1 ≤ K) (hk : (K : ℝ) = k)
 {p dg z : Fin 3 → ℝ} {P : ℝ → ℝ} {A : Bool} {s0 sB sm sn : Fin 3} {q a b e ef u : ℝ}
 (M0 : 0 < M) (pp : ∀ s, 0 < p s) (pe : ∀ s, p s = f s / (M : ℝ)) (u1 : u < 1) (qp : 0 < q)
 (Ap : 0 < a) (Bp : 0 < b) (qs : q + a + b = 1) (e0 : 0 ≤ e) (f0 : 0 ≤ ef) (zf : e * ef = 0)
 (lq : e ≤ q) (fh : 2 * ef ≤ a) (ue : u = q5u A q e ef)
 (zv : z s0 = q5s A k q e ∧ z 1 = q5A A k a ef ∧ z sB = q5B A k b)
 (qa : q = p s0 ∧ a = p 1 ∧ b = p sB ∧ s0 = (if A then 0 else 2) ∧ sB = (if A then 2 else 0))
 (yq : D ≤ q5Q k u - q5R (q5K k) q a e ef) (bl : 0 ≤ 4 * (q5S k *
 (min u (1 - u) - k / (2 * k + 1)) - q5R (q5K k) q a e ef) + q5S k / (2 * k + 1))
 (ko : K = 1 → q5O q a e ef (q5u A q e ef) ∧ D ≤ q5U (q5u A q e ef) - q5R (q5K 1) q a e ef)
 (zg : ∀ s, dg s ≤ q5H k - q5N k) (pn : ∀ {v}, 0 ≤ v → v ≤ 1 → 0 ≤ P v)
 (sp : ∑ s, p s * dg s = q * dg s0 + a * dg 1 + b * dg sB)
 (pw : ∀ v, P v = (if A then q5P (q5K k) q a b else q5P (q5K k) b a q) v)
 (zk : ∀ s (j : ℕ), k ≤ 2 ^ j * z s → 2 ^ j * z s < k + 1 →
 dg s ≤ q5Q k (2 ^ j * z s - k) - P (2 ^ j * z s - k) ∧
 (K = 1 → dg s ≤ q5U (2 ^ j * z s - k) - P (2 ^ j * z s - k)))
 (nj : ∀ s (j : ℕ), (if 2 ≤ K then (1 / 8 : ℝ) else 1 / 4) ≤ p s →
 2 ^ j * z s < 2 * k → 2 ^ j * z s < k + 1)
 (mn : z sm = max (z 1) (z sB) ∧ z sn = min (z 1) (z sB) ∧ p sm = (if z 1 ≤ z sB then b else a) ∧
 p sn = (if z 1 ≤ z sB then a else b) ∧
 ∑ s, p s * dg s = q * dg s0 + p sm * dg sm + p sn * dg sn)
 (zl : ∀ t : ℝ, k ≤ t * z sm → 1 ≤ 2 * t * p sm)
 (s2 : k ≤ 2 * z s0 ∧ 2 * z s0 < k + 1) (b3 : 2 * z sm < k) (bp : k ≤ 4 * z sm) :
 4*D+5 * ∑ s, p s*dg s≤0∧(4*D+5 * ∑ s, p s*dg s=0→IsExtremalTernaryFreq K M f) := by
 subst hk;set k:ℝ:=(K:ℝ);set mr:ℝ:=(M:ℝ);set d:=2*k+1;set uk:=k/d
 set m:=q5S k;set c:=q5K k;set gp:=q5H k-q5N k;set p0:=q5R c q a e ef
 set th:ℝ:=if 2≤K then 1/8 else 1/4;set vs:=2*z s0-k
 have m0:0<mr:=Nat.cast_pos.mpr M0;have dp:0<d:=by positivity
 have cb:=q5h hK (a:=k) rfl;have ql (v):q5Q k v≤m*(min v (1-v)-uk):=sub_le_self _ (by positivity)
 have sd (h:4*D+5 * ∑ s,p s*dg s<0) :
     4*D+5 * ∑ s,p s*dg s≤0∧(4*D+5 * ∑ s,p s*dg s=0→IsExtremalTernaryFreq K M f) :=
  ⟨h.le,fun h0=>absurd h0 h.ne⟩
 have bc:=q5m hK (a:=k) rfl qp Ap e0 f0 zf lq fh u1 (by rw [ue];cases A<;>simp [q5u]) bl
 have c0:=zk s0 1 (by simpa using s2.1) (by simpa using s2.2);norm_num at c0;by_cases b4:k≤4*z sn
 · obtain ⟨l1,h1,lB,hB⟩ : k≤4*z 1∧4*z 1<2*k∧k≤4*z sB∧4*z sB<2*k:=by
    rw [mn.1] at b3 bp;rw [mn.2.1] at b4
    exact ⟨by linarith [q57 (z 1) (z sB)],by linarith [le_max_left (z 1) (z sB)],
     by linarith [q59 (z 1) (z sB)],by linarith [le_max_right (z 1) (z sB)]⟩
   have cq (s) (lo:k≤4*z s) (hi:4*z s<2*k) (p8:2≤K→1/8≤p s) :
       dg s≤q5Q k (4*z s-k):=by
    have h4:4*z s<k+1:=by
     by_cases h2:2≤K
     · have:=nj s 2 (by simp only [th,if_pos h2];exact p8 h2) (by norm_num;exact hi)
       norm_num at this;exact this
     obtain rfl:K=1:=by omega
     norm_num [k] at hi ⊢;linarith
    have:=(zk s 2 (by norm_num;exact lo) (by norm_num;exact h4)).1;norm_num at this
    linarith [pn (by linarith:0≤4*z s-k) (by linarith)]
   have c1:=cq 1 l1 h1 fun h2=>by
    have k2:2≤k:=q52 h2 rfl;have f2:=(bc.2.2.2.2.2.2.1 h2).2;have h':=zv.2.1▸l1
    rw [← qa.2.1];cases ca:A<;>simp only [ca,q5A,↓reduceIte,Bool.false_eq_true] at h'<;>
     nlinarith only [h',k2,f2,f0,Ap]
   have cB:=cq sB lB hB fun h2=>by
    have k2:2≤k:=q52 h2 rfl;have h':=zv.2.2▸lB
    rw [← qa.2.2.1];cases ca:A<;>simp only [ca,q5B,↓reduceIte,Bool.false_eq_true] at h'<;>
     nlinarith only [h',k2,Bp]
   by_cases ex:q=(if A then k else k+1)/d∧a=b∧e=0∧ef=0
   · obtain ⟨qe,ab,rfl,rfl⟩:=ex
     have qk:q5Q k uk=0:=by
      unfold q5Q;have:uk≤1-uk:=by
       dsimp only [uk];rw [le_sub_iff_add_le,← add_div,div_le_iff₀ dp];linarith
      rw [min_eq_left this];dsimp only [uk,d];ring
     have re:a=(1-q)/2:=by linarith
     have uu:u=uk∧vs=uk∧4*z 1-k=uk∧4*z sB-k=uk:=by
      dsimp [vs];rw [ue,zv.1,zv.2.1,zv.2.2,← ab,re,qe]
      cases A<;>simp only [q5u,q5s,q5A,q5B,↓reduceIte,Bool.false_eq_true,add_zero,sub_zero,uk]
      · refine ⟨?_,?_,?_,?_⟩<;>(field_simp [dp.ne'];dsimp only [d];ring)
      · refine ⟨trivial,?_,?_,?_⟩<;>(field_simp [dp.ne'];dsimp only [d];ring)
     have h0:=c0.1;dsimp only [vs,p0] at uu yq
     rw [uu.1,qk] at yq;simp only [q5R,q5M,zero_mul,zero_div,add_zero,mul_zero,sub_zero] at yq
     rw [uu.2.1,qk,zero_sub] at h0;rw [uu.2.2.1,qk] at c1;rw [uu.2.2.2,qk] at cB;refine ⟨by
      have pk:=pn (by positivity:0≤uk) (uu.1▸u1.le)
      rw [sp];linarith [yq,q5X (h0.trans (neg_nonpos.mpr pk)) qp.le,
       q5X c1 Ap.le,q5X cB Bp.le],fun _=>?_⟩
     have ml (s) {x w:ℝ} (hw:0<w) (h:p s=x/w):w*f s=x*(M:ℝ):=by
      rw [pe s,div_eq_div_iff m0.ne' hw.ne'] at h;linarith
     rw [qa.1,qa.2.2.2.1] at qe re;rw [qa.2.1] at ab re;rw [qa.2.2.1,qa.2.2.2.2] at ab
     cases ca:A<;>simp only [ca,↓reduceIte,Bool.false_eq_true] at qe ab re
     · have r':p 1=k/(2*d):=by rw [re,qe];field_simp [dp.ne'];dsimp only [d];ring
       dsimp only [d,k] at qe r' dp;exact Or.inr ⟨by exact_mod_cast ml 0 (by positivity) (ab▸r'),
        by exact_mod_cast ml 1 (by positivity) r',by exact_mod_cast ml 2 dp qe⟩
     · have r':p 1=(k+1)/(2*d):=by rw [re,qe];field_simp [dp.ne'];dsimp only [d];ring
       dsimp only [d,k] at qe r' dp
       exact Or.inl ⟨by exact_mod_cast ml 0 dp qe,by exact_mod_cast ml 1 (by positivity) r',
        by exact_mod_cast ml 2 (by positivity) (ab▸r')⟩
   · refine sd ?_;have br:=q5D hK (k:=k) rfl A qp Ap Bp qs e0 f0 zf lq fh ex (ue▸u1) (ue▸bl)
      (zv.1▸s2) (by rw [← zv.2.1,← zv.2.2];exact ⟨l1,h1,lB,hB⟩)
     have h0:=c0.1;rw [pw] at h0;rw [← ue,← zv.1,← zv.2.1,← zv.2.2] at br;rw [sp]
     linarith [br,yq,q5X h0 qp.le,q5X c1 Ap.le,q5X cB Bp.le]
 push Not at b4;refine sd ?_;rw [mn.2.2.2.2];by_cases h2:2≤K
 · have:1/8≤p sm:=by linarith [zl 4 bp]
   have h4:4*z sm<k+1:=by
    have:=nj sm 2 (by simp only [th,if_pos h2];exact this) (by norm_num;linarith)
    norm_num at this;exact this
   have cm:=(zk sm 2 (by norm_num;exact bp) (by norm_num;exact h4)).1;norm_num at cm
   have pc:p sn<1/8∨8*z sn<k+1:=by
    by_cases p8:p sn<1/8; · exact Or.inl p8
    by_cases h8:8*z sn<k; · exact Or.inr (by linarith)
    refine Or.inr ?_;have:=nj sn 3 (by simp only [th,if_pos h2];linarith) (by norm_num;linarith)
    norm_num at this;exact this
   have br:=q5n h2 (a:=k) rfl A qp Ap Bp qs e0 f0 zf lq fh (ue▸u1) (ue▸bl) (zv.1▸s2)
    (by rw [← zv.2.1,← zv.2.2,← mn.1,← mn.2.1,← mn.2.2.2.1];exact ⟨b4,bp,h4,pc⟩)
   rw [← ue,← zv.1,← zv.2.1,← zv.2.2,← mn.1,← mn.2.2.1,← mn.2.2.2.1] at br
   have p1:=pn (by linarith [s2.1]:0≤vs) (by linarith [s2.2])
   have p2:=pn (by linarith [bp]:0≤4*z sm-k) (by linarith [h4])
   have h0:=q5X (by dsimp only [vs] at p1 ⊢;linarith [c0.1,ql vs,p1]:
    dg s0≤m*(min vs (1-vs)-uk)) qp.le
   have hm:=q5X (by linarith [cm,ql (4*z sm-k),p2]:
    dg sm≤m*(min (4*z sm-k) (1-(4*z sm-k))-uk)) (pp sm).le
   dsimp only [p0,d,uk,m,c,vs] at yq h0 hm br
   linarith [br,yq,ql u,h0,hm,q5X ((zg sn).trans cb.1.le) (pp sn).le]
 · obtain rfl:K=1:=by omega
   obtain ⟨ok,dy⟩:=ko rfl;norm_num [k] at s2 b3 bp b4 zv zk zg c0
   have cm:=(zk sm 2 (by norm_num;exact bp) (by norm_num;linarith)).2;norm_num at cm
   have c1:=c0.2;have pm':=pn (by linarith:0≤4*z sm-1) (by linarith);have dn:dg sn≤q5W (z sn):=by
    unfold q5W;split_ifs with h8
    · have:=(zk sn 3 (by norm_num;exact h8.1) (by norm_num;exact h8.2)).2;norm_num at this
      linarith [pn (by linarith:0≤8*z sn-1) (by linarith)]
    · simpa [gp,k] using zg sn
   have t2:(1:ℝ)+1=2:=by norm_num
   cases ca:A<;>simp only [ca,q5u,q5s,q5A,q5B,↓reduceIte,Bool.false_eq_true,one_mul,t2] at ok dy zv
   · have h':=q5p qp Ap Bp qs e0 f0 zf lq fh ok (zv.1▸s2.1) (by linarith [zv.1,s2.2])
      (by rwa [← zv.2.1,← zv.2.2,← mn.2.1]) (by rw [← zv.2.1,← zv.2.2,← mn.1];linarith)
     rw [← zv.1,← zv.2.1,← zv.2.2,← mn.1,← mn.2.1,← mn.2.2.1,← mn.2.2.2.1] at h'
     rw [pw,if_neg (by simp [ca])] at c1;norm_num [c,k] at c1
     have hm:=q5X (by linarith [cm,pm']:dg sm≤q5U (4*z sm-1)) (pp sm).le
     linarith [h',dy,q5X c1 qp.le,hm,q5X dn (pp sn).le]
   · have h':=(q5q qp Ap Bp qs e0 f0 zf lq fh).2.2.2 ok (zv.1▸s2.1)
      (by linarith [zv.1,s2.2]) (by rwa [← zv.2.1,← zv.2.2,← mn.2.1])
      (by rwa [← zv.2.1,← zv.2.2,← mn.1])
     have e1:=mn.2.2.1;have e2:=mn.2.2.2.1;rw [zv.2.1,zv.2.2] at e1 e2
     rw [← e1,← e2,← zv.1,← zv.2.1,← zv.2.2,← mn.1,← mn.2.1] at h'
     have p1:=pn (by linarith [s2.1]:0≤2*z s0-1) (by linarith [s2.2])
     have h0:=q5X (by linarith [c1,p1]:dg s0≤q5U (2*z s0-1)) qp.le
     have hm:=q5X (by linarith [cm,pm']:dg sm≤q5U (4*z sm-1)) (pp sm).le
     linarith [h',dy,h0,hm,q5X dn (pp sn).le]

private lemma q5Gb {M K : ℕ} {f : Fin 3 → ℕ} {k D : ℝ} (hK : 1 ≤ K) (hk : (K : ℝ) = k)
 {p dg z : Fin 3 → ℝ} {P : ℝ → ℝ} {A : Bool} {s0 sB sm sn : Fin 3} {q a b e ef u : ℝ}
 (M0 : 0 < M) (pp : ∀ s, 0 < p s) (pe : ∀ s, p s = f s / (M : ℝ)) (u1 : u < 1) (qp : 0 < q)
 (Ap : 0 < a) (Bp : 0 < b) (qs : q + a + b = 1) (e0 : 0 ≤ e) (f0 : 0 ≤ ef) (zf : e * ef = 0)
 (lq : e ≤ q) (fh : 2 * ef ≤ a) (ue : u = q5u A q e ef)
 (zv : z s0 = q5s A k q e ∧ z 1 = q5A A k a ef ∧ z sB = q5B A k b)
 (qa : q = p s0 ∧ a = p 1 ∧ b = p sB ∧ s0 = (if A then 0 else 2) ∧ sB = (if A then 2 else 0))
 (yq : D ≤ q5Q k u - q5R (q5K k) q a e ef) (bl : 0 ≤ 4 * (q5S k *
 (min u (1 - u) - k / (2 * k + 1)) - q5R (q5K k) q a e ef) + q5S k / (2 * k + 1))
 (ko : K = 1 → q5O q a e ef (q5u A q e ef) ∧ D ≤ q5U (q5u A q e ef) - q5R (q5K 1) q a e ef)
 (zg : ∀ s, dg s ≤ q5H k - q5N k) (pn : ∀ {v}, 0 ≤ v → v ≤ 1 → 0 ≤ P v)
 (sp : ∑ s, p s * dg s = q * dg s0 + a * dg 1 + b * dg sB)
 (pw : ∀ v, P v = (if A then q5P (q5K k) q a b else q5P (q5K k) b a q) v)
 (zk : ∀ s (j : ℕ), k ≤ 2 ^ j * z s → 2 ^ j * z s < k + 1 →
 dg s ≤ q5Q k (2 ^ j * z s - k) - P (2 ^ j * z s - k) ∧
 (K = 1 → dg s ≤ q5U (2 ^ j * z s - k) - P (2 ^ j * z s - k)))
 (nj : ∀ s (j : ℕ), (if 2 ≤ K then (1 / 8 : ℝ) else 1 / 4) ≤ p s →
 2 ^ j * z s < 2 * k → 2 ^ j * z s < k + 1)
 (mn : z sm = max (z 1) (z sB) ∧ z sn = min (z 1) (z sB) ∧ p sm = (if z 1 ≤ z sB then b else a) ∧
 p sn = (if z 1 ≤ z sB then a else b) ∧
 ∑ s, p s * dg s = q * dg s0 + p sm * dg sm + p sn * dg sn)
 (zl : ∀ t : ℝ, k ≤ t * z sm → 1 ≤ 2 * t * p sm)
 (s2 : k ≤ 2 * z s0 ∧ 2 * z s0 < k + 1) :
 4*D+5 * ∑ s, p s*dg s≤0∧(4*D+5 * ∑ s, p s*dg s=0→IsExtremalTernaryFreq K M f) := by
 subst hk;set k:ℝ:=(K:ℝ);set mr:ℝ:=(M:ℝ);set d:=2*k+1;set uk:=k/d
 set m:=q5S k;set c:=q5K k;set gp:=q5H k-q5N k;set p0:=q5R c q a e ef
 set th:ℝ:=if 2≤K then 1/8 else 1/4;set vs:=2*z s0-k
 have k1:1≤k:=Nat.one_le_cast.mpr hK;have kp:0<k:=by positivity
 have m0:0<mr:=Nat.cast_pos.mpr M0;have dp:0<d:=by positivity
 have mp:0<m:=binarySlope_pos k1;have cp:0<c:=parabCoeff_pos (by positivity)
 have cb:=q5h hK (a:=k) rfl;have ql (v):q5Q k v≤m*(min v (1-v)-uk):=sub_le_self _ (by positivity)
 have sd (h:4*D+5 * ∑ s,p s*dg s<0) :
     4*D+5 * ∑ s,p s*dg s≤0∧(4*D+5 * ∑ s,p s*dg s=0→IsExtremalTernaryFreq K M f) :=
  ⟨h.le,fun h0=>absurd h0 h.ne⟩
 have bc:=q5m hK (a:=k) rfl qp Ap e0 f0 zf lq fh u1 (by rw [ue];cases A<;>simp [q5u]) bl
 have c0:=zk s0 1 (by simpa using s2.1) (by simpa using s2.2);norm_num at c0
 have ms:p sm+p sn=1-q:=by rw [mn.2.2.1,mn.2.2.2.1];split_ifs<;>linarith only [qs]
 by_cases zc:k≤z sm
 · refine sd ?_;obtain ⟨rfl,ca⟩ : K=1∧A=false:=by
    rw [mn.1,zv.2.1,zv.2.2] at zc;cases ca:A<;>simp only [ca,q5A,q5B,↓reduceIte,
     Bool.false_eq_true,le_max_iff] at zc
    · by_cases h2:2≤K;swap; · exact ⟨by omega,rfl⟩
      have k2:2≤k:=q52 h2 rfl;rw [zv.1,ca,q5s] at s2;simp only [Bool.false_eq_true,↓reduceIte] at s2
      have e2:=(bc.2.2.2.2.2.2.1 h2).1
      have:2/3≤a+b:=by rcases zc with h|h<;>nlinarith only [h,k2,f0,Ap,Bp]
      nlinarith only [this,s2.1,qs,e2,k2]
    · exfalso
      have f4:ef<4/27:=bc.2.2.1.trans_le (q5V (by positivity) (by norm_num) (by
       nlinarith only [k1,show d=2*k+1 from rfl]))
      have q4:1/4≤q:=by
       rw [zv.1,ca,q5s] at s2;simp only [↓reduceIte] at s2;nlinarith only [k1,e0,s2.1]
      rcases zc with h|h<;>nlinarith only [h,k1,qs,q4,Ap,Bp,f4]
   obtain ⟨ok,dy⟩:=ko rfl;simp only [ca,q5u,q5s,q5A,q5B,k,Nat.cast_one,one_mul,Bool.false_eq_true,
    ↓reduceIte] at ok dy zv zc s2
   have s2l:1≤2*(q+e):=by linarith only [zv.1,s2.1]
   have zm:z sm<2:=by
    rw [mn.1,zv.2.1,zv.2.2,max_lt_iff]
    exact ⟨by linarith only [qs,qp,Bp,f0],by linarith only [qs,qp,Ap]⟩
   have cm:=(zk sm 0 (by simpa [k]) (by norm_num [k];linarith only [zm])).2 rfl
   rw [show (1+1)*a-ef=2*a-ef by ring,show (1+1)*b=2*b by ring] at zv
   have h':=(q5q qp Ap Bp qs e0 f0 zf lq fh).2.2.1 ok s2l (by rwa [← zv.2.1,← zv.2.2,← mn.1])
   rw [← zv.1,← zv.2.1,← zv.2.2,← mn.1,← mn.2.2.1,← mn.2.2.2.1] at h'
   have c1:=c0.2 rfl;have dn:=zg sn
   have p1:=pn (by linarith only [s2.1] : 0≤2*z s0-1) (by linarith only [s2.2])
   have p2:=pn (by linarith only [zc] : 0≤z sm-1) (by linarith only [zm])
   norm_num [gp,k,vs] at c1 cm dn p1 ⊢;rw [mn.2.2.2.2]
   linarith only [dy,h',q5X (by linarith only [c1,p1] : dg s0≤q5U (2*z s0-1)) qp.le,
    q5X (by linarith only [cm,p2] : dg sm≤q5U (z sm-1)) (pp sm).le,q5X dn (pp sn).le]
 push Not at zc;by_cases b3:k≤2*z sm
 · refine sd ?_;have:1/4≤p sm:=by linarith [zl 2 b3]
   have mh:2*z sm<k+1:=by simpa using nj sm 1 (by dsimp [th];split_ifs<;>linarith) (by simpa)
   set vm:=2*z sm-k;have cm:=(zk sm 1 (by simpa) (by simpa)).1;norm_num at cm
   rw [mn.2.2.2.2];have dn:=(zg sn).trans cb.1.le;set ex:=if z 1≤z sB then (0:ℝ) else ef
   cases ca:A<;>simp only [ca,q5u,q5s,q5A,q5B,↓reduceIte,Bool.false_eq_true] at ue zv
   · have ve:vm=2*(k+1)*p sm-2*ex-k:=by
      dsimp [vm,ex];rw [mn.1,mn.2.2.1,zv.2.1,zv.2.2]
      split_ifs with h<;>[rw [max_eq_right h];rw [max_eq_left (le_of_not_ge h)]]<;>ring
     have se:vs=2*k*q+2*e-k:=by dsimp [vs];rw [zv.1];ring
     have p':q5R c a q ef e=p0:=by dsimp [p0,q5R];ring
     have br:=q5v hK (k:=k) rfl true (ea:=ex) (eb:=e) (pp sm) qp (pp sn) (by linarith only [ms,qs])
      e0 f0 zf qp Ap lq (by linarith only [f0,fh])
      (by rw [if_pos rfl];dsimp only [ex];rw [mn.2.2.1,mn.2.2.2.1];split_ifs<;>
       [exact ⟨rfl,Or.inr ⟨rfl,rfl⟩,rfl,fh⟩;exact ⟨rfl,Or.inl ⟨rfl,rfl⟩,rfl,fh⟩])
      (by simp only [↓reduceIte,← ue];exact u1)
      (by simp only [↓reduceIte];rw [← ue,p'];exact bl)
      (by linarith only [ve,b3]) (by linarith only [se,s2.1])
     simp only [↓reduceIte] at br;rw [← ue,p',← ve,← se] at br
     have up:=q5F cp dp (pp sm) qp (pp sn) (by linarith only [ms,qs])
      (by linarith only [b3]) (by linarith only [mh]) ve
     have hp:c*max 0 (d*(p sm-uk)-2*ex-p sn)*max 0 (1-vm-p sn)/q≤P vm:=by
      rw [pw,if_neg (by simp [ca]),mn.2.2.1,mn.2.2.2.1];rw [mn.2.2.1,mn.2.2.2.1] at up
      split_ifs at up ⊢
      · exact up.trans ((q57 _ _).trans (q59 _ _))
      · exact up.trans (q59 _ _)
     have p0':=pn (by linarith only [s2.1] : 0≤vs) (by linarith only [s2.2])
     have h1:=q5X (by dsimp only [vm] at hp ⊢;linarith only [cm,hp]:dg sm≤q5Q k vm -
      c*max 0 (d*(p sm-uk)-2*ex-p sn)*max 0 (1-vm-p sn)/q) (pp sm).le
     have h0:=q5X (by dsimp only [vs] at p0' ⊢;linarith only [c0.1,p0']:dg s0≤q5Q k vs) qp.le
     dsimp only [p0,d,uk,m,c,vs,vm] at yq h1 h0 dn br;linarith only [br,yq,h1,h0,q5X dn (pp sn).le]
   · have se:vs=2*(k+1)*q-2*e-k:=by dsimp [vs];rw [zv.1];ring
     have ve:vm=2*k*p sm+2*ex-k:=by
      dsimp [vm,ex];rw [mn.1,mn.2.2.1,zv.2.1,zv.2.2]
      split_ifs with h<;>[rw [max_eq_right h];rw [max_eq_left (le_of_not_ge h)]]<;>ring
     have u':q+ef-e=u:=by linarith only [ue]
     have br:=q5v hK (k:=k) rfl false (ea:=e) (eb:=ex) qp (pp sm) (pp sn)
      (by linarith only [ms,qs]) f0 e0 (mul_comm e ef▸zf) Ap qp (by linarith only [f0,fh]) lq
      (by rw [if_neg Bool.false_ne_true];dsimp only [ex];rw [mn.2.2.1,mn.2.2.2.1];split_ifs<;>
       [exact ⟨rfl,rfl,Or.inr ⟨rfl,rfl⟩,fh⟩;exact ⟨rfl,rfl,Or.inl ⟨rfl,rfl⟩,fh⟩])
      (by simp only [Bool.false_eq_true,↓reduceIte,u'];exact u1)
      (by simp only [Bool.false_eq_true,↓reduceIte,u'];exact bl)
      (by linarith only [se,s2.1]) (by linarith only [ve,b3])
     simp only [Bool.false_eq_true,↓reduceIte] at br;rw [u',← se,← ve] at br
     have up:=q5F cp dp qp (pp sm) (pp sn) (by linarith only [ms,qs])
      (by linarith only [s2.1]) (by linarith only [s2.2]) se
     have hp:c*max 0 (d*(q-uk)-2*e-p sn)*max 0 (1-vs-p sn)/p sm≤P vs:=by
      rw [pw,if_pos ca,mn.2.2.1,mn.2.2.2.1];rw [mn.2.2.1,mn.2.2.2.1] at up;split_ifs at up ⊢
      · exact up.trans ((q57 _ _).trans (q59 _ _))
      · exact up.trans ((q57 _ _).trans (q57 _ _))
     have pm':=pn (by linarith only [b3] : 0≤vm) (by linarith only [mh])
     have h0:=q5X (by dsimp only [vs] at hp ⊢;linarith only [c0.1,hp]:dg s0≤q5Q k vs -
      c*max 0 (d*(q-uk)-2*e-p sn)*max 0 (1-vs-p sn)/p sm) qp.le
     have h1:=q5X (by dsimp only [vm] at pm' ⊢;linarith only [cm,pm']:dg sm≤q5Q k vm) (pp sm).le
     dsimp only [p0,d,uk,m,c,vs,vm] at yq h0 h1 dn br;linarith only [br,yq,h0,h1,q5X dn (pp sn).le]
 push Not at b3;by_cases bp:4*z sm<k
 · refine sd ?_;rw [mn.1,zv.2.1,zv.2.2] at bp
   have ep:=(show 9/4*d*m*e≤(2*e+2*ef)*c by
    nlinarith only [cb.2.1,mul_pos dp mp,e0,f0,cp]).trans bc.2.2.2.2.1
   have ca:A=true:=by
    cases ca:A;swap; · rfl
    exfalso;rw [mul_max_of_nonneg _ _ (by norm_num)] at bp
    simp only [ca,q5A,q5B,Bool.false_eq_true,↓reduceIte,max_lt_iff] at bp
    have ab1:a+b<k/(2*(k+1))+ef :=
     ((lt_div_iff₀ (by positivity)).mpr
      (by linarith only [bp.1,bp.2]:(a+b)*(k+1)<k/2+ef)).trans_le
     (by rw [add_div,div_div]
         linarith only [(div_le_iff₀ (by linarith only [k1]:0<k+1)).mpr
          (by nlinarith only [k1,f0]:ef≤ef*(k+1))])
    have ku:k/(2*(k+1))-uk≤-1/(4*d):=by dsimp only [uk,d];field_simp;nlinarith only [k1]
    rw [ue,ca,q5u] at bl;simp only [Bool.false_eq_true,↓reduceIte] at bl
    have mu:=q5Z (by linarith only [qs,ab1,ku,q57 (1-q+e-ef) (1-(1-q+e-ef))] :
     min (1-q+e-ef) (1-(1-q+e-ef))-uk < -1/(4*d)+e) mp
    have em1:4*(m*e)≤9/4*d*m*e:=by nlinarith only [k1,show d=2*k+1 from rfl,q51 mp.le e0]
    linarith only [bl,ep,mu,em1,show 4*(m*(-1/(4*d)+e))+m/d=4*(m*e) by ring_nf]
   rw [mul_max_of_nonneg _ _ (by norm_num)] at bp
   simp only [ca,q5A,q5B,↓reduceIte,max_lt_iff] at bp;simp only [ca,q5s,↓reduceIte] at zv
   have:1/2<q:=by nlinarith only [bp.1,bp.2,qs,k1,f0]
   have qg:dg s0<m*(2*e-uk):=c0.1.trans_lt (by
    linarith [ql vs,q5Z (sub_lt_sub_right ((q59 vs (1-vs)).trans_lt
     (by change 1-(2*z s0-k)<2*e;nlinarith only [zv.1,‹1/2<q›,k1])) uk) mp,
     pn (by linarith only [s2.1]:0≤vs) (by linarith only [s2.2])])
   have dl':4*D≤2*(m/d)-9/4*d*m*e:=by
    linarith [ql u,q5X (q5b dp (x:=u)) mp.le,show 4*(m*(1/(2*d)))=2*(m/d) by ring_nf]
   have:10*q<9/4*d:=by
    by_cases h2:2≤K; · linarith [q52 h2 (a:=k) rfl,show q<1 by linarith]
    obtain rfl:K=1:=by omega
    have:=(bc.2.2.2.2.2.2.2 rfl).1;rw [zv.1] at s2;norm_num [k,d] at s2 ⊢;linarith
   have md:m/d≤m*uk:=by simpa only [mul_one_div] using q5X (q5J k1 dp.le) mp.le
   have r1:=q5X ((zg 1).trans cb.1.le) Ap.le;have rB:=q5X ((zg sB).trans cb.1.le) Bp.le
   have m5:0<m/(5*d):=div_pos mp (by positivity);have rs:a*(m/(5*d))+b*(m/(5*d))<1/10*(m/d):=by
    rw [show 1/10*(m/d)=1/2*(m/(5*d)) by ring_nf];nlinarith only [qs,‹1/2<q›,m5]
   have eq1:10*q*(m*e)≤9/4*d*m*e:=by nlinarith only [this,q51 mp.le e0]
   have qg':5*q*dg s0<10*q*(m*e)-5*q*(m*uk):=by
    linarith only [q5Z qg (by positivity:0<5*q),show 5*q*(m*(2*e-uk))=10*q*(m*e)-5*q*(m*uk) by ring]
   have qu:5/2*(m*uk)<5*q*(m*uk):=by nlinarith only [‹1/2<q›,mul_pos mp (div_pos kp dp)]
   dsimp only [d,uk,m] at r1 rB rs dl' md qg' eq1 qu
   rw [sp];linarith only [dl',qg',eq1,qu,md,r1,rB,rs]
 push Not at bp
 exact q5Gc hK rfl M0 pp pe u1 qp Ap Bp qs e0 f0 zf lq fh ue zv qa yq bl ko zg pn sp pw zk nj
  mn zl s2 b3 bp

private lemma q5G {M K : ℕ} {f : Fin 3 → ℕ} {π : Fin M → Fin 3} (hK : 1 ≤ K) (hM : 3 ≤ M)
 (hc : IsContiguousRansSpread f π) {y : ℕ} (hy : y ∈ Finset.Ico (K * M) (2 * (K * M))) :
 4*(Real.log 2*q56 π (q55 π) y)+5 * ∑ s : Fin 3, q55 π s *
 (Real.log 2*q56 π (q55 π) (boundaryNext 2 K π s y))≤9*q5N K ∧
 (4*(Real.log 2*q56 π (q55 π) y)+5 * ∑ s : Fin 3, q55 π s *
 (Real.log 2*q56 π (q55 π) (boundaryNext 2 K π s y))=9*q5N K →
 IsExtremalTernaryFreq K M f) := by
 have M0:0<M:=by omega
 have hv:ValidPeriodSpread 2 K M 3 π :=
  ⟨le_rfl,hK,M0,by omega,fun s=>(contiguous_freq hc s).symm▸hc.1 s⟩
 set p:=q55 π;set k:ℝ:=(K:ℝ);set mr:ℝ:=(M:ℝ);set d:=2*k+1
 set uk:=k/d;set m:=q5S k;set c:=q5K k;set gp:=q5H k-q5N k
 set dl:ℕ→ℝ:=fun x=>Real.log 2*q56 π p x-q5N k;set g:Fin 3→ℕ:=fun s=>boundaryNext 2 K π s y
 have k1:1≤k:=Nat.one_le_cast.mpr hK;have kp:0<k:=by positivity
 have m0:0<mr:=Nat.cast_pos.mpr M0;have dp:0<d:=by positivity
 have mp:0<m:=binarySlope_pos k1;have cp:0<c:=parabCoeff_pos kp
 have cb:=q5h hK (a:=k) rfl;have pe (s):p s=f s/mr:=by
  simp [p,mr,matchedSource,contiguous_freq hc s]
 have pp (s):0<p s:=(pe s).symm▸div_pos (Nat.cast_pos.mpr (hc.1 s)) m0;have ps:p 0+p 1+p 2=1:=by
  have:=hc.2.1;rw [Fin.sum_univ_three] at this
  rw [pe 0,pe 1,pe 2,← add_div,← add_div,div_eq_one_iff_eq m0.ne'];dsimp [mr]
  exact_mod_cast this
 have pn {v} (v0:0≤v) (v1:v≤1):0≤q5P c (p 0) (p 1) (p 2) v :=
  (q5c cp (pp 0) (pp 1) (pp 2) ps v0 v1).1
 have dh (x) (hx:x ∈ Finset.Ico (K*M) (2*(K*M))) :
     dl x≤gp∧(K+1≤x/M→dl x≤q5H (k+1)-q5N k):=by
  have b:=boundaryLocalKL_le_chordGap hv hx;refine ⟨by linarith,fun ge=>?_⟩
  have h1:k+1≤(x/M:ℕ):=by dsimp [k];exact_mod_cast ge
  rcases eq_or_lt_of_le h1 with h|h; · rw [← h] at b;linarith
  linarith [(spechtNat_strictAntiOn (Set.mem_Ioi.mpr (by positivity))
   (Set.mem_Ioi.mpr (by linarith)) h).le]
 have gm (s):g s ∈ Finset.Ico (K*M) (2*(K*M)):=(boundaryNext_spec hv s hy).1
 suffices H:4*dl y+5 * ∑ s,p s*dl (g s)≤0 ∧
     (4*dl y+5 * ∑ s,p s*dl (g s)=0→IsExtremalTernaryFreq K M f) by
  have:4*dl y+5 * ∑ s,p s*dl (g s)=4*(Real.log 2*q56 π p y) +
   5 * ∑ s,p s*(Real.log 2*q56 π p (g s))-9*q5N k:=by
   simp only [Fin.sum_univ_three,dl];linear_combination -5*q5N k*ps
  exact ⟨by linarith,fun e=>H.2 (by linarith)⟩
 have sd (h:4*dl y+5 * ∑ s,p s*dl (g s)<0) :
     4*dl y+5 * ∑ s,p s*dl (g s)≤0∧(4*dl y+5 * ∑ s,p s*dl (g s)=0→IsExtremalTernaryFreq K M f) :=
  ⟨h.le,fun e=>(h.ne e).elim⟩
 have cs:∑ s,p s*dl (g s)≤gp:=by
  rw [Fin.sum_univ_three];linarith [q5X (dh _ (gm 0)).1 (pp 0).le,
   q5X (dh _ (gm 1)).1 (pp 1).le,q5X (dh _ (gm 2)).1 (pp 2).le,show (p 0+p 1+p 2)*gp =
    gp by rw [ps,one_mul]]
 by_cases lv:K+1≤y/M
 · have ge:gp=q5H k-q5N k:=rfl
   exact sd (by linarith [(dh y hy).2 lv,spechtNat_step_gt_four_gap k1,
    binaryNat_lt_spechtNat k1,ge])
 have yK:y/M=K:=by have:=(Nat.le_div_iff_mul_le M0).mpr (Finset.mem_Ico.mp hy).1;omega
 set u:ℝ:=(y % M:ℕ)/mr;have u0:0≤u:=by positivity
 have u1:u<1:=(div_lt_one m0).mpr (Nat.cast_lt.mpr (Nat.mod_lt y M0))
 have ql (v):q5Q k v≤m*(min v (1-v)-uk):=sub_le_self _ (by positivity);by_cases b0:(10*k+9)/(10*d)≤u
 · refine sd ?_;set u9:=(10*k+9)/(10*d)
   have ht:=chordGap_tangent_le kp (u₀:=u9)
    ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩ ⟨u0,u1.le⟩
   have lg:=lt_trans (lt_add_of_pos_right _ (by positivity)) (q5I kp).1
   have:1/(k+u9)≤2/d:=q5V (by positivity) dp (by dsimp [u9,d];field_simp;nlinarith)
   have bl:=yK▸(boundaryLocalKL_le_chordGap hv hy).1
   linarith [show dl y≤chordGap k u9-q5N k by dsimp [dl,u,mr,k] at bl ⊢;nlinarith,
    cb.2.2.2.1,show gp=q5H k-q5N k from rfl]
 push Not at b0;have yn:=q5l hK M0 hc yK;set A:Bool:=if u≤p 0+p 1/2 then true else false
 set s0:Fin 3:=if A then 0 else 2;set sB:Fin 3:=if A then 2 else 0
 set q:=p s0;set a:=p 1;set b:=p sB;set e:=if A then max 0 (p 0-u) else max 0 (u-(p 0+p 1))
 set ef:=if A then max 0 (u-p 0) else max 0 (p 0+p 1-u);set p0:=q5R c q a e ef
 have qp:0<q:=pp s0;have Ap:0<a:=pp 1;have Bp:0<b:=pp sB
 have qs:q+a+b=1:=by dsimp [q,a,b,s0,sB];cases A<;>simp<;>linarith
 set z:Fin 3→ℝ:=fun s=>(q58 π s y:ℕ)/mr
 obtain ⟨e0,f0,zf,lq,fh,ue,zp,zv⟩ : 0≤e∧0≤ef∧e*ef=0∧e≤q∧2*ef≤a ∧
     u=q5u A q e ef∧p0=q5P c (p 0) (p 1) (p 2) u∧z s0=q5s A k q e∧z 1=q5A A k a ef∧z sB=q5B A k b :=
  q5Ga M0 hc yK pp ps (fun s=>(pe s).symm) u0 u1 rfl rfl rfl rfl rfl rfl fun _=>rfl
 have yq:dl y≤q5Q k u-p0:=zp▸yn.1;by_cases b1:4*(q5Q k u-p0)+m/d<0
 · exact sd (by linarith [cb.1,show 5*(m/(5*d))=m/d by ring_nf])
 push Not at b1;by_cases bt:K=1∧4*(q5T u-p0)+5*gp<0
 · exact sd (by linarith [zp▸yn.2.2 bt.1,bt.2])
 have bl:0≤4*(m*(min u (1-u)-uk)-p0)+m/d:=by linarith [ql u]
 set th:ℝ:=if 2≤K then 1/8 else 1/4;by_cases b2:∃ s,th≤p s∧K+1≤g s/M
 · refine sd ?_;obtain ⟨sh,ph,gh⟩:=b2
   have s':∑ s,p s*dl (g s)≤gp-p sh*(q5H k-q5H (k+1)):=by
    have hs:=q5X ((dh _ (gm sh)).2 gh) (pp sh).le
    have h0:=q5X (dh _ (gm 0)).1 (pp 0).le;have h1:=q5X (dh _ (gm 1)).1 (pp 1).le
    have h2:=q5X (dh _ (gm 2)).1 (pp 2).le;rw [Fin.sum_univ_three]
    have pg:(p 0+p 1+p 2)*gp=gp:=by rw [ps,one_mul]
    fin_cases sh<;>dsimp at hs ⊢<;>linarith [pg,show gp=q5H k-q5N k from rfl]
   have dg:dl y≤gp:=yn.2.1.trans (by linarith [pn u0 u1.le])
   have st:=sub_pos.mpr (spechtNat_strictAntiOn (Set.mem_Ioi.mpr kp)
    (Set.mem_Ioi.mpr (by positivity:0<k+1)) (by linarith))
   by_cases h2:2≤K
   · dsimp [th] at ph;rw [if_pos h2] at ph;linarith [cb.2.2.2.2.1 h2,q5Y ph st.le]
   · obtain rfl:K=1:=by omega
     norm_num [th,k,gp] at ph dg s' st ⊢;have sp1:(0:ℝ)<q5H 1-q5H 2:=sub_pos.mpr st
     linarith [spechtNat_lt_inv_eight_sq (a:=2) (by norm_num),q5e.2.2.1,q5e.2.2.2.2.1,
      binaryNat_lt_spechtNat (le_rfl:(1:ℝ)≤1),q5Y ph sp1.le]
 push Not at b2;have sc {s} {j a':ℕ} (h:(a':ℝ)≤2^j*z s):a' * M≤2^j*q58 π s y:=by
  have:=q5Y h m0.le
  rw [show z s=(q58 π s y:ℕ)/mr from rfl,mul_assoc,div_mul_cancel₀ _ m0.ne'] at this
  dsimp [mr] at this;exact_mod_cast this
 have sc' {s} {j a':ℕ} (h:(2:ℝ)^j*z s<a'):2^j*q58 π s y<a' * M:=by
  have:=mul_lt_mul_of_pos_right h m0
  rw [show z s=(q58 π s y:ℕ)/mr from rfl,mul_assoc,div_mul_cancel₀ _ m0.ne'] at this
  dsimp [mr] at this;exact_mod_cast this
 have zk (s) (j:ℕ) (lo:k≤2^j*z s) (hi:2^j*z s<k+1) :
     dl (g s)≤q5Q k (2^j*z s-k)-q5P c (p 0) (p 1) (p 2) (2^j*z s-k) ∧
     (K=1→dl (g s)≤q5U (2^j*z s-k)-q5P c (p 0) (p 1) (p 2) (2^j*z s-k)):=by
  have nl:=sc lo;have nh:=sc' (a':=K+1) (by push_cast;exact hi)
  have ge:(g s:ℕ)=2^j*q58 π s y:=q5E hv hy s j nl
   (by rw [← Nat.mul_assoc];exact nh.trans_le (Nat.mul_le_mul_right M (by omega)))
  have gd:g s/M=K:=le_antisymm
   (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul M0).mpr (ge▸nh)))
   ((Nat.le_div_iff_mul_le M0).mpr (ge▸nl))
  have dm:k*mr+(g s % M:ℕ)=(g s:ℕ):=by
   have:=Nat.div_add_mod (g s) M;rw [gd,mul_comm M K] at this;dsimp [k,mr]
   exact_mod_cast this
  have gn:=q5l hK M0 hc gd;rw [show (g s % M:ℕ)/(M:ℝ)=2^j*z s-k by
   have h1:(k*mr+(g s % M:ℕ))/mr=((2^j*q58 π s y:ℕ):ℝ)/mr :=
    congrArg (· / mr) (by rw [← ge];exact dm)
   push_cast at h1;rw [add_div,mul_div_cancel_right₀ _ m0.ne',mul_div_assoc] at h1
   dsimp only [z,mr,k] at h1 ⊢;linarith only [h1]] at gn
  refine ⟨gn.1,fun e1=>?_⟩;subst e1;have g2:=gn.2.2 rfl
  dsimp only [dl,c,p,k] at gn g2 ⊢;simp only [Nat.cast_one] at gn g2 ⊢;unfold q5U
  rw [← min_sub_sub_right,← min_sub_sub_right];exact le_min (le_min gn.1 g2) gn.2.1
 have nj (s) (j:ℕ) (ph:th≤p s) (hi:2^j*z s<2*k):2^j*z s<k+1:=by
  by_contra ge;have nl:=sc (a':=K+1) (by push_cast;linarith)
  have nh:=sc' (a':=2*K) (by push_cast;exact hi);exact ((Nat.le_div_iff_mul_le M0).mpr
   (by have ge:(g s:ℕ)=2^j*q58 π s y:=q5E hv hy s j ((Nat.mul_le_mul_right M (by
     omega)).trans nl) (by rwa [Nat.mul_assoc] at nh)
       exact ge▸nl)).not_gt (b2 s ph)
 have sp:∑ s,p s*dl (g s)=q*dl (g s0)+a*dl (g 1)+b*dl (g sB):=by
  rw [Fin.sum_univ_three];dsimp [q,a,b,s0,sB];cases A<;>simp;ring
 have pw (v):q5P c (p 0) (p 1) (p 2) v=(if A then q5P c q a b else q5P c b a q) v:=by
  dsimp [q,a,b,s0,sB];cases A<;>rfl
 have bc:=q5m hK rfl qp Ap e0 f0 zf lq fh u1 (by
   rw [ue];cases A; · exact Or.inr rfl
   exact Or.inl rfl) bl
 have ko (e1:K=1):q5O q a e ef (q5u A q e ef)∧dl y≤q5U (q5u A q e ef)-q5R (q5K 1) q a e ef:=by
  have kt:0≤4*(q5T u-p0)+5*gp:=le_of_not_gt fun h=>bt ⟨e1,h⟩;have y2:dl y≤q5T u-p0:=zp▸yn.2.2 e1
  have y1:dl y≤gp-p0:=zp▸yn.2.1;subst e1;rw [← ue]
  dsimp only [k,d,m,c,gp,p0] at b0 b1 kt yq y2 y1 ⊢;norm_num at b0 b1 kt yq y2 y1 ⊢
  refine ⟨⟨u0,b0,b1,kt⟩,?_⟩
  unfold q5U;rw [← min_sub_sub_right,← min_sub_sub_right];exact le_min (le_min yq y2) y1
 have z9 (h2:2≤K):(7/20:ℝ)≤(4*k-1)/(4*d)∧u<29/50:=by
  have:2≤k:=q52 h2 rfl
  exact ⟨q5V (by norm_num) (by positivity) (by linarith),b0.trans_le (q5V (by positivity) (by
    norm_num) (by linarith))⟩
 have k1a (e1:K=1):1/4<q-e:=by
  have ok:=(ko e1).1;obtain ⟨_,pl,ee⟩:=(q5o qp Ap e0 f0 zf lq fh).2.2.1 _
   (by cases A<;>simp [q5u]) ok
  have hq1:=ok.2.2.1;unfold q5Q at hq1;norm_num at hq1
  have mv:min (q5u A q e ef) (1-q5u A q e ef)=min (q-e+ef) (1-(q-e+ef)):=by
   cases A<;>simp only [q5u,↓reduceIte,Bool.false_eq_true]
   rw [show 1-(1-q+e-ef)=q-e+ef by ring,min_comm];congr 1;ring
  rw [mv] at hq1;by_cases v5:1/2<q-e+ef; · linarith only [v5,ee,e0]
  rw [min_eq_left (by linarith only [v5])] at hq1
  have m1:=q5e.2.2.2.2.2.1;have m2:=q5e.2.2.2.2.2.2.1;rcases eq_or_lt_of_le f0 with fz|fp
  · nlinarith only [hq1,pl,e0,fz,m1,m2]
  · nlinarith only [hq1,pl,e0,fp,m1,m2,q50 (q-e+ef-1/3)]
 have q4:1/4<q:=by
  by_cases h2:2≤K
  · have lo:(4*k-1)/(4*d)≤q-e+ef:=bc.2.1.trans (by
     rw [ue];cases A<;>simp only [q5u,↓reduceIte,Bool.false_eq_true]
     · exact (q59 _ _).trans (by linarith only)
     · exact q57 _ _)
    linarith only [lo,(z9 h2).1,(bc.2.2.2.2.2.2.1 h2).2,e0]
  · linarith only [k1a (by omega),e0]
 have qth:th≤q:=by dsimp [th];split_ifs<;>linarith
 by_cases za:k≤z s0
 · refine sd ?_;obtain ⟨rfl,ca⟩ : K=1∧A=true:=by
    have i1:=bc.2.1.trans (q57 u (1-u));by_cases h2:2≤K
    · exfalso;have k2:2≤k:=q52 h2 rfl;have e2:=(bc.2.2.2.2.2.2.1 h2).1
      obtain ⟨l7,i2⟩:=z9 h2;rw [zv.1] at za
      cases ca:A<;>simp only [ca,q5s,q5u,↓reduceIte,Bool.false_eq_true] at za ue
      · rw [ue] at i1;nlinarith only [l7,i1,za,f0,e2,k2]
      · rw [ue] at i2;nlinarith only [i2,za,f0,e2,k2]
    · obtain rfl:K=1:=by omega
      cases ca:A
      · exfalso;obtain ⟨ee,h9⟩:=bc.2.2.2.2.2.2.2 rfl
        rw [zv.1] at za;rw [ue] at i1
        simp only [ca,q5s,q5u,k,Nat.cast_one,Bool.false_eq_true,↓reduceIte,one_mul] at za i1
        rcases eq_or_lt_of_le e0 with ez|ep; · linarith only [za,ez,qs,Ap,Bp]
        have fz:=(q54 zf).resolve_left ep.ne';have e9:=h9 (by linarith only [za,ee,f0]) fz
        nlinarith only [za,i1,fz,e9]
      · exact ⟨rfl,rfl⟩
   obtain ⟨ok,dy⟩:=ko rfl;simp only [ca,q5u,q5s,k,Nat.cast_one,↓reduceIte] at ok dy zv za
   have h1:1≤2*q-e:=by linarith only [zv.1,za]
   have h2':2*q-e<2:=by linarith only [qs,Ap,Bp,e0]
   have c0:=(zk s0 0 (by simpa [k]) (by norm_num [k];linarith only [zv.1,h2'])).2 rfl
   have q1:=(q5q qp Ap Bp qs e0 f0 zf lq fh).1 ok h1
   have p1:=q5X (pn (by linarith only [h1] : 0≤2*q-e-1) (by linarith only [h2'])) qp.le
   have d1:=q5X (dh _ (gm 1)).1 Ap.le;have dB:=q5X (dh _ (gm sB)).1 Bp.le
   norm_num [zv.1,gp,k] at c0 d1 dB ⊢;rw [sp]
   have c0':=q5X (by linarith only [c0,show a=p 1 from rfl] :
    dl (g s0)≤q5U (2*q-e-1)-q5P c (p 0) a (p 2) (2*q-e-1)) qp.le
   linarith only [dy,c0',q1,p1,d1,dB,show (1-q)*(q5H 1-q5N 1)=a*(q5H 1-q5N 1)+b*(q5H 1-q5N 1) by
     linear_combination -(q5H 1-q5N 1)*qs]
 push Not at za;by_cases zb:2*z s0<k
 · refine sd ?_;obtain ⟨rfl,ca⟩ : K=1∧A=false:=by
    cases ca:A<;>simp only [ca,q5s,q5u,↓reduceIte,Bool.false_eq_true] at zv ue
    · by_cases h2:2≤K;swap; · exact ⟨by omega,rfl⟩
      exfalso;have k2:2≤k:=q52 h2 rfl;have u2:=(z9 h2).2;have de:d=2*k+1:=rfl
      have n4:=nj s0 2 qth (by norm_num;linarith only [zb]);norm_num at n4
      have q3:q<3/8:=by nlinarith only [n4,zv.1,e0,k2]
      have p2:12/5*d*m*ef≤4*p0 :=
       (by have c6:6/5*d*m<c:=cb.2.2.1 h2
           nlinarith only [c6,e0,f0,mul_pos dp mp] :
        12/5*d*m*ef≤(2*e+2*ef)*c).trans bc.2.2.2.2.1
      have uk2:2/5≤uk:=q5V (by norm_num) dp (by linarith only [k2,de])
      have mu:min u (1-u)≤q-e+ef:=(q59 _ _).trans (by linarith only [ue])
      have d5:5≤d:=by linarith only [k2,de]
      have md:m/d≤m/5:=(div_le_div_iff₀ dp (by norm_num)).mpr (q5X d5 mp.le);have f8:ef≤1/80:=by
       have i1:12*m*ef≤4*p0:=by nlinarith only [p2,d5,q51 mp.le f0]
       have i2:m*(min u (1-u)-uk)≤m*(q-e+ef-2/5) :=
        q5X (by linarith only [mu,uk2]) mp.le
       nlinarith only [bl,i1,i2,md,q3,e0,mp]
      linarith only [ue,u2,q3,f8,e0]
    · exfalso;by_cases h2:2≤K;swap
      · have e1:K=1:=by omega
        have hq:=k1a e1;subst e1;norm_num [k] at zv zb;rw [zv.1] at zb;linarith only [hq,zb,e0]
      have k2:2≤k:=q52 h2 rfl;have de:d=2*k+1:=rfl;have q1:q-e<k/(2*(k+1)) :=
       (lt_div_iff₀ (by positivity)).mpr (by nlinarith only [zv.1,zb,e0,k2])
      have pf:4*m*ef≤4*p0:=(show 4*m*ef≤(2*e+2*ef)*c by
       have mc:2*m<c:=by nlinarith only [cb.2.2.1 h2,k2,de,mp]
       nlinarith only [mc,e0,f0,cp]).trans bc.2.2.2.2.1
      have mu:m*(min u (1-u)-uk)<m*(k/(2*(k+1))+ef-uk) :=
       q5Z (by linarith only [q57 u (1-u),ue,q1]) mp
      have i1:0<4*(k/(2*(k+1))-uk)+1/d :=
       pos_of_mul_pos_right (by linarith only [bl,mu,pf,show m*(4*(k/(2*(k+1))-uk)+1/d) =
         4*(m*(k/(2*(k+1))+ef-uk))-4*m*ef+m/d by ring]) mp.le
      have i2:4*(k/(2*(k+1))-uk)+1/d=(1-k)/((k+1)*d):=by dsimp only [uk,d];field_simp;ring
      linarith only [i1,i2,div_nonpos_of_nonpos_of_nonneg (by linarith only [k2] : 1-k≤0)
       (by positivity:0≤(k+1)*d)]
   obtain ⟨ok,dy⟩:=ko rfl
   simp only [ca,q5u,q5s,k,Nat.cast_one,Bool.false_eq_true,↓reduceIte] at ok dy zv zb
   have h4:=nj s0 2 qth (by norm_num [k];linarith)
   have c0:=(zk s0 2 (by norm_num [k];linarith) h4).2 rfl
   have d1:=q5X (dh _ (gm 1)).1 Ap.le;have dB:=q5X (dh _ (gm sB)).1 Bp.le
   norm_num [zv.1,gp,k] at h4 c0 d1 dB ⊢;rw [sp]
   have q2:=(q5q qp Ap Bp qs e0 f0 zf lq fh).2.1 ok (by linarith only [q4,e0]) h4
   have p1:=q5X (pn (by linarith only [q4,e0] : 0≤4*(q+e)-1)
    (by linarith only [h4])) qp.le
   have c0':=q5X (by linarith only [c0,show a=p 1 from rfl] :
    dl (g s0)≤q5U (4*(q+e)-1)-q5P c (p 0) a (p 2) (4*(q+e)-1)) qp.le
   linarith only [dy,c0',q2,p1,d1,dB,show (1-q)*(q5H 1-q5N 1)=a*(q5H 1-q5N 1)+b*(q5H 1-q5N 1) by
     linear_combination -(q5H 1-q5N 1)*qs]
 push Not at zb;have s2:k≤2*z s0∧2*z s0<k+1:=⟨zb,by simpa using nj s0 1 qth (by simpa)⟩
 set vs:=2*z s0-k;have c0:=zk s0 1 (by simpa using s2.1) (by simpa using s2.2);norm_num at c0
 set sm:Fin 3:=if z 1≤z sB then sB else 1;set sn:Fin 3:=if z 1≤z sB then 1 else sB
 have mn:z sm=max (z 1) (z sB)∧z sn=min (z 1) (z sB) ∧
     p sm=(if z 1≤z sB then b else a)∧p sn=(if z 1≤z sB then a else b) ∧
     ∑ s,p s*dl (g s)=q*dl (g s0)+p sm*dl (g sm)+p sn*dl (g sn):=by
  rw [sp];dsimp [sm,sn,a,b];split_ifs with h <;>
   [exact ⟨(max_eq_right h).symm,(min_eq_left h).symm,rfl,rfl,by ring⟩;
    exact ⟨(max_eq_left (le_of_not_ge h)).symm,(min_eq_right (le_of_not_ge h)).symm,rfl,rfl,by
      ring⟩]
 have zl (t:ℝ) (h:k≤t*z sm):1≤2*t*p sm:=by
  have h':k≤t*max (q5A A k a ef) (q5B A k b):=by rwa [mn.1,zv.2.1,zv.2.2] at h
  rw [mn.2.2.1];split_ifs with c
  · have m':max (q5A A k a ef) (q5B A k b)=q5B A k b :=
     max_eq_right (by rwa [← zv.2.1,← zv.2.2])
    rw [m'] at h';cases ca:A<;>simp only [ca,q5B,↓reduceIte,Bool.false_eq_true] at h'
    · have tp:0<t:=by nlinarith only [h',k1,mul_pos (by linarith only [k1] : 0<k+1) Bp]
      nlinarith only [h',k1,mul_pos tp Bp]
    · have tp:0<t:=by nlinarith only [h',k1,mul_pos kp Bp]
      nlinarith only [h',k1,mul_pos tp Bp]
  · have m':max (q5A A k a ef) (q5B A k b)=q5A A k a ef :=
     max_eq_left (le_of_not_ge (by rwa [← zv.2.1,← zv.2.2]))
    rw [m'] at h';cases ca:A<;>simp only [ca,q5A,↓reduceIte,Bool.false_eq_true] at h'
    · have tp:0<t:=by nlinarith only [h',k1,show 0<(k+1)*a-ef by nlinarith only [k1,Ap,f0,fh]]
      nlinarith only [h',k1,mul_pos tp Ap,q51 tp.le f0]
    · have tp:0<t:=by nlinarith only [h',k1,show 0<k*a+ef by nlinarith only [k1,Ap,f0]]
      nlinarith only [h',k1,mul_pos tp Ap,q5X fh tp.le]
 exact q5Gb hK rfl (dg:=fun s=>dl (g s)) M0 pp pe u1 qp Ap Bp qs e0 f0 zf lq fh ue zv
  ⟨rfl,rfl,rfl,rfl,rfl⟩
  yq bl ko (fun s=>(dh _ (gm s)).1) pn sp pw zk nj mn zl s2

/-- Universal all-`K`, all-`M` ternary radix-`2` contiguous rANS upper bound and exact equality
characterization: for every `K >= 1`, `M >= 3`, and contiguous ternary spread `pi` with positive
frequencies `f = (f_0, f_1, f_2)` summing to `M`, the matched asymptotic redundancy satisfies
`R <= 1 - h_2(K / (2 K + 1))`, with equality if and only if `IsExtremalTernaryFreq K M f`. -/
theorem ternary_rans_universal_bound (K M : ℕ) (f : Fin 3 → ℕ) (π : Fin M → Fin 3) (R : ℝ)
    (hK : 1 ≤ K) (hM : 3 ≤ M) (hfp : ∀ s : Fin 3, 0 < f s) (hfs : ∑ s : Fin 3, f s = M)
    (hc : IsContiguousRansSpread f π) (hR : HasSpreadRedundancy 2 K π (matchedSource π) R) :
    R ≤ binarySupremum K ∧ (R = binarySupremum K ↔ IsExtremalTernaryFreq K M f) := by
 have M0:0<M:=by omega
 have hv:ValidPeriodSpread 2 K M 3 π :=
  ⟨le_rfl,hK,M0,by omega,fun s=>(contiguous_freq hc s).symm▸hfp s⟩
 set p:=matchedSource π;set S:=Finset.Ico (K*M) (2*(K*M));have hq:=matchedSource_valid M0 hv.2.2.2.2
 obtain ⟨ν,hν⟩:=exists_boundaryStationary 2 K π p hv hq
 have Re:=hasSpreadRedundancy_unique hv hR (boundary_chain_duality 2 K π p ν hv hq hν).2.1
 set F : ℕ → ℝ:=fun y=>Real.log 2*boundaryLocalKL π p y
 set G : ℕ → ℝ:=fun y=>4*F y+5 * ∑ s,p s*F (boundaryNext 2 K π s y)
 have h9:∑ y ∈ S,ν y*G y=9*(Real.log 2*R):=by
  have c1:∑ y ∈ S,ν y*G y=4 * ∑ y ∈ S,ν y*F y +
      5 * ∑ y ∈ S,ν y * ∑ s,p s*F (boundaryNext 2 K π s y):=by
   simp only [G,mul_add,Finset.sum_add_distrib]
   congr 1<;>rw [Finset.mul_sum]<;>exact Finset.sum_congr rfl fun _ _=>by ring
  rw [c1,boundaryStationary_expect hv hν F,show ∑ y ∈ S,ν y*F y=Real.log 2*R by
   rw [Re,Finset.mul_sum];exact Finset.sum_congr rfl fun _ _=>by dsimp [F];ring];ring
 have la:∀ y ∈ S,ν y*G y≤ν y*(9*q5N K):=fun y hy=>q5X (q5G hK hM hc hy).1 (hν.1 y)
 have rh:∑ y ∈ S,ν y*(9*q5N K)=9*q5N K:=by rw [← Finset.sum_mul,hν.2.2.1,one_mul]
 have bn:=binarySupremum_eq_binaryNat K hK
 refine ⟨by rw [bn,le_div_iff₀ log_two_pos,mul_comm];linarith [Finset.sum_le_sum la],
  ⟨fun eq=>?_,fun ex=>?_⟩⟩
 · have al:=(Finset.sum_eq_sum_iff_of_le la).mp
    (by rw [h9,rh,eq,bn,mul_div_cancel₀ _ log_two_ne_zero])
   obtain ⟨y,hy,vp⟩ : ∃ y ∈ S,0<ν y:=by
    by_contra hn;push Not at hn
    linarith [hν.2.2.1,Finset.sum_eq_zero fun y hy=>le_antisymm (hn y hy) (hν.1 y)]
   exact (q5G hK hM hc hy).2 (mul_left_cancel₀ vp.ne' (al y hy))
 · have cf:=q5j f;rw [Fin.sum_univ_three] at hfs
   have em {x y} (h:(2*K+1)*x=(2*K+1)*y):=Nat.eq_of_mul_eq_mul_left (by omega:0<2*K+1) h
   obtain ⟨r,hr,rf,bp⟩ : ∃ r<M,(2*K+1)*r=K*M∧∀ s,
       (min (r-cumFreq f s) (f s)=0∨min (r-cumFreq f s) (f s)=f s) ∧
       ∃ j,2^j*(K*f s+min (r-cumFreq f s) (f s))=K*M+r:=by
    rcases ex with ⟨h0,h1,h2⟩|⟨h0,h1,h2⟩
    · refine ⟨f 0,by have:=hfp 1;have:=hfp 2;omega,h0,fun s=>?_⟩;fin_cases s<;>dsimp
      · rw [cf.1,Nat.sub_zero,min_self]
        exact ⟨Or.inr rfl,1,em (by nlinarith)⟩
      · rw [cf.2.1,Nat.sub_self,zero_min]
        exact ⟨Or.inl rfl,2,em (by nlinarith)⟩
      · rw [cf.2.2,Nat.sub_eq_zero_of_le (Nat.le_add_right _ _),zero_min]
        exact ⟨Or.inl rfl,2,em (by nlinarith)⟩
    · have rf:(2*K+1)*(f 0+f 1)=K*M:=by nlinarith
      refine ⟨f 0+f 1,by have:=hfp 2;omega,rf,fun s=>?_⟩;fin_cases s<;>dsimp
      · rw [cf.1,Nat.sub_zero,min_eq_right (Nat.le_add_right _ _)]
        exact ⟨Or.inr rfl,2,em (by nlinarith)⟩
      · rw [cf.2.1,Nat.add_sub_cancel_left,min_self]
        exact ⟨Or.inr rfl,2,em (by nlinarith)⟩
      · rw [cf.2.2,Nat.sub_self,zero_min]
        exact ⟨Or.inl rfl,1,em (by nlinarith)⟩
   have cg (s):chordGap K ((min (r-cumFreq f s) (f s) : ℕ)/(f s : ℝ))=0:=by
    rcases (bp s).1 with h|h<;>simp [h,chordGap,Nat.cast_ne_zero.mpr (hfp s).ne']
   set y:=K*M+r;have hy:y ∈ S:=Finset.mem_Ico.mpr ⟨by omega,by dsimp [y];nlinarith⟩
   have dv:y/M=K∧y % M=r:=by
    have:y=r+M*K:=by dsimp [y];ring
    exact ⟨by rw [this,Nat.add_mul_div_left _ _ M0,Nat.div_eq_of_lt hr,zero_add],
     by rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]⟩
   have fx (s):boundaryNext 2 K π s y=y:=by
    obtain ⟨_,j,hj⟩:=bp s;have e' : boundaryPre π s y=K*f s+min (r-cumFreq f s) (f s):=by
     simp [boundaryPre,dv,contiguous_freq hc,contiguous_prefixCount hc]
    exact (q5E hv hy s j (e'▸hj▸(Finset.mem_Ico.mp hy).1)
     (e'▸hj▸(Finset.mem_Ico.mp hy).2)).trans (e'▸hj)
   have rs:=boundaryLocalKL_residual_identity π M0 hv.2.2.2.2
    ((Nat.le_mul_of_pos_left M hK).trans (Finset.mem_Ico.mp hy).1)
   simp only [dv,contiguous_prefixCount hc,contiguous_freq hc,cg,mul_zero,
    Finset.sum_const_zero,sub_zero] at rs
   set δ : ℕ → ℝ:=fun x=>if y=x then 1 else 0
   have hδ : IsBoundaryStationary 2 K π p δ:=⟨fun _=>by dsimp [δ];split_ifs<;>norm_num,
    fun x hx=>if_neg fun h:y=x=>hx (h▸hy),
    by rw [Finset.sum_ite_eq _ y fun _=>(1 : ℝ),if_pos hy],fun x _=>by
     simp only [δ,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq];rw [if_pos hy];by_cases he:y=x
     · subst he;rw [Finset.filter_true_of_mem fun s _=>fx s,hq.2,if_pos rfl]
     · rw [Finset.filter_false_of_mem fun s _ h=>he ((fx s).symm.trans h),Finset.sum_empty,
        if_neg he]⟩
   rw [hasSpreadRedundancy_unique hv hR (boundary_chain_duality 2 K π p δ hv hq hδ).2.1]
   simp only [δ,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,bn,eq_div_iff log_two_ne_zero]
   rw [if_pos hy,mul_comm,rs,show (r : ℝ)/M=K/(2*(K : ℝ)+1) from (div_eq_div_iff (by
     positivity) (by positivity)).mpr (by
       linarith [show (2*(K : ℝ)+1)*r=K*M by exact_mod_cast rf])];rfl
/-- Exact all-`K` radix-`2` ternary worst-case streaming rANS redundancy collapse
`r_2(2 ^ kappa; 3) = r_2^{<=}(2 ^ kappa; 3) = 1 - h_2(2 ^ kappa / (2 * 2 ^ kappa + 1))`,
strict gap below `U(2 ^ kappa)`, strict unattainability on every dyadic table size `M = 2 ^ m`,
explicit `K = 1` value `5 / 3 - log_2 3`, and strict four-symbol separation `r_2(1; 3) < r_2(1; 4)`.
-/
theorem ternary_radix_two_exact_supremum (κ : ℕ) :
    worstCaseRedundancy 1 κ 3 = binarySupremum (2 ^ κ) ∧
    cumWorstCaseRedundancy 1 κ 3 = binarySupremum (2 ^ κ) ∧
    binarySupremum (2 ^ κ) < spechtRedundancy (2 ^ κ) ∧
    (∀ R ∈ ransRedundancySet 1 κ 3, R < binarySupremum (2 ^ κ)) ∧
    worstCaseRedundancy 1 0 3 = 5 / 3 - Real.log 3 / Real.log 2 ∧
    worstCaseRedundancy 1 0 3 < worstCaseRedundancy 1 0 4 := by
 have st (k) (R) (hR:R ∈ ransRedundancySet 1 k 3):R<binarySupremum (2^k):=by
  obtain ⟨m,f,hm,hR⟩:=hR;have s:=hm.2.2.2;rw [Fin.sum_univ_three] at s
  obtain ⟨le,iff⟩:=ternary_rans_universal_bound (2^k) (2^m) f _ R Nat.one_le_two_pow
   (by have:=hm.2.2.1 0;have:=hm.2.2.1 1;have:=hm.2.2.1 2;omega) hm.2.2.1 hm.2.2.2
   (ransSpread_isContiguous hm.2.1 hm.2.2.1 hm.2.2.2) ((contiguous_hasRansRedundancy_iff hm R).mp
    hR)
  refine lt_of_le_of_ne le fun eq=>?_
  rcases iff.mp eq with ⟨f0,_,_⟩|⟨_,_,f2⟩
  · exact two_mul_add_one_not_dvd_two_pow (K:=2^k) Nat.one_le_two_pow ⟨f 0,by
      rw [pow_add,← f0]⟩
  · have k0:1≤2^k:=Nat.one_le_two_pow
    have cm:=(Nat.coprime_comm.mp (Nat.prime_two.coprime_iff_not_dvd.mpr
     (by omega:¬ 2 ∣ 2*2^k+1))).pow_right m
    have:=Nat.le_of_dvd (by omega) (cm.dvd_of_dvd_mul_right ⟨f 2,f2.symm⟩);omega
 have ea (k):worstCaseRedundancy 1 k 3=binarySupremum (2^k):=by
  have t3:prefixTreeDepth (2^1) 3=2:=by norm_num [prefixTreeDepth]
  have ct:=caterpillar_rans_point_lower_bound 1 k 3 2 le_rfl (by norm_num) (by rw [t3];norm_num)
  rw [t3] at ct
  refine le_antisymm ((isLUB_le_iff (rans_redundancy_wellposed 1 k 3 le_rfl (by omega)).2.1).mpr
   fun R hR=>(st k R hR).le) ?_
  rw [binarySupremum_eq_binaryNat _ Nat.one_le_two_pow];refine (le_of_eq ?_).trans ct
  unfold binaryNat;congr 2;push_cast
  have:(0 : ℝ)<2*2^k+1:=by positivity
  rw [div_eq_div_iff this.ne' (by linarith)];ring
 refine ⟨ea κ,?_,(binary_radix_two_exact_supremum κ).2.2.1,st κ,
  by rw [ea 0,pow_zero,binarySupremum_one],by
   rw [ea 0,pow_zero]
   exact four_symbol_radix_two_separation.2.1.trans_le four_symbol_radix_two_separation.1⟩
 obtain ⟨_,_,lb,_,le,_⟩:=rans_redundancy_wellposed 1 κ 3 le_rfl (by omega)
 refine le_antisymm ((isLUB_le_iff lb).mpr ?_) (ea κ▸le)
 rintro R ⟨σ,hσ,hR⟩;have:=Finset.mem_Icc.mp hσ
 rcases (by omega : σ=1∨σ=2∨σ=3) with rfl|rfl|rfl
 · have h1:=worstCaseRedundancy_one 1 κ le_rfl ▸
    (rans_redundancy_wellposed 1 κ 1 le_rfl le_rfl).2.1.1 hR
   have hK:1≤2^κ:=Nat.one_le_two_pow;linarith [(binarySupremum_eq_binaryNat _ hK).symm▸div_pos
    (lt_trans (by positivity) (binaryNat_gt (Nat.one_le_cast.mpr hK))) log_two_pos]
 · exact ((binary_radix_two_exact_supremum κ).2.2.2.1 R hR).le
 · exact (st κ R hR).le

/-! ## Section 6: Sharp All-Radix Phase Transition at `sigma = b` and `Theta(1 / w)` Word Law -/

private lemma q6ml {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
 mul_le_mul_of_nonneg_left h hc
private lemma q6mr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
 mul_le_mul_of_nonneg_right h hc
private lemma q6dl {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (h : c ≤ b) : a / b ≤ a / c :=
 div_le_div_of_nonneg_left ha hc h
private lemma q6dr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c :=
 div_le_div_of_nonneg_right h hc
private lemma q6d (y : ℕ) {M : ℕ} (hM : 0 < M) : y < (y / M + 1) * M := by
 have := Nat.div_add_mod y M; have := Nat.mod_lt y hM; rw [add_mul, one_mul, mul_comm]; omega
private lemma q6v {e x y : ℕ} (hy : y % 2 = 1) (h : 2 ^ e ∣ x * y) : 2 ^ e ∣ x :=
 ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left e).dvd_of_dvd_mul_right h
private lemma q6r {M σ : ℕ} (π : Fin M → Fin σ) (hM : 0 < M) {y : ℕ} (hy : (0 : ℝ) < y) :
    ∑ s, (boundaryPre π s y : ℝ) / y = 1 := by
 simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, ← div_eq_mul_inv,
  show ∑ s, (boundaryPre π s y : ℝ) = y by exact_mod_cast boundaryPre_sum π hM y, div_self hy.ne']
private lemma q6k {M σ : ℕ} (π : Fin M → Fin σ) (hM : 0 < M)
    (hfp : ∀ s, 0 < spreadFreq π s) (s0 : Fin σ) {y : ℕ} (hy : M ≤ y) :
    Real.log 2 * boundaryLocalKL π (matchedSource π) y ≤
      (1 - matchedSource π s0) / (2 * ((y / M : ℕ) : ℝ) ^ 2) := by
 let pc := spreadPrefixCount π; set p := matchedSource π; have hp := matchedSource_valid hM hfp
 set a : ℝ := ((y / M : ℕ) : ℝ); set u : ℝ := ((y % M : ℕ) : ℝ) / M
 have ha : 0 < a := Nat.cast_pos.mpr (Nat.div_pos hy hM); have hMr : (0 : ℝ) < M := by positivity
 have hu : u ∈ Set.Icc 0 1 :=
  ⟨by positivity, ((div_lt_one hMr).mpr (Nat.cast_lt.mpr (Nat.mod_lt y hM))).le⟩
 let ξ : Fin σ → ℝ := fun s => (pc s (y % M) : ℝ) / spreadFreq π s
 have hξ : ∀ s, ξ s ∈ Set.Icc 0 1 := fun s => ⟨by positivity,
  (div_le_one (Nat.cast_pos.mpr (hfp s))).mpr (Nat.cast_le.mpr (spreadPrefixCount_le_freq π s _))⟩
 have hln : ∑ s, p s * (ξ s - u) = 0 := by
  have ht : ∀ s, p s * ξ s = (pc s (y % M) : ℝ) * (M : ℝ)⁻¹ := fun s => by
   have : (spreadFreq π s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hfp s).ne'
   simp only [p, matchedSource, ξ]; field_simp
  have hm : ∑ s, p s * ξ s = u := by
   simp_rw [ht]; rw [← Finset.sum_mul, ← div_eq_mul_inv]
   exact congrArg (· / (M : ℝ)) (by exact_mod_cast spreadPrefixCount_sum π (Nat.mod_lt y hM).le)
  simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hm, ← Finset.sum_mul, hp.2, one_mul, sub_self]
 set d0 := 1 / (a + u) - Real.log (1 + 1 / a)
 have hlb := Finset.sum_le_sum (s := Finset.univ) fun s _ =>
  q6ml (chordGap_strong_concave ha hu (hξ s)).1 (hp.1 s).le
 have hl : ∑ s, p s * (chordGap a u + d0 * (ξ s - u) - (ξ s - u) ^ 2 / (2 * a ^ 2)) =
   chordGap a u - (∑ s, p s * (ξ s - u) ^ 2) / (2 * a ^ 2) := by
  have : ∀ s, p s * (chordGap a u + d0 * (ξ s - u) - (ξ s - u) ^ 2 / (2 * a ^ 2)) =
    p s * chordGap a u + d0 * (p s * (ξ s - u)) - p s * (ξ s - u) ^ 2 * (2 * a ^ 2)⁻¹ :=
   fun _ => by rw [div_eq_mul_inv]; ring
  simp_rw [this]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
   ← Finset.mul_sum, ← Finset.sum_mul, ← div_eq_mul_inv, hp.2, one_mul, hln, mul_zero, add_zero]
 have hbs : ∑ s, p s * (ξ s - ξ s0) ^ 2 = (∑ s, p s * (ξ s - u) ^ 2) + (u - ξ s0) ^ 2 := by
  have : ∀ s, p s * (ξ s - ξ s0) ^ 2 =
    p s * (ξ s - u) ^ 2 + 2 * (u - ξ s0) * (p s * (ξ s - u)) + p s * (u - ξ s0) ^ 2 :=
   fun _ => by ring
  simp_rw [this]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
   ← Finset.sum_mul, hln, hp.2]; ring
 have hbd : ∑ s, p s * (ξ s - ξ s0) ^ 2 ≤ 1 - p s0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s0), sub_self, sq, mul_zero, mul_zero, zero_add]
  refine (Finset.sum_le_sum fun s _ => ?_).trans_eq
   (by linarith [hp.2, Finset.add_sum_erase Finset.univ p (Finset.mem_univ s0)])
  simpa using q6ml
   (show (ξ s - ξ s0) ^ 2 ≤ 1 by nlinarith [(hξ s).1, (hξ s).2, (hξ s0).1, (hξ s0).2]) (hp.1 s).le
 have hr : Real.log 2 * boundaryLocalKL π p y = chordGap a u - ∑ s, p s * chordGap a (ξ s) :=
  boundaryLocalKL_residual_identity π hM hfp hy
 linarith [q6dr (show ∑ s, p s * (ξ s - u) ^ 2 ≤ 1 - p s0 by
  nlinarith [sq_nonneg (u - ξ s0)]) (by positivity : 0 ≤ 2 * a ^ 2)]
private lemma q6e {M σ b K : ℕ} {π : Fin M → Fin σ} {ν : ℕ → ℝ} {ε : ℝ}
    (hv : ValidPeriodSpread b K M σ π) (hν : IsBoundaryStationary b K π (matchedSource π) ν)
    (hσ : 0 < σ) (hε : 0 < ε) (B : Finset ℕ)
    (hesc : ∀ y ∈ B, ∃ s, 1 / (2 * (σ : ℝ)) ≤ matchedSource π s ∧ boundaryNext b K π s y ∉ B)
    (hgd : ∀ y ∈ Finset.Ico (K * M) (b * (K * M)), y ∉ B →
      Real.log 2 * boundaryLocalKL π (matchedSource π) y ≤ (1 - ε) * spechtNat K) :
    ∑ y ∈ Finset.Ico (K * M) (b * (K * M)),
      ν y * (Real.log 2 * boundaryLocalKL π (matchedSource π) y) ≤
      (1 - ε / (2 * (σ : ℝ) + 1)) * spechtNat K := by
 let U := spechtNat K; let nx := boundaryNext b K π
 set S := Finset.Ico (K * M) (b * (K * M)); set p := matchedSource π
 have hp := matchedSource_valid hv.2.2.1 hv.2.2.2.2; have hσp : (0 : ℝ) < σ := Nat.cast_pos.mpr hσ
 let g : ℕ → ℝ := fun y => if y ∈ B then 0 else 1
 have hgn : ∀ z, 0 ≤ g z := fun z => by dsimp only [g]; split_ifs <;> norm_num
 have hlb := Finset.sum_le_sum (s := S) fun y _ => q6ml
  (show (1 - g y) * (1 / (2 * (σ : ℝ))) ≤ ∑ s, p s * g (nx s y) by
   by_cases h : y ∈ B
   · obtain ⟨s0, hps, hn⟩ := hesc y h; simp only [g, if_pos h, sub_zero, one_mul]
     exact (show 1 / (2 * (σ : ℝ)) ≤ p s0 * g (nx s0 y) by
      dsimp only [g]; rwa [if_neg hn, mul_one]).trans (Finset.single_le_sum
      (f := fun s => p s * g (nx s y))
      (fun s _ => mul_nonneg (hp.1 s).le (hgn _)) (Finset.mem_univ s0))
   · simp only [g, if_neg h, sub_self, zero_mul]
     exact Finset.sum_nonneg fun s _ => mul_nonneg (hp.1 s).le (hgn _)) (hν.1 y)
 rw [boundaryStationary_expect hv hν g] at hlb
 have hll : ∑ y ∈ S, ν y * ((1 - g y) * (1 / (2 * (σ : ℝ)))) =
   (1 - ∑ y ∈ S, ν y * g y) * (1 / (2 * (σ : ℝ))) := by
  have : ∀ y, ν y * ((1 - g y) * (1 / (2 * (σ : ℝ)))) =
    (ν y - ν y * g y) * (1 / (2 * (σ : ℝ))) := fun _ => by ring
  simp_rw [this]; rw [← Finset.sum_mul, Finset.sum_sub_distrib, hν.2.2.1]
 rw [hll] at hlb; have hmg : 1 / (2 * (σ : ℝ) + 1) ≤ ∑ y ∈ S, ν y * g y := by
  rw [div_le_iff₀ (by positivity)]; have := q6mr hlb (by positivity : (0 : ℝ) ≤ 2 * σ)
  rw [mul_assoc, one_div_mul_cancel (by positivity), mul_one] at this; linarith
 have hpt := Finset.sum_le_sum (s := S) fun y hy => q6ml
  (show Real.log 2 * boundaryLocalKL π p y ≤ (1 - ε * g y) * U by
   by_cases h : y ∈ B
   · simp only [g, if_pos h, mul_zero, sub_zero, one_mul]
     have hk := boundaryLocalKL_le_chordGap hv hy; exact hk.1.trans (hk.2.1.trans hk.2.2)
   · simpa only [g, if_neg h, mul_one] using hgd y hy h) (hν.1 y)
 have hr : ∑ y ∈ S, ν y * ((1 - ε * g y) * U) =
   U - (∑ y ∈ S, ν y * g y) * (ε * U) := by
  have : ∀ y, ν y * ((1 - ε * g y) * U) =
    ν y * U - ν y * g y * (ε * U) := fun _ => by ring
  simp_rw [this]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hν.2.2.1, one_mul]
 have := q6mr hmg (mul_pos hε (spechtNat_pos (Nat.cast_pos.mpr hv.2.1))).le
 rw [show (1 - ε / (2 * (σ : ℝ) + 1)) * U =
  U - 1 / (2 * (σ : ℝ) + 1) * (ε * U) by ring]; linarith
private lemma q6t {η K a : ℝ} (hη : 0 < η) (hi : η ≤ 1 / 256) (hK : 1 ≤ K) (h4 : 4 < η * K)
    (ha : (1 + 3 / 4 * η) * K < a) :
    1 / (8 * a ^ 2) ≤ (1 - η ^ 2) * (1 / (2 * (2 * K + 1) ^ 2)) := by
 refine (q6dl zero_le_one (by positivity)
  (by nlinarith [show 0 < (1 + 3 / 4 * η) * K by positivity] :
   8 * ((1 + 3 / 4 * η) * K) ^ 2 ≤ 8 * a ^ 2)).trans ?_
 rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
 have h2 : η ^ 2 ≤ η := by nlinarith
 have hc : 1 + 3 / 8 * η ≤ (1 - η ^ 2) * (1 + 3 / 4 * η) ^ 2 := by
  have : 0 ≤ 9 / 8 - 7 / 16 * η - 3 / 2 * η ^ 2 - 9 / 16 * η ^ 3 := by
   linarith [show η ^ 3 ≤ η by nlinarith]
  nlinarith [mul_nonneg hη.le this]
 nlinarith [q6mr hc (by positivity : 0 ≤ 8 * K ^ 2), show 8 * K + 2 < 3 * η * K ^ 2 by nlinarith]

/-- Uniform sub-radix one-step escape upper bound: for every integer radix `b >= 4`, scale `K >= 1`,
period `M >= 1`, alphabet size `2 <= sigma < b`, and valid period-`M` spread `pi`, the matched
asymptotic mean redundancy stays uniformly bounded away from `U(K)` by a multiplicative gap
`1 / (4096 * b ^ 2 * (2 * sigma + 1))` independent of `K` and `M`. -/
theorem sub_radix_escape_upper_bound {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (R : ℝ)
    (hb : 4 ≤ b) (hσ2 : 2 ≤ σ) (hσb : σ < b) (hv : ValidPeriodSpread b K M σ π)
    (hR : HasSpreadRedundancy b K π (matchedSource π) R) :
    R ≤ (1 - 1 / (4096 * (b : ℝ) ^ 2 * (2 * (σ : ℝ) + 1))) * spechtRedundancy K := by
 let U := spechtNat; let pc := spreadPrefixCount π
 have hK := hv.2.1; have hM := hv.2.2.1; have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
 let z := boundaryPre π; let sh := boundaryShift b K π; let nx := boundaryNext b K π
 set p := matchedSource π; let kl := boundaryLocalKL π p
 have hp := matchedSource_valid hM hv.2.2.2.2
 obtain ⟨ν, hν⟩ := exists_boundaryStationary b K π p hv hp
 set S := Finset.Ico (K * M) (b * (K * M)); have hRq : R = ∑ y ∈ S, ν y * kl y :=
  hasSpreadRedundancy_unique hv hR (boundary_chain_duality b K π p ν hv hp hν).2.1
 let Kr : ℝ := K; let br : ℝ := b; let σr : ℝ := σ; let u0 := spechtOptU Kr
 have hKr : 1 ≤ Kr := Nat.one_le_cast.mpr hK; have hbr : 4 ≤ br := Nat.ofNat_le_cast.mpr hb
 have hσr : 2 ≤ σr := Nat.ofNat_le_cast.mpr hσ2
 set ε : ℝ := 1 / (4096 * br ^ 2); have hεp : 0 < ε := by positivity
 have hUg : 1 / (2 * (2 * Kr + 1) ^ 2) < U Kr :=
  (binaryNat_gt hKr).trans (binaryNat_lt_spechtNat hKr)
 have hUl := spechtNat_lt_inv_eight_sq hKr; have hUp : 0 < U Kr := lt_trans (by positivity) hUg
 suffices hn : ∑ y ∈ S, ν y * (Real.log 2 * kl y) ≤ (1 - ε / (2 * σr + 1)) * U Kr by
  rw [hRq, spechtRedundancy_eq, ← mul_div_assoc, le_div_iff₀' log_two_pos, Finset.mul_sum]
  simpa only [ε, div_div, mul_left_comm (Real.log 2)] using hn
 by_cases hdm : ∃ s0, (31 : ℝ) / 32 ≤ p s0
 · obtain ⟨s0, hs0⟩ := hdm
   refine (Finset.sum_le_sum fun y hy => q6ml ?_ (hν.1 y)).trans_eq
    (by rw [← Finset.sum_mul, hν.2.2.1, one_mul])
   have hy1 := (Finset.mem_Ico.mp hy).1
   have hag : Kr ≤ (y / M : ℕ) := Nat.cast_le.mpr ((Nat.le_div_iff_mul_le hM).mpr hy1)
   have h1 : (1 - p s0) / (2 * ((y / M : ℕ) : ℝ) ^ 2) ≤ (1 / 32) / (2 * Kr ^ 2) :=
    div_le_div₀ (by norm_num) (by linarith) (by positivity) (by nlinarith)
   have h2 : (1 : ℝ) / 32 / (2 * Kr ^ 2) ≤ 9 / 10 * (1 / (2 * (2 * Kr + 1) ^ 2)) := by
    rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
   have h3 : ε / (2 * σr + 1) ≤ 1 / 10 := by
    simp only [ε, div_div]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
   exact ((q6k π hM hv.2.2.2.2 s0 ((Nat.le_mul_of_pos_left M hK).trans hy1)).trans h1).trans
    ((h2.trans (q6ml hUg.le (by norm_num))).trans
     (q6mr (by linarith) hUp.le))
 · push Not at hdm; set η : ℝ := 1 / (64 * br); have hηp : 0 < η := by positivity
   have hηi : η ≤ 1 / 256 := by
    simp only [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
   have hσ1 : σr ≤ br - 1 := by linarith [show (σ : ℝ) + 1 ≤ b by exact_mod_cast hσb]
   have hpu : ∀ s y, (z s y : ℝ) ≤ ((y / M : ℕ) + 1) * (p s * M) := fun s y => by
    have : z s y ≤ (y / M + 1) * spreadFreq π s := by
     dsimp only [z]; rw [boundaryPre, add_mul, one_mul]
     exact Nat.add_le_add_left (spreadPrefixCount_le_freq π s _) _
    simpa only [p, matchedSource, div_mul_cancel₀ _ hMr.ne'] using
     (by exact_mod_cast this : (z s y : ℝ) ≤ ((y / M : ℕ) + 1) * spreadFreq π s)
   have hpg : ∀ y ∈ S, ∃ s, (y : ℝ) ≤ σr * z s y ∧ 1 / (2 * σr) ≤ p s := fun y hy => by
    obtain ⟨s, hs⟩ : ∃ s, (y : ℝ) ≤ σr * z s y := by
     by_contra h; push Not at h
     have := Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun s _ => h s
     simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at this
     rw [show ∑ s, (z s y : ℝ) = y by exact_mod_cast boundaryPre_sum π hM y] at this
     linarith only [this]
    have ha1 : (1 : ℝ) ≤ (y / M : ℕ) :=
     Nat.one_le_cast.mpr (hK.trans ((Nat.le_div_iff_mul_le hM).mpr (Finset.mem_Ico.mp hy).1))
    have h1 := (by exact_mod_cast Nat.div_mul_le_self y M : ((y / M : ℕ) : ℝ) * M ≤ y).trans
     (hs.trans (q6ml (hpu s y) (by positivity)))
    refine ⟨s, hs, (div_le_iff₀' (by positivity)).mpr ?_⟩
    nlinarith [mul_pos (by positivity : (0 : ℝ) < (y / M : ℕ)) hMr,
     mul_nonneg (by positivity : 0 ≤ σr) (mul_nonneg (hp.1 s).le hMr.le)]
   have hjm : ∀ (s : Fin σ) (y : ℕ), (y : ℝ) ≤ σr * z s y →
     sh s y ≠ 0 → br / (br - 1) * y ≤ nx s y :=
    fun s y hsz hne => by
     have hbp : br ≤ (b : ℝ) ^ sh s y := by
      simpa only [br, pow_one, Nat.cast_pow] using Nat.cast_le (α := ℝ).mpr
       (Nat.pow_le_pow_right (by omega : 1 ≤ b) (Nat.pos_of_ne_zero hne))
     have hzg : (y : ℝ) / (br - 1) ≤ z s y := by
      rw [div_le_iff₀ (by linarith), mul_comm]; exact hsz.trans (q6mr hσ1 (Nat.cast_nonneg _))
     dsimp only [nx]; rw [div_mul_eq_mul_div, mul_div_assoc, boundaryNext]; push_cast
     exact (q6ml hzg (by positivity)).trans (q6mr hbp (Nat.cast_nonneg _))
   by_cases hKs : K ≤ 256 * b
   · have hKrs : Kr ≤ 256 * br := by dsimp only [Kr, br]; exact_mod_cast hKs
     refine q6e hv hν (by omega) hεp
      (S.filter fun y => y / M = K ∧ |((y % M : ℕ) : ℝ) / M - u0| < η) ?_ ?_
     · intro y hyB; obtain ⟨hyS, hay, hdy⟩ := Finset.mem_filter.mp hyB
       obtain ⟨s, hsz, hsp⟩ := hpg y hyS; refine ⟨s, hsp, fun hm => ?_⟩
       obtain ⟨_, hag, hdg⟩ := Finset.mem_filter.mp hm
       have hdv : ∀ z, z / M = K → (z : ℝ) = Kr * M + (z % M : ℕ) := fun z hz => by
        have := Nat.div_add_mod z M; rw [hz, mul_comm] at this; dsimp [Kr]; exact_mod_cast this.symm
       have hdf : |(nx s y : ℝ) - y| < 2 * η * M := by
        rw [← div_lt_iff₀ hMr, ← abs_of_pos hMr, ← abs_div, show ((nx s y : ℝ) -
         y) / M = (((nx s y % M : ℕ) : ℝ) / M - u0) -
         (((y % M : ℕ) : ℝ) / M - u0) by rw [hdv _ hag, hdv _ hay]; field_simp; ring]
        exact (abs_sub _ _).trans_lt (by linarith)
       by_cases hj0 : sh s y = 0
       · dsimp only [sh] at hj0; simp only [nx, boundaryNext, hj0, pow_zero, one_mul] at hdf
         have hnr : (pc s (y % M) : ℝ) ≤ (y % M : ℕ) := Nat.cast_le.mpr
          ((Finset.single_le_sum (f := fun t => pc t (y % M))
           (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans_eq
           (spreadPrefixCount_sum π (Nat.mod_lt y hM).le))
         have hdz : (z s y : ℝ) = Kr * (p s * M) + pc s (y % M) := by
          dsimp [z]; rw [boundaryPre, hay]; push_cast
          simp [p, matchedSource, div_mul_cancel₀ _ hMr.ne', Kr, pc]
         linarith [(abs_lt.mp hdf).1, hdv y hay, hdz, hnr, q6mr hηi hMr.le,
          show (M : ℝ) / 32 ≤ Kr * M - Kr * (p s * M) by
           nlinarith [hdm s, mul_pos (by positivity : 0 < Kr) hMr]]
       · have hj := hjm s y hsz hj0; have hb1 : br - 1 ≠ 0 := by linarith
         rw [show br / (br - 1) * (y : ℝ) = y + y / (br - 1) by field_simp; ring] at hj
         have hym : (M : ℝ) ≤ y :=
          Nat.cast_le.mpr ((Nat.le_mul_of_pos_left M hK).trans (Finset.mem_Ico.mp hyS).1)
         have h2 : 2 * η * M ≤ (y : ℝ) / (br - 1) := by
          rw [show 2 * η * M = (M : ℝ) / (32 * br) by simp only [η]; ring]
          exact (q6dl hMr.le (by linarith) (by linarith)).trans (q6dr hym (by linarith))
         linarith [(abs_lt.mp hdf).2]
     · intro y hyS hnB; have hk := boundaryLocalKL_le_chordGap hv hyS
       rcases eq_or_lt_of_le ((Nat.le_div_iff_mul_le hM).mpr (Finset.mem_Ico.mp hyS).1) with ha | ha
       · have f0 : η ≤ |((y % M : ℕ) : ℝ) / M - u0| :=
          le_of_not_gt fun h => hnB (Finset.mem_filter.mpr ⟨hyS, ha.symm, h⟩)
         have hsd := (chordGap_specht_sandwich (by positivity : 0 < Kr)
          ⟨by positivity, ((div_lt_one hMr).mpr (Nat.cast_lt.mpr (Nat.mod_lt y hM))).le⟩).1
         have hsq := q6dr
          ((pow_le_pow_left₀ hηp.le f0 2).trans_eq (sq_abs _))
          (by positivity : 0 ≤ 2 * (Kr + 1) ^ 2)
         have hgp : ε * U Kr ≤ η ^ 2 / (2 * (Kr + 1) ^ 2) := (q6ml hUl.le hεp.le).trans (by
           simp only [ε, η]; rw [one_div_mul_one_div, one_div_pow, div_div]
           rw [show (64 * br) ^ 2 = 4096 * br ^ 2 by ring]
           exact q6dl zero_le_one (by positivity)
            (q6ml (by nlinarith only [hKr]) (by positivity)))
         have h1 := hk.1; rw [← ha] at h1; linarith
       · have ha1 : Kr + 1 ≤ (y / M : ℕ) := by dsimp only [Kr]; exact_mod_cast (ha : K + 1 ≤ y / M)
         have hmn := spechtNat_strictAntiOn.antitoneOn (Set.mem_Ioi.mpr (by positivity))
          (Set.mem_Ioi.mpr (by linarith)) ha1
         have hgp : ε * U Kr ≤ 1 / (2 * (Kr + 2) ^ 2 * (2 * Kr + 3)) :=
          (q6ml hUl.le hεp.le).trans (by
           simp only [ε]; rw [one_div_mul_one_div]; refine q6dl zero_le_one (by positivity) ?_
           have : 2 * (Kr + 2) ^ 2 * (2 * Kr + 3) ≤ 9270 * br * Kr ^ 2 := by
            nlinarith [show (Kr + 2) ^ 2 ≤ 9 * Kr ^ 2 by nlinarith]
           nlinarith [sq_nonneg Kr, show 9270 * br ≤ 32768 * br ^ 2 by nlinarith])
         linarith [hk.1, hk.2.1, hmn, spechtNat_step_drop hKr, hgp]
   · have hKb : 256 * br < Kr := by dsimp only [Kr, br]; exact_mod_cast (by omega : 256 * b < K)
     refine q6e hv hν (by omega) hεp (S.filter fun y => (y : ℝ) < (1 + η) * (Kr * M)) ?_ ?_
     · intro y hyB; obtain ⟨hyS, hyl⟩ := Finset.mem_filter.mp hyB
       obtain ⟨s, hsz, hsp⟩ := hpg y hyS
       refine ⟨s, hsp, fun hm => not_le.mpr (Finset.mem_filter.mp hm).2 ?_⟩
       have hmd : ((y / M : ℕ) : ℝ) * M ≤ y := by exact_mod_cast Nat.div_mul_le_self y M
       have hal : ((y / M : ℕ) : ℝ) < (1 + η) * Kr :=
        lt_of_mul_lt_mul_right (by linarith only [hmd, hyl]) hMr.le
       have h1 : (((y / M : ℕ) : ℝ) + 1) * p s < Kr := by
        have h0 : (((y / M : ℕ) : ℝ) + 1) * p s < ((1 + 1 / 256) * Kr + 1) * (31 / 32) :=
         mul_lt_mul'' (by nlinarith only [hal, hηi, hKr]) (hdm s) (by positivity) (hp.1 s).le
        linarith only [h0, hKb, hbr]
       have hzl : (z s y : ℝ) < Kr * M :=
        (hpu s y).trans_lt (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right h1 hMr)
       have hj0 : sh s y ≠ 0 := fun h0 => by
        have := (Finset.mem_Ico.mp (boundaryNext_spec hv s hyS).1).1
        dsimp only [sh] at h0; simp only [boundaryNext, h0, pow_zero, one_mul] at this
        exact hzl.not_ge (by dsimp only [Kr]; exact_mod_cast this)
       have h1η : 1 + η ≤ br / (br - 1) := by
        simp only [η]; rw [le_div_iff₀ (by linarith), show (1 + 1 / (64 * br)) * (br - 1) =
         br - 1 + (br - 1) / (64 * br) by ring]
        have : (br - 1) / (64 * br) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hbr])
        linarith only [this]
       have hyg : Kr * M ≤ (y : ℝ) := by dsimp only [Kr]; exact_mod_cast (Finset.mem_Ico.mp hyS).1
       exact (q6mr h1η (by positivity)).trans
        ((q6ml hyg (div_nonneg (by positivity) (by linarith))).trans
         (hjm s y hsz hj0))
     · intro y hyS hnB; have hyg := le_of_not_gt fun h => hnB (Finset.mem_filter.mpr ⟨hyS, h⟩)
       have hηK : 4 < η * Kr := by
        simp only [η]; rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]; linarith only [hKb]
       have hyl : (y : ℝ) < (((y / M : ℕ) : ℝ) + 1) * M := by exact_mod_cast q6d y hM
       have h2 : (1 + η) * Kr < ((y / M : ℕ) : ℝ) + 1 :=
        lt_of_mul_lt_mul_right (by linarith only [hyg, hyl]) hMr.le
       have hag : (1 + 3 / 4 * η) * Kr < ((y / M : ℕ) : ℝ) := by linarith only [h2, hηK]
       have hk := boundaryLocalKL_le_chordGap hv hyS
       have hUa := spechtNat_lt_inv_eight_sq (a := (y / M : ℕ)) (by linarith only [hag, hKr, hηK])
       have hεq : ε = η ^ 2 := by simp only [ε, η]; ring
       rw [hεq]; exact (hk.1.trans hk.2.1).trans ((hUa.le.trans (q6t hηp hηi hKr hηK hag)).trans
         (q6ml hUg.le (by nlinarith only [hηp, hηi])))

/-- Sharp all-radix asymptotic phase transition at `sigma = b = 2 ^ w`: for every word width
`w >= 1` and finite alphabet size `sigma >= 2`, the worst-case matched streaming rANS redundancy
`r_{2 ^ w}(2 ^ kappa; sigma)` (and its cumulative version) is asymptotically equivalent to the
unbounded-alphabet Specht bound `U(2 ^ kappa) ~ 1 / (8 * (2 ^ kappa) ^ 2 * ln 2)` as
`kappa -> infinity` if and only if `sigma >= 2 ^ w`. -/
theorem bounded_alphabet_phase_transition (w σ : ℕ) (hw : 1 ≤ w) (hσ : 2 ≤ σ) :
    (2 ^ w ≤ σ ↔
      Filter.Tendsto
        (fun κ : ℕ => worstCaseRedundancy w κ σ / spechtRedundancy (2 ^ κ))
        Filter.atTop (nhds 1)) ∧
    (2 ^ w ≤ σ ↔
      Filter.Tendsto
        (fun κ : ℕ => (2 ^ κ : ℝ) ^ 2 * worstCaseRedundancy w κ σ)
        Filter.atTop (nhds (1 / (8 * Real.log 2)))) ∧
    (2 ^ w ≤ σ ↔
      Filter.Tendsto
        (fun κ : ℕ => cumWorstCaseRedundancy w κ σ / spechtRedundancy (2 ^ κ))
        Filter.atTop (nhds 1)) := by
 let W := fun κ => worstCaseRedundancy w κ σ; let C := fun κ => cumWorstCaseRedundancy w κ σ
 let U := fun κ => spechtRedundancy (2 ^ κ); let B := fun κ => binarySupremum (2 ^ κ)
 let T := @Filter.Tendsto ℕ ℝ; let A : Filter ℕ := Filter.atTop
 obtain ⟨htB, htU, _⟩ := binary_and_specht_exact_asymptotics
 have hpt : Filter.Tendsto ((2 : ℕ) ^ ·) A A := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
 let c := 1 / (8 * Real.log 2); have hc0 : c ≠ 0 := by have := log_two_pos; positivity
 have hB' : T (fun κ : ℕ => (2 ^ κ : ℝ) ^ 2 * B κ)
   A (nhds c) := (htB.comp hpt).congr fun _ => by simp [B]
 have hU' : T (fun κ : ℕ => (2 ^ κ : ℝ) ^ 2 * U κ)
   A (nhds c) := (htU.comp hpt).congr fun _ => by simp [U]
 have hUp : ∀ κ, 0 < U κ := fun κ => by
  dsimp [U]; rw [spechtRedundancy_eq]; exact div_pos (spechtNat_pos (by positivity)) log_two_pos
 have hwp := fun κ => (rans_redundancy_wellposed w κ σ hw (by omega)).2.2.2.2
 have hrat : ∀ {g : ℕ → ℝ}, T (fun κ => (2 ^ κ : ℝ) ^ 2 * g κ) A (nhds c) →
   T (fun κ => g κ / U κ) A (nhds 1) := fun hg => by
  simpa only [div_self hc0] using
   (hg.div hU' hc0).congr fun κ => mul_div_mul_left _ _ (by positivity)
 have hgb : 2 ^ w ≤ σ → ∀ κ, B κ ≤ W κ := fun hle κ => by
  set b := 2 ^ w; set t := prefixTreeDepth b σ; have : 2 ≤ b := Nat.le_self_pow (by omega) 2
  have hwt : 1 ≤ w * t := Nat.mul_pos hw ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  set j := 2 ^ (w * t - 1); have hj1 : 1 ≤ j := Nat.one_le_two_pow; have hbt : b ^ t = 2 * j := by
   dsimp only [b]; rw [← pow_mul]; conv_lhs => rw [show w * t = w * t - 1 + 1 by omega]
   rw [pow_succ, mul_comm]
  have hct := caterpillar_rans_point_lower_bound w κ σ j hw hle
   (Finset.mem_Ico.mpr ⟨hj1, by rw [hbt]; omega⟩)
  have huj : ((2 ^ κ : ℕ) : ℝ) * j / (((b ^ t : ℕ) : ℝ) * (((2 ^ κ : ℕ) : ℝ) + 1) - j) =
    ((2 ^ κ : ℕ) : ℝ) / (2 * ((2 ^ κ : ℕ) : ℝ) + 1) := by
   rw [hbt, Nat.cast_mul, Nat.cast_ofNat,
    show 2 * (j : ℝ) * (((2 ^ κ : ℕ) : ℝ) + 1) - j = j * (2 * ((2 ^ κ : ℕ) : ℝ) + 1) by ring,
    mul_comm ((2 ^ κ : ℕ) : ℝ), mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega))]
  dsimp only [B]; rwa [binarySupremum_eq_chordGap (2 ^ κ) Nat.one_le_two_pow, ← huj]
 have h2 : 2 ^ w ≤ σ → T (fun κ : ℕ => (2 ^ κ : ℝ) ^ 2 * W κ)
   A (nhds c) := fun h => tendsto_of_tendsto_of_tendsto_of_le_of_le hB' hU'
  (fun κ => q6ml (hgb h κ) (by positivity))
  (fun κ => q6ml ((hwp κ).1.trans (hwp κ).2) (by positivity))
 have h1 := fun h => hrat (h2 h)
 have h13 : T (fun κ => W κ / U κ)
   A (nhds 1) → T
   (fun κ => C κ / U κ) A (nhds 1) :=
  fun ht => tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
   (fun κ => q6dr (hwp κ).1 (hUp κ).le)
   (fun κ => (div_le_one (hUp κ)).mpr (hwp κ).2)
 have hn3 : T (fun κ => C κ / U κ)
   A (nhds 1) → 2 ^ w ≤ σ := fun ht => by
  by_contra hl; replace hl := lt_of_not_ge hl
  have hb4 : 4 ≤ 2 ^ w := le_trans (by norm_num : 4 ≤ 2 ^ 2)
   (Nat.pow_le_pow_right (by norm_num) (by rcases eq_or_lt_of_le hw with rfl | h <;> omega))
  set γ : ℝ := 1 / (4096 * ((2 ^ w : ℕ) : ℝ) ^ 2 * (2 * (σ : ℝ) + 1))
  have hγ1 : γ < 1 := (div_lt_one (by positivity)).mpr
   (by nlinarith [Nat.ofNat_le_cast (α := ℝ).mpr hb4, Nat.ofNat_le_cast (α := ℝ).mpr hσ])
  have hub : ∀ κ, C κ / U κ ≤ 1 - γ := fun κ => by
   rw [div_le_iff₀ (hUp κ)]; refine (rans_redundancy_wellposed w κ σ hw (by omega)).2.2.1.2 ?_
   rintro R ⟨σ', hσ', m, f, hm, hR⟩; obtain ⟨h1', h2'⟩ := Finset.mem_Icc.mp hσ'
   rcases eq_or_lt_of_le h1' with rfl | hg2
   · have h0 := (rans_redundancy_wellposed w κ 1 hw le_rfl).2.1.1 ⟨m, f, hm, hR⟩
     rw [worstCaseRedundancy_one w κ hw] at h0; exact h0.trans (mul_nonneg (by linarith) (hUp κ).le)
   · refine (sub_radix_escape_upper_bound (2 ^ w) (2 ^ κ) _ R hb4 hg2 (h2'.trans_lt hl)
      (validRans_to_validSpread κ hm) ((contiguous_hasRansRedundancy_iff hm R).mp hR)).trans
      (q6mr ?_ (hUp κ).le)
     have : γ ≤ 1 / (4096 * ((2 ^ w : ℕ) : ℝ) ^ 2 * (2 * (σ' : ℝ) + 1)) :=
      q6dl zero_le_one (by positivity)
       (q6ml (by linarith [Nat.cast_le (α := ℝ).mpr h2']) (by positivity))
     linarith
  linarith [show 0 < γ by positivity,
   le_of_tendsto_of_tendsto ht tendsto_const_nhds (Filter.Eventually.of_forall hub)]
 exact ⟨⟨h1, fun h => hn3 (h13 h)⟩, ⟨h2, fun h => hn3 (h13 (hrat h))⟩, ⟨fun h => h13 (h1 h), hn3⟩⟩

/-- Universal inverse-word-size upper bound via harmonic boundary-state drift: for every word width
`w >= 1`, precision exponent `kappa >= 0` (`K = 2 ^ kappa`), and finite alphabet size `sigma >= 1`,
`worstCaseRedundancy w kappa sigma <= (K + 1) ^ 2 (log_2 sigma + U(K)) / (w K ^ 4 ln 2)`. -/
theorem universal_inverse_word_size_bound (w κ σ : ℕ) (hw : 1 ≤ w) (hσ : 1 ≤ σ) :
    worstCaseRedundancy w κ σ ≤
      ((2 ^ κ : ℝ) + 1) ^ 2 * (Real.log (σ : ℝ) / Real.log 2 + spechtRedundancy (2 ^ κ)) /
        ((w : ℝ) * (2 ^ κ : ℝ) ^ 4 * Real.log 2) := by
 refine (rans_redundancy_wellposed w κ σ hw hσ).2.1.2 fun R ⟨m, f, hm, hR⟩ => ?_
 let b := 2 ^ w; let K := 2 ^ κ; let M := 2 ^ m; let L := K * M
 let π := ransSpread M hm.2.1 f; have hv := validRans_to_validSpread κ hm
 let nx := boundaryNext b K π; let sh := boundaryShift b K π
 set p := matchedSource π; let kl := boundaryLocalKL π p
 have hp := matchedSource_valid hv.2.2.1 hv.2.2.2.2
 have hsp := (contiguous_hasRansRedundancy_iff hm R).mp hR
 obtain ⟨ν, hν⟩ := exists_boundaryStationary b K π p hv hp; set S := Finset.Ico L (b * L)
 have hRq : R = ∑ y ∈ S, ν y * kl y :=
  hasSpreadRedundancy_unique hv hsp (boundary_chain_duality b K π p ν hv hp hν).2.1
 obtain ⟨s0, _, hs0⟩ := Finset.exists_max_image Finset.univ p ⟨⟨0, hσ⟩, Finset.mem_univ _⟩
 let Kr : ℝ := K; have hKp : 0 < Kr := Nat.cast_pos.mpr hv.2.1
 have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.mul_pos hv.2.1 hv.2.2.1)
 have hwp : (0 : ℝ) < w := Nat.cast_pos.mpr hw; let hf : ℕ → ℝ := fun y => (L : ℝ) / y
 have hdp : ∀ y ∈ S, (2 - p s0) * hf y ≤
   ∑ s, p s * (hf (nx s y) + 2 * (sh s y : ℝ)) := fun y hy => by
  have hyg : (L : ℝ) ≤ y := Nat.cast_le.mpr (Finset.mem_Ico.mp hy).1
  have hyp : (0 : ℝ) < y := hLp.trans_le hyg
  have htp : 0 < hf y := div_pos hLp hyp; have ht1 : hf y ≤ 1 := (div_le_one hyp).mpr hyg
  let r : Fin σ → ℝ := fun s => (boundaryPre π s y : ℝ) / y
  have htm : ∀ s, hf y * (2 - r s) ≤ hf (nx s y) + 2 * (sh s y : ℝ) := fun s => by
   have hzp : (0 : ℝ) < boundaryPre π s y := Nat.cast_pos.mpr
    ((Nat.mul_pos hv.2.1 (hv.2.2.2.2 s)).trans_le (boundaryPre_bounds hv s hy).1)
   have hrp : 0 < r s := div_pos hzp hyp; by_cases hj0 : sh s y = 0
   · have he : hf (nx s y) = hf y / r s := by
      dsimp [sh] at hj0; simp only [hf, nx, boundaryNext, hj0, pow_zero, one_mul, r]; field_simp
     rw [he, hj0, Nat.cast_zero, mul_zero, add_zero, le_div_iff₀ hrp]
     nlinarith [mul_nonneg htp.le (sq_nonneg (1 - r s))]
   · nlinarith [Nat.one_le_cast (α := ℝ).mpr (Nat.pos_of_ne_zero hj0),
      show 0 ≤ hf (nx s y) by positivity]
  have hpr : ∑ s, p s * r s ≤ p s0 := (Finset.sum_le_sum fun s _ => q6mr
   (hs0 s (Finset.mem_univ s)) (by positivity)).trans_eq
   (by rw [← Finset.mul_sum, q6r π hv.2.2.1 hyp, mul_one])
  have hl : (2 - ∑ s, p s * r s) * hf y = ∑ s, p s * (hf y * (2 - r s)) := by
   have : ∀ s, p s * (hf y * (2 - r s)) = (2 * p s - p s * r s) * hf y := fun _ => by ring
   simp_rw [this]; rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, mul_one]
  exact (q6mr (by linarith) htp.le).trans
   (hl.trans_le (Finset.sum_le_sum fun s _ => q6ml (htm s) (hp.1 s).le))
 have hdx : (1 - p s0) * ∑ y ∈ S, ν y * hf y ≤ 2 * ∑ y ∈ S, ν y * ∑ s, p s * (sh s y : ℝ) := by
  have hs := Finset.sum_le_sum (s := S) fun y hy => q6ml (hdp y hy) (hν.1 y)
  have hr : ∑ y ∈ S, ν y * ∑ s, p s * (hf (nx s y) + 2 * (sh s y : ℝ)) =
    (∑ y ∈ S, ν y * hf y) + 2 * ∑ y ∈ S, ν y * ∑ s, p s * (sh s y : ℝ) := by
   have : ∀ y, ν y * ∑ s, p s * (hf (nx s y) + 2 * (sh s y : ℝ)) = ν y * (∑ s, p s * hf (nx s y)) +
     2 * (ν y * ∑ s, p s * (sh s y : ℝ)) := fun _ => by
    simp_rw [mul_add, ← mul_left_comm (2 : ℝ)]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
   simp_rw [this]; rw [Finset.sum_add_distrib, boundaryStationary_expect hv hν hf, ← Finset.mul_sum]
  have hl : ∑ y ∈ S, ν y * ((2 - p s0) * hf y) = (2 - p s0) * ∑ y ∈ S, ν y * hf y := by
   simp_rw [← mul_left_comm (2 - p s0), ← Finset.mul_sum]
  linarith
 have h1p : 0 ≤ 1 - p s0 := by
  linarith [hp.2, Finset.single_le_sum (f := p) (fun s _ => (hp.1 s).le) (Finset.mem_univ s0)]
 have hkp : ∀ y ∈ S, Real.log 2 * kl y ≤
   (Kr + 1) ^ 2 / (2 * Kr ^ 4) * ((1 - p s0) * hf y) := fun y hy => by
  have hy1 := (Finset.mem_Ico.mp hy).1; have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hv.2.2.1
  set ar : ℝ := ((y / M : ℕ) : ℝ)
  have hag : Kr ≤ ar := Nat.cast_le.mpr ((Nat.le_div_iff_mul_le hv.2.2.1).mpr hy1)
  have hyp : (0 : ℝ) < y := hLp.trans_le (Nat.cast_le.mpr hy1)
  have hyl : (y : ℝ) < (ar + 1) * M := by
   simpa only [ar, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
    Nat.cast_lt (α := ℝ).mpr (q6d y hv.2.2.1)
  have hia : 1 / ar ≤ (Kr + 1) / Kr ^ 2 * hf y := by
   simp only [hf, L, Nat.cast_mul]
   rw [show (Kr + 1) / Kr ^ 2 * (Kr * M / y) = (Kr + 1) * M / (Kr * y) by field_simp,
    div_le_div_iff₀ (hKp.trans_le hag) (by positivity), one_mul]
   nlinarith [mul_lt_mul_of_pos_left hyl hKp,
    q6mr (show (ar + 1) * Kr ≤ (Kr + 1) * ar by nlinarith) hMr.le]
  have hh1 : hf y ≤ 1 := (div_le_one hyp).mpr (Nat.cast_le.mpr hy1)
  have hh2 : hf y ^ 2 ≤ hf y := by nlinarith [show 0 ≤ hf y by positivity]
  have hia2 : 1 / ar ^ 2 ≤ (Kr + 1) ^ 2 / Kr ^ 4 * hf y :=
   ((one_div_pow ar 2).symm.trans_le (pow_le_pow_left₀ (by positivity) hia 2)).trans
    ((by ring : ((Kr + 1) / Kr ^ 2 * hf y) ^ 2 = (Kr + 1) ^ 2 / Kr ^ 4 * hf y ^ 2).trans_le
     (q6ml hh2 (by positivity)))
  refine (q6k π hv.2.2.1 hv.2.2.2.2 s0 ((Nat.le_mul_of_pos_left M hv.2.1).trans hy1)).trans ?_
  rw [show (1 - p s0) / (2 * ar ^ 2) = (1 - p s0) / 2 * (1 / ar ^ 2) by ring,
   show (Kr + 1) ^ 2 / (2 * Kr ^ 4) * ((1 - p s0) * hf y) =
    (1 - p s0) / 2 * ((Kr + 1) ^ 2 / Kr ^ 4 * hf y) by ring]
  exact q6ml hia2 (by positivity)
 have hdr := boundary_drift_rate_identity b K π p ν hv hp hν
 rw [← hRq, show Real.log (b : ℝ) = w * Real.log 2 by simp [b, Real.log_pow],
  mul_div_cancel_right₀ _ log_two_ne_zero] at hdr
 have hH : sourceEntropy p ≤ Real.log σ / Real.log 2 := by
  rw [sourceEntropy, div_le_div_iff_of_pos_right log_two_pos]
  have hσp : (0 : ℝ) < σ := Nat.cast_pos.mpr hσ
  have hs := Finset.sum_le_sum (s := Finset.univ) fun s _ => q6ml
   (show -Real.log (p s) - Real.log σ ≤ (p s * σ)⁻¹ - 1 by
    have hps := hp.1 s; have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (p s * σ)⁻¹)
    rw [Real.log_inv, Real.log_mul hps.ne' hσp.ne'] at hl; linarith) (hp.1 s).le
  have hr : ∑ s, p s * ((p s * σ)⁻¹ - 1) = 0 := by
   have : ∀ s, p s * ((p s * σ)⁻¹ - 1) = (σ : ℝ)⁻¹ - p s := fun s => by
    rw [mul_sub, mul_one, mul_inv, mul_inv_cancel_left₀ (hp.1 s).ne']
   simp_rw [this]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ hσp.ne', hp.2, sub_self]
  have hl : ∑ s, p s * (-Real.log (p s) - Real.log σ) =
    -(∑ s, p s * Real.log (p s)) - Real.log σ := by
   simp_rw [mul_sub, mul_neg]; rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
    hp.2, one_mul]
  linarith
 have hsm : Real.log 2 * R ≤ (Kr + 1) ^ 2 / (2 * Kr ^ 4) * ((1 - p s0) * ∑ y ∈ S, ν y * hf y) := by
  have h1 : Real.log 2 * R = ∑ y ∈ S, ν y * (Real.log 2 * kl y) := by
   rw [hRq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1]; refine (Finset.sum_le_sum fun y hy => q6ml (hkp y hy) (hν.1 y)).trans_eq ?_
  simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
 have hEj : ∑ y ∈ S, ν y * ∑ s, p s * (sh s y : ℝ) ≤
   (Real.log σ / Real.log 2 + spechtRedundancy K) / w := by
  rw [le_div_iff₀' hwp]; linarith [hdr, hH, (spread_matched_le_specht b K π R hv hsp).2]
 have hbd := (hsm.trans (q6ml hdx (by positivity))).trans
  (q6ml (q6ml hEj zero_le_two) (by positivity))
 rw [show (2 ^ κ : ℝ) = Kr by simp [Kr, K], le_div_iff₀ (by have := log_two_pos; positivity)]
 have := q6mr hbd (by positivity : 0 ≤ w * Kr ^ 4)
 linarith [show (Kr + 1) ^ 2 / (2 * Kr ^ 4) * (2 * ((Real.log σ / Real.log 2 +
  spechtRedundancy K) / w)) * (w * Kr ^ 4) =
  (Kr + 1) ^ 2 * (Real.log σ / Real.log 2 + spechtRedundancy K) by field_simp]
private lemma q6b {a t : ℝ} (ha : 0 < a) (ha1 : a < 1) (ht : 0 < t) (ht1 : t < 1) :
    2 * (a - t) ^ 2 ≤ a * Real.log (a / t) + (1 - a) * Real.log ((1 - a) / (1 - t)) := by
 by_cases hne : a = t
 · simp [hne]
 · let φ : ℝ → ℝ := fun x => a * (Real.log a - Real.log x) +
    (1 - a) * (Real.log (1 - a) - Real.log (1 - x)) - 2 * (a - x) ^ 2
   let φ' : ℝ → ℝ := fun x => (x - a) * (1 - 2 * x) ^ 2 / (x * (1 - x))
   have hd : ∀ x, 0 < x → x < 1 → HasDerivAt φ (φ' x) x := fun x hx0 hx1 => by
    have h1x : 0 < 1 - x := by linarith
    refine ((((hasDerivAt_const x _).sub (Real.hasDerivAt_log hx0.ne')).const_mul a |>.add
     (((hasDerivAt_const x _).sub (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).log
      h1x.ne')).const_mul (1 - a))).sub
     ((((hasDerivAt_const x a).sub (hasDerivAt_id' x)).pow 2).const_mul 2)).congr_deriv ?_
    dsimp [φ']; field_simp; ring
   have h0m := lt_min ha ht; have h1m := max_lt ha1 ht1
   obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := exists_hasDerivAt_eq_slope φ φ' (min_lt_max.mpr hne)
    (fun x hx => (hd x (h0m.trans_le hx.1) (hx.2.trans_lt h1m)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (h0m.trans hx.1) (hx.2.trans h1m))
   have hcd : 0 < c * (1 - c) := mul_pos (h0m.trans hc1) (sub_pos.mpr (hc2.trans h1m))
   have hφa : φ a = 0 := by simp [φ]
   have hφt : 0 ≤ φ t := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [min_eq_left h.le, max_eq_right h.le, hφa, sub_zero] at hc1 hc2 hmv
      have : 0 ≤ φ' c := div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hcd.le
      exact ((div_nonneg_iff.mp (hmv ▸ this)).resolve_right fun r => by linarith [r.2]).1
    · simp only [min_eq_right h.le, max_eq_left h.le, hφa, zero_sub] at hc1 hc2 hmv
      have : φ' c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
       (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) hcd.le
      rw [hmv, neg_div, neg_nonpos] at this
      exact ((div_nonneg_iff.mp this).resolve_right fun r => by linarith [r.2]).1
   simp only [φ, ← Real.log_div ha.ne' ht.ne',
    ← Real.log_div (by linarith : 1 - a ≠ 0) (by linarith : 1 - t ≠ 0)] at hφt; linarith
private lemma q6p {M σ b K : ℕ} {π : Fin M → Fin σ} {q : Fin σ → ℝ}
    (hv : ValidPeriodSpread b K M σ π) (hq : ValidSource q) (hσ2 : 2 ≤ σ) (s0 : Fin σ)
    {y : ℕ} (hy : y ∈ Finset.Ico (K * M) (b * (K * M))) :
    2 * (q s0 - (boundaryPre π s0 y : ℝ) / y) ^ 2 ≤ Real.log 2 * boundaryLocalKL π q y := by
 have hyp : (0 : ℝ) < y :=
  Nat.cast_pos.mpr ((Nat.mul_pos hv.2.1 hv.2.2.1).trans_le (Finset.mem_Ico.mp hy).1)
 let r : Fin σ → ℝ := fun s => (boundaryPre π s y : ℝ) / y
 have hrp : ∀ s, 0 < r s := fun s => div_pos (Nat.cast_pos.mpr
  ((Nat.mul_pos hv.2.1 (hv.2.2.2.2 s)).trans_le (boundaryPre_bounds hv s hy).1)) hyp
 have hne : (Finset.univ.erase s0).Nonempty := ⟨if s0.1 = 0 then ⟨1, hσ2⟩ else ⟨0, by omega⟩,
  Finset.mem_erase.mpr ⟨fun h => by
   have := congrArg Fin.val h; by_cases h0 : s0.1 = 0 <;> simp [h0] at this; omega,
   Finset.mem_univ _⟩⟩
 have hqe : ∑ s ∈ Finset.univ.erase s0, q s = 1 - q s0 := by
  linarith [hq.2, Finset.add_sum_erase Finset.univ q (Finset.mem_univ s0)]
 have hre : ∑ s ∈ Finset.univ.erase s0, r s = 1 - r s0 := by
  linarith [q6r π hv.2.2.1 hyp, Finset.add_sum_erase Finset.univ r (Finset.mem_univ s0)]
 have h1q := hqe ▸ Finset.sum_pos (fun s _ => hq.1 s) hne
 have h1r := hre ▸ Finset.sum_pos (fun s _ => hrp s) hne
 refine (q6b (hq.1 s0) (by linarith) (hrp s0) (by linarith)).trans ?_
 rw [boundaryLocalKL, mul_div_cancel₀ _ log_two_ne_zero]
 change q s0 * Real.log (q s0 / r s0) + (1 - q s0) * Real.log ((1 - q s0) / (1 - r s0)) ≤
  ∑ s, q s * Real.log (q s / r s)
 rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s0)]; refine add_le_add_right ?_ _
 refine (le_of_eq ?_).trans (Finset.sum_le_sum (s := Finset.univ.erase s0) fun s _ =>
  q6ml (show Real.log ((1 - q s0) / (1 - r s0)) + 1 -
   r s * (1 - q s0) / (q s * (1 - r s0)) ≤ Real.log (q s / r s) by
    have qs := hq.1 s; have rs := hrp s
    have l := Real.log_le_sub_one_of_pos (by positivity : 0 < r s * (1 - q s0) / (q s * (1 - r s0)))
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul rs.ne' h1q.ne',
     Real.log_mul qs.ne' h1r.ne', show Real.log (r s) + Real.log (1 - q s0) -
      (Real.log (q s) + Real.log (1 - r s0)) = Real.log ((1 - q s0) / (1 - r s0)) -
      Real.log (q s / r s) by rw [Real.log_div h1q.ne' h1r.ne', Real.log_div qs.ne' rs.ne']; ring]
     at l; linarith) (hq.1 s).le)
 have : ∀ s, q s * (Real.log ((1 - q s0) / (1 - r s0)) + 1 -
   r s * (1 - q s0) / (q s * (1 - r s0))) = q s * Real.log ((1 - q s0) / (1 - r s0)) + q s -
   r s * ((1 - q s0) / (1 - r s0)) := fun s => by have := (hq.1 s).ne'; field_simp
 simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hqe, hre,
  mul_div_cancel₀ _ h1r.ne', add_sub_cancel_right]
private lemma q6w {w κ m σ : ℕ} {f : Fin σ → ℕ} (hw : 1 ≤ w) (hσ2 : 2 ≤ σ)
    (z0 : Fin σ) (hz0 : z0.1 = 0) (hfp : ∀ s, 0 < f s) (hfs : ∑ s, f s = 2 ^ m)
    (fm : ℕ) (hfm0 : 0 < fm) (hfm : ∀ s, fm ≤ f s)
    (hbw : ∀ a, a * fm < 2 ^ κ * 2 ^ m → a * 2 ^ m < 2 ^ w) (c0 Y : ℕ)
    (hgp : ∀ r, 1 ≤ r → r < 2 ^ m → (c0 : ℝ) ≤ |(f z0 : ℝ) * r - 2 ^ m * ((min r (f z0) : ℕ) : ℝ)|)
    (hYw : ∀ a, a * fm < 2 ^ κ * 2 ^ m → (a + 1) * 2 ^ m ≤ Y + 1)
    (hpr : ∀ s a y, 1 ≤ a → a * fm < 2 ^ κ * 2 ^ m →
      y / 2 ^ m * f s + min (y % 2 ^ m - cumFreq f s) (f s) = a * 2 ^ m → y ≤ Y ∧ ¬ 2 ^ m ∣ y)
    (α : ℝ) (hα0 : 0 ≤ α)
    (hα : ∀ (y : ℕ) (T : Finset (Fin σ)), (∀ s ∈ T, ∃ a, 1 ≤ a ∧ a * fm < 2 ^ κ * 2 ^ m ∧
      y / 2 ^ m * f s + min (y % 2 ^ m - cumFreq f s) (f s) = a * 2 ^ m) →
      ∑ s ∈ T, (f s : ℝ) / 2 ^ m ≤ α) :
    modelEntropy (2 ^ m) f / ((1 + α) * w) *
      (2 * ((c0 : ℝ) / (2 ^ m * Y)) ^ 2 / Real.log 2) ≤ worstCaseRedundancy w κ σ := by
 have hm : ValidRansModel w m σ f := ⟨hw, by omega, hfp, hfs⟩
 let b := 2 ^ w; let K := 2 ^ κ; let M := 2 ^ m; let L := K * M
 let π := ransSpread M hm.2.1 f; have hc := ransSpread_isContiguous hm.2.1 hfp hfs
 have hfq : ∀ s, spreadFreq π s = f s := contiguous_freq hc
 let z := boundaryPre π; let sh := boundaryShift b K π; let nx := boundaryNext b K π
 have hbp : ∀ s y, z s y = y / M * f s + min (y % M - cumFreq f s) (f s) :=
  fun s y => by dsimp only [z]; rw [boundaryPre, hfq s, contiguous_prefixCount hc s]
 have hv := validRans_to_validSpread κ hm
 set p := matchedSource π; let kl := boundaryLocalKL π p
 have hp := matchedSource_valid hv.2.2.1 hv.2.2.2.2
 obtain ⟨ν, hν⟩ := exists_boundaryStationary b K π p hv hp
 set S := Finset.Ico L (b * L); set R := ∑ y ∈ S, ν y * kl y
 have hRl : R ≤ worstCaseRedundancy w κ σ := (rans_redundancy_wellposed w κ σ hw hm.2.1).2.1.1
  ⟨m, f, hm, (contiguous_hasRansRedundancy_iff hm R).mpr
   (boundary_chain_duality b K π p ν hv hp hν).2.1⟩
 have hfmM : fm < M := by
  have h := Finset.sum_le_sum_of_subset (f := f) (Finset.subset_univ {z0, ⟨1, hσ2⟩})
  rw [Finset.sum_pair fun e => by have := congrArg Fin.val e; dsimp at this; omega, hfs] at h
  have := hfm z0; have := hfm ⟨1, hσ2⟩; omega
 have hs1 : ∀ y ∈ S, ∀ s, sh s y ≤ 1 := fun y hy s => by
  by_contra hg; have hj : b * z s y < L := by
   simpa only [pow_one] using (boundaryNext_spec hv s hy).2 1 (Nat.lt_of_not_ge hg)
  exact hj.not_ge (((hbw K (Nat.mul_lt_mul_of_pos_left hfmM hv.2.1)).le.trans
   (Nat.le_mul_of_pos_right b (Nat.mul_pos hv.2.1 hfm0))).trans (Nat.mul_le_mul_left b
   ((Nat.mul_le_mul_left K (hfq s ▸ hfm s)).trans (boundaryPre_bounds hv s hy).1)))
 let W := S.filter fun y => ∃ s, z s y < L
 let W0 := W.filter (M ∣ ·); let Sg := S.filter fun y => y ≤ Y ∧ ¬ M ∣ y
 have hRn : 0 ≤ R :=
  Finset.sum_nonneg fun y hy => mul_nonneg (hν.1 y) (boundaryLocalKL_nonneg hv hp hy)
 have hWm : modelEntropy M f / w ≤ ∑ y ∈ W, ν y := by
  have hd := boundary_drift_rate_identity b K π p ν hv hp hν
  rw [show Real.log (b : ℝ) = w * Real.log 2 by simp [b, Real.log_pow],
   mul_div_cancel_right₀ _ log_two_ne_zero] at hd
  have hHq : sourceEntropy p = modelEntropy M f := by
   simp only [sourceEntropy, modelEntropy, p, matchedSource, hfq]
  refine ((div_le_iff₀' (Nat.cast_pos.mpr hw)).mpr (by linarith)).trans
   ((Finset.sum_le_sum fun y hy => q6ml (show ∑ s, p s * (sh s y : ℝ) ≤ if y ∈ W then 1 else 0 by
     by_cases hW : y ∈ W
     · rw [if_pos hW, ← hp.2]; exact Finset.sum_le_sum fun s _ => (q6ml
        (by exact_mod_cast hs1 y hy s : (sh s y : ℝ) ≤ 1) (hp.1 s).le).trans_eq
        (mul_one _)
     · rw [if_neg hW]; refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
       have : sh s y = 0 := by
        by_contra h; have h0 := (boundaryNext_spec hv s hy).2 0 (Nat.pos_of_ne_zero h)
        rw [pow_zero, one_mul] at h0; exact hW (Finset.mem_filter.mpr ⟨hy, s, h0⟩)
       simp [this]) (hν.1 y)).trans_eq ?_)
  simp_rw [mul_boole, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ S)]
 have hWd : ∀ y ∈ W, y / M * fm < L := fun y hy => by
  obtain ⟨_, s, hs⟩ := Finset.mem_filter.mp hy
  exact ((Nat.mul_le_mul_left _ (hfq s ▸ hfm s)).trans (Nat.le_add_right _ _)).trans_lt hs
 have hW0p : ∀ y ∈ S, ∀ s, nx s y ∈ W0 →
   ∃ a, 1 ≤ a ∧ a * fm < L ∧ y / M * f s + min (y % M - cumFreq f s) (f s) = a * M := by
  intro y hy s hm0; obtain ⟨hW', a, hya⟩ := Finset.mem_filter.mp hm0; have haw : a * fm < L := by
   have := hWd _ hW'; rwa [hya, Nat.mul_div_cancel_left _ hv.2.2.1] at this
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => by
   have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hW').1).1
   rw [hya, h0, mul_zero] at h1; exact h1.not_gt (Nat.mul_pos hv.2.1 hv.2.2.1)
  have hlb : nx s y < b := by rw [hya, mul_comm]; exact hbw a haw
  have hj0 : sh s y = 0 := by
   by_contra h; have h1 : b ≤ b ^ sh s y := by
    simpa using Nat.pow_le_pow_right (by positivity : 0 < b) (Nat.pos_of_ne_zero h)
   have h2 := (Nat.mul_pos hv.2.1 (hv.2.2.2.2 s)).trans_le (boundaryPre_bounds hv s hy).1
   dsimp only [nx] at hlb; rw [boundaryNext] at hlb; nlinarith
  refine ⟨a, ha1, haw, ?_⟩; dsimp only [sh] at hj0
  rw [← hbp s y]; simpa [nx, boundaryNext, hj0, mul_comm M a] using hya
 have hW0m : ∑ y' ∈ W0, ν y' ≤ α * ∑ y ∈ Sg, ν y := by
  let i0 : ℕ → ℝ := fun z => if z ∈ W0 then 1 else 0
  have h0S : W0 ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  rw [show ∑ y' ∈ W0, ν y' = ∑ y ∈ S, ν y * i0 y by
   simp_rw [i0, mul_boole, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr h0S], ← boundaryStationary_expect hv hν i0]
  refine (Finset.sum_le_sum fun y hy => q6ml
   (show ∑ s, p s * i0 (nx s y) ≤ if y ∈ Sg then α else 0 by
    by_cases hS : y ∈ Sg
    · rw [if_pos hS]; simp_rw [i0, mul_boole, ← Finset.sum_filter, p, matchedSource, hfq]
      simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using
       hα y _ fun s hs => hW0p y hy s (Finset.mem_filter.mp hs).2
    · rw [if_neg hS]; refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
      simp only [i0]; rw [if_neg fun m0 => by
       obtain ⟨a, a1, aw, e⟩ := hW0p y hy s m0
       exact hS (Finset.mem_filter.mpr ⟨hy, hpr s a y a1 aw e⟩), mul_zero])
   (hν.1 y)).trans_eq ?_
  have : ∀ y, ν y * (if y ∈ Sg then α else 0) = α * if y ∈ Sg then ν y else 0 :=
   fun _ => by split_ifs <;> ring
  simp_rw [this]; rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
   Finset.inter_eq_right.mpr (Finset.filter_subset _ S)]
 have hWgs : W.filter (¬ M ∣ ·) ⊆ Sg := fun y hy => by
  obtain ⟨hW, hnd⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hW).1,
   Nat.le_of_lt_succ ((q6d y hv.2.2.1).trans_le (hYw (y / M) (hWd y hW))), hnd⟩
 have hSgm : modelEntropy M f / ((1 + α) * w) ≤ ∑ y ∈ Sg, ν y := by
  rw [mul_comm (1 + α), ← div_div, div_le_iff₀' (by linarith)]
  linarith [Finset.sum_filter_add_sum_filter_not W (M ∣ ·) ν,
   Finset.sum_le_sum_of_subset_of_nonneg hWgs fun y _ _ => hν.1 y]
 set δ : ℝ := 2 * ((c0 : ℝ) / ((M : ℝ) * Y)) ^ 2 / Real.log 2
 have hkl : ∀ y ∈ Sg, δ ≤ kl y := fun y hy => by
  obtain ⟨hyS, hyY, hnd⟩ := Finset.mem_filter.mp hy
  have hr1 := Nat.pos_of_ne_zero fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hc0 : cumFreq f z0 = 0 := Finset.sum_eq_zero fun t ht => by simp [Fin.lt_def, hz0] at ht
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hv.2.2.1; have hyp : (0 : ℝ) < y :=
   Nat.cast_pos.mpr ((Nat.mul_pos hv.2.1 hv.2.2.1).trans_le (Finset.mem_Ico.mp hyS).1)
  have hdy : (y : ℝ) = (y / M : ℕ) * (M : ℝ) + (y % M : ℕ) := by
   have := Nat.div_add_mod y M; rw [mul_comm] at this; exact_mod_cast this.symm
  have hid : p z0 - (z z0 y : ℝ) / y =
    ((f z0 : ℝ) * (y % M : ℕ) - (M : ℝ) * ((min (y % M) (f z0) : ℕ) : ℝ)) / (M * y) := by
   simp only [p, matchedSource, hbp z0 y, hc0, Nat.sub_zero, hfq z0, Nat.cast_add, Nat.cast_mul]
   field_simp; linear_combination (f z0 : ℝ) * hdy
  have hab : (c0 : ℝ) / ((M : ℝ) * Y) ≤ |p z0 - (z z0 y : ℝ) / y| := by
   rw [hid, abs_div, abs_of_pos (mul_pos hMr hyp)]
   exact div_le_div₀ (abs_nonneg _) (by simpa [M] using hgp (y % M) hr1 (Nat.mod_lt y hv.2.2.1))
    (mul_pos hMr hyp) (q6ml (Nat.cast_le.mpr hyY) hMr.le)
  rw [div_le_iff₀' log_two_pos]; exact (q6ml
   ((pow_le_pow_left₀ (by positivity) hab 2).trans_eq (sq_abs _)) zero_le_two).trans
   (q6p hv hp hσ2 z0 hyS)
 have hRg : (∑ y ∈ Sg, ν y) * δ ≤ R := by
  rw [Finset.sum_mul]; exact (Finset.sum_le_sum fun y hy => q6ml (hkl y hy) (hν.1 y)).trans
   (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun y hy _ =>
    mul_nonneg (hν.1 y) (boundaryLocalKL_nonneg hv hp hy))
 simpa only [δ, M, Nat.cast_pow, Nat.cast_ofNat] using (q6mr hSgm
  (by have := log_two_pos; positivity)).trans (hRg.trans hRl)

/-- Explicit all-`w` inverse-word-size lower bound at `K = 1, sigma = 2`:
`1 / (8000 * w) <= worstCaseRedundancy w 0 2` for every `w >= 1` (proved from the binary `w`-cycle
family for `1 <= w <= 4` and from the fixed table `M = 8, f = (3, 5)` for all `w >= 5`). -/
theorem word_size_lower_bound_one_two (w : ℕ) (hw : 1 ≤ w) :
    1 / (8000 * (w : ℝ)) ≤ worstCaseRedundancy w 0 2 := by
 have hl2 := log_two_bounds.2; have hl2p := log_two_pos; by_cases hw4 : w ≤ 4
 · set p : ℝ := (2 ^ (w - 1) : ℝ) / ((2 ^ w : ℝ) + 1)
   have h2w : 2 * (2 ^ (w - 1) : ℝ) = 2 ^ w := by
    conv_rhs => rw [show w = w - 1 + 1 by omega, pow_succ, mul_comm]
   have hp0 : 0 < p := by positivity
   have hp1 : p < 1 / 2 := by
    simp only [p]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
   have hpn := q6b hp0 (by linarith) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
   rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show p / (1 / 2) = 2 * p by ring,
    show (1 - p) / (1 / 2) = 2 * (1 - p) by ring, Real.log_mul two_ne_zero hp0.ne',
    Real.log_mul two_ne_zero (by linarith)] at hpn
   have hbe : p * (Real.log 2 + Real.log p) + (1 - p) * (Real.log 2 + Real.log (1 - p)) =
     Real.log 2 * (1 - binaryEntropy p) := by rw [binaryEntropy]; field_simp; ring
   have h2l : (2 ^ w : ℝ) ≤ 16 := by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hw4
   have hsq : (1 / 34 : ℝ) ^ 2 ≤ (p - 1 / 2) ^ 2 := by
    rw [show p - 1 / 2 = -(1 / (2 * ((2 ^ w : ℝ) + 1))) by simp only [p]; field_simp; linarith,
     neg_sq]; exact pow_le_pow_left₀ (by norm_num)
     (q6dl zero_le_one (by positivity) (by linarith)) 2
   have hcy : 1 - binaryEntropy p ≤ worstCaseRedundancy w 0 2 := by
    simpa [p] using multiword_binary_cycle_lower_bound w 0 hw
   refine (le_trans (b := 2 * (p - 1 / 2) ^ 2 / Real.log 2) ?_
    ((div_le_iff₀' hl2p).mpr (by linarith))).trans hcy
   rw [div_le_div_iff₀ (by positivity) hl2p]
   nlinarith [Nat.one_le_cast (α := ℝ).mpr hw, Nat.cast_le (α := ℝ).mpr hw4]
 · have h32 : 32 ≤ 2 ^ w :=
    le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))
   let f : Fin 2 → ℕ := ![3, 5]; have hc0 : cumFreq f 0 = 0 := by simp [cumFreq]
   have hc1 : cumFreq f 1 = 3 := by
    rw [cumFreq, show Finset.univ.filter (· < (1 : Fin 2)) = {0} by ext s; fin_cases s <;> simp]
    simp [f]
   have hlb := q6w (κ := 0) (m := 3) (f := f) hw le_rfl 0 rfl
    (fun s => by fin_cases s <;> simp [f]) (by simp [f]) 3 (by norm_num)
    (fun s => by fin_cases s <;> simp [f]) (fun _ _ => by omega) 3 41
    (fun r _ _ => by
     rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [f])
    (fun _ _ => by omega) (fun s a y _ _ he => by
     have := Nat.div_add_mod y 8; have := Nat.mod_lt y (by norm_num : 0 < 8)
     rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl <;>
      fin_cases s <;> simp [hc0, hc1, f] at he <;> omega)
    (5 / 8) (by norm_num) (fun y T hT => by
     rw [show T = Finset.univ.filter (· ∈ T) by ext; simp, Finset.sum_filter, Fin.sum_univ_two]
     simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]; split_ifs with h0 h1
     · obtain ⟨a, _, _, e0⟩ := hT 0 h0; obtain ⟨a', _, _, e1⟩ := hT 1 h1
       simp only [hc0, hc1, f, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1; omega
     all_goals norm_num)
   have hH : (19 : ℝ) / 20 ≤ modelEntropy (2 ^ 3) f := by
    rw [modelEntropy, Fin.sum_univ_two, le_div_iff₀ hl2p]
    have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 15 * 5 ^ 25 < 2 ^ 82)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
     Real.log_pow] at hl; simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast at hl ⊢; rw [Real.log_div (by norm_num) (by norm_num),
     Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; linarith
   refine le_trans ?_ ((q6mr (q6dr hH (by positivity)) (by positivity)).trans hlb)
   push_cast; rw [show (19 : ℝ) / 20 / ((1 + 5 / 8) * w) * (2 * (3 / (2 ^ 3 * 41)) ^ 2 /
    Real.log 2) = 19 / 20 / (13 / 8) * (2 * (3 / 328) ^ 2) / Real.log 2 / w by norm_num; ring,
    show 1 / (8000 * (w : ℝ)) = 1 / 8000 / w by rw [div_div]]
   exact q6dr ((le_div_iff₀ hl2p).mpr (by norm_num; linarith)) w.cast_nonneg
private lemma q6o (w κ σ : ℕ) (hw : 1 ≤ w) (hσ : 2 ≤ σ) : 0 < worstCaseRedundancy w κ σ := by
 let m := w + σ + 2; have h2m : 2 * σ + 4 ≤ 2 ^ m := by
  have : 8 * 2 ^ σ ≤ 2 ^ m := by
   rw [show m = w + 2 + σ by omega, pow_add]; exact Nat.mul_le_mul_right _
    (le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have := @Nat.lt_two_pow_self σ; omega
 let z0 : Fin σ := ⟨0, by omega⟩; let z1 : Fin σ := ⟨1, hσ⟩; let f : Fin σ → ℕ := fun s =>
  (if s = z0 then 2 ^ m - σ - σ % 2 else 0) + (if s = z1 then σ % 2 else 0) + 1
 have hfp : ∀ s, 0 < f s := fun _ => by dsimp only [f]; omega
 have hfs : ∑ s, f s = 2 ^ m := by
  simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
   Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; omega
 have h01 : z0 ≠ z1 := fun h => by simpa [z0, z1] using congrArg Fin.val h
 have hme : 2 ^ m % 2 = 0 := by rw [show m = m - 1 + 1 by omega, pow_succ]; omega
 have hfo : f z0 % 2 = 1 := by simp only [f, ↓reduceIte, if_neg h01]; omega
 have hfh : 2 ^ m < 2 * f z0 := by simp only [f, ↓reduceIte, if_neg h01]; omega
 have hm : ValidRansModel w m σ f := ⟨hw, by omega, hfp, hfs⟩
 let b := 2 ^ w; let K := 2 ^ κ; let M := 2 ^ m; let π := ransSpread M hm.2.1 f
 have hq0 := contiguous_freq (ransSpread_isContiguous hm.2.1 hfp hfs) z0
 have hv := validRans_to_validSpread κ hm
 let z := boundaryPre π; let sh := boundaryShift b K π; let nx := boundaryNext b K π
 set p := matchedSource π; let kl := boundaryLocalKL π p
 have hp := matchedSource_valid hv.2.2.1 hv.2.2.2.2
 obtain ⟨ν, hν⟩ := exists_boundaryStationary b K π p hv hp
 set S := Finset.Ico (K * M) (b * (K * M)); set R := ∑ y ∈ S, ν y * kl y
 refine lt_of_lt_of_le ?_ ((rans_redundancy_wellposed w κ σ hw hm.2.1).2.1.1
  ⟨m, f, hm, (contiguous_hasRansRedundancy_iff hm R).mpr
   (boundary_chain_duality b K π p ν hv hp hν).2.1⟩)
 by_contra hnp; have h0 : ∀ y ∈ S, 0 < ν y → kl y = 0 := fun y hy hνp =>
  le_antisymm (le_of_not_gt fun hk => hnp ((mul_pos hνp hk).trans_le
   (Finset.single_le_sum (fun z hz => mul_nonneg (hν.1 z) (boundaryLocalKL_nonneg hv hp hz)) hy)))
   (boundaryLocalKL_nonneg hv hp hy)
 have hds : ∀ k, ∀ y ∈ S, 0 < ν y → 2 ^ (m + k) ∣ y := fun k => by
  induction k with
  | zero =>
    intro y hy hνp; have hpn := q6p hv hp hσ z0 hy
    rw [show boundaryLocalKL π p y = 0 from h0 y hy hνp, mul_zero] at hpn
    have heq : p z0 = (z z0 y : ℝ) / y := by
     nlinarith [sq_nonneg (p z0 - (z z0 y : ℝ) / y)]
    have hyp : (0 : ℝ) < y :=
     Nat.cast_pos.mpr ((Nat.mul_pos hv.2.1 hv.2.2.1).trans_le (Finset.mem_Ico.mp hy).1)
    have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hv.2.2.1
    simp only [p, matchedSource] at heq; rw [hq0, div_eq_div_iff hMr.ne' hyp.ne'] at heq
    have hn : f z0 * y = z z0 y * M := by exact_mod_cast heq
    exact q6v hfo ⟨z z0 y, by simpa [M, mul_comm] using hn⟩
  | succ k ih =>
    intro y hy hνp; obtain ⟨a, hya⟩ : M ∣ y := dvd_trans ⟨2 ^ k, by rw [pow_add]⟩ (ih y hy hνp)
    set y' := nx z0 y; have hy' := (boundaryNext_spec hv z0 hy).1
    have hν' : 0 < ν y' := (mul_pos hνp (hp.1 z0)).trans_le ((q6ml
     (Finset.single_le_sum (f := p) (s := Finset.univ.filter fun s => nx s y = y')
      (fun s _ => (hp.1 s).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ z0, rfl⟩)) hνp.le).trans
     ((Finset.single_le_sum (f := fun z => ν z * ∑ s ∈ Finset.univ.filter
       (fun s => nx s z = y'), p s)
      (fun z _ => mul_nonneg (hν.1 z) (Finset.sum_nonneg fun s _ => (hp.1 s).le)) hy).trans_eq
      (hν.2.2.2 y' hy')))
    have hpe : z z0 y = a * f z0 := by
     dsimp [z]; rw [boundaryPre, hya, Nat.mul_div_cancel_left _ hv.2.2.1, Nat.mul_mod_right, hq0]
     simp [spreadPrefixCount]
    have hj1 : sh z0 y ≤ 1 := by
     by_contra hg; have hj := (boundaryNext_spec hv z0 hy).2 1 (Nat.lt_of_not_ge hg)
     rw [pow_one] at hj; change b * z z0 y < K * M at hj; rw [hpe] at hj
     have hag : K ≤ a := (Nat.mul_le_mul_right_iff hv.2.2.1).mp
      (by have := (Finset.mem_Ico.mp hy).1; rwa [hya, mul_comm M a] at this)
     have hb2 : 2 ≤ b := Nat.le_self_pow (by omega) 2
     exact hj.not_ge (((Nat.mul_le_mul_right M hag).trans
      ((Nat.mul_lt_mul_of_pos_left hfh (hv.2.1.trans hag)).le.trans_eq (by ring))).trans
      (Nat.mul_le_mul_right _ hb2))
    have hyd : y' ∣ 2 ^ w * a * f z0 := by
     dsimp only [y', nx, boundaryNext]; dsimp only [z] at hpe; rw [hpe]
     rcases (by dsimp only [sh] at hj1; omega :
      boundaryShift b K π z0 y = 0 ∨ boundaryShift b K π z0 y = 1) with h | h
     · simp only [h, pow_zero, one_mul]; exact ⟨2 ^ w, by ring⟩
     · simp only [h, pow_one, b]; exact ⟨1, by ring⟩
    have hd2 : 2 ^ (m - w + (m + k)) ∣ M * a := by
     have h := mul_dvd_mul_left (2 ^ (m - w)) (q6v hfo ((ih y' hy' hν').trans hyd))
     rwa [← mul_assoc, ← pow_add (a := 2) (m - w) w, Nat.sub_add_cancel (by omega), ← pow_add] at h
    exact (Nat.pow_dvd_pow 2 (by omega)).trans (hya ▸ hd2)
 obtain ⟨y0, hy0, hv0⟩ : ∃ y0 ∈ S, 0 < ν y0 := by
  by_contra h; push Not at h
  linarith [hν.2.2.1, Finset.sum_eq_zero (s := S) fun y hy => le_antisymm (h y hy) (hν.1 y)]
 have := Nat.le_of_dvd ((Nat.mul_pos hv.2.1 hv.2.2.1).trans_le (Finset.mem_Ico.mp hy0).1)
  (hds y0 y0 hy0 hv0)
 have := (@Nat.lt_two_pow_self y0).trans_le
  (Nat.pow_le_pow_right (by norm_num) (by omega : y0 ≤ m + y0))
 omega

/-- Matching `Theta_{K, sigma}(1 / w)` word-size scaling: for every precision exponent `kappa >= 0`
(`K = 2 ^ kappa`) and alphabet size `sigma >= 2`, there exist constants `0 < c_1 <= c_2` such that
`c_1 / w <= worstCaseRedundancy w kappa sigma <= c_2 / w` for all word widths `w >= 1`. -/
theorem word_size_theta_scaling (κ σ : ℕ) (hσ : 2 ≤ σ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ w : ℕ, 1 ≤ w →
        c₁ / (w : ℝ) ≤ worstCaseRedundancy w κ σ ∧
        worstCaseRedundancy w κ σ ≤ c₂ / (w : ℝ) := by
 let W := fun w => worstCaseRedundancy w κ σ
 let c₂ : ℝ := ((2 ^ κ : ℝ) + 1) ^ 2 *
  (Real.log σ / Real.log 2 + spechtRedundancy (2 ^ κ)) / ((2 ^ κ : ℝ) ^ 4 * Real.log 2)
 have hub : ∀ w : ℕ, 1 ≤ w → W w ≤ c₂ / w := fun w hw =>
  (universal_inverse_word_size_bound w κ σ hw (by omega)).trans_eq (by dsimp only [c₂]; field_simp)
 let m := 2 * κ + 2 * σ + 6; let K := 2 ^ κ; let M := 2 ^ m; have hMb : 64 * K * σ ^ 2 ≤ M := by
  have hs : σ ^ 2 ≤ 2 ^ (2 * σ) := by
   rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (@Nat.lt_two_pow_self σ).le 2
  refine (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num : 64 ≤ 2 ^ 6)
   (Nat.pow_le_pow_right (by norm_num) (by omega : κ ≤ 2 * κ))) hs).trans_eq ?_
  simp only [M, m, ← pow_add]; congr 1; omega
 have hK1 : 1 ≤ K := Nat.one_le_two_pow; have hMp : 0 < M := by positivity
 have hqd : 4 ≤ M / (2 * σ) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
 let q0 := 2 * (M / (2 * σ)) - 1; have hq7 : 7 ≤ q0 := by omega
 have hsq : σ * q0 + σ = 2 * σ * (M / (2 * σ)) := by
  dsimp only [q0]; zify [show 1 ≤ 2 * (M / (2 * σ)) by omega]; ring
 have hqi : σ * q0 + σ ≤ M := hsq.trans_le (by linarith [Nat.div_mul_le_self M (2 * σ)])
 have hql : M ≤ 4 * σ * q0 := by
  nlinarith [Nat.div_add_mod M (2 * σ), Nat.mod_lt M (by omega : 0 < 2 * σ),
   show M / (2 * σ) ≤ q0 by omega]
 let rm := M - σ * q0; let d := if σ % 2 = 1 ∧ (q0 + rm) % 4 = 0 then 2 else 0
 let s1 : Fin σ := ⟨σ - 1, by omega⟩; let s2 : Fin σ := ⟨σ - 2, by omega⟩
 let z0 : Fin σ := ⟨0, by omega⟩
 have h12 : s1 ≠ s2 := fun h => by have := congrArg Fin.val h; dsimp [s1, s2] at this; omega
 have h01 : z0 ≠ s1 := fun h => by have := congrArg Fin.val h; dsimp [z0, s1] at this; omega
 let f : Fin σ → ℕ := fun s => q0 + (if s = s1 then rm - d else 0) + (if s = s2 then d else 0)
 have hfg : ∀ s, q0 ≤ f s := fun _ => by dsimp only [f]; omega
 have hfp : ∀ s, 0 < f s := fun s => lt_of_lt_of_le (by omega) (hfg s)
 have hfs : ∑ s, f s = M := by
  simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
   Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  dsimp only [rm, d]; split_ifs <;> omega
 have hfo : f z0 % 2 = 1 := by dsimp only [f, d]; rw [if_neg h01]; split_ifs <;> omega
 have hn4 : ∀ s, f s % 4 ≠ 0 := fun s => by
  by_cases hs : s = s1
  · subst hs; simp only [f, ↓reduceIte, if_neg h12, add_zero, d]
    by_cases ho : σ % 2 = 1
    · by_cases h4 : (q0 + rm) % 4 = 0
      · rw [if_pos ⟨ho, h4⟩]; omega
      · rw [if_neg fun h => h4 h.2]; exact h4
    · rw [if_neg fun h => ho h.1]
      have : M % 2 = 0 := by dsimp only [M]; rw [show m = m - 1 + 1 by omega, pow_succ]; omega
      have : ((σ - 1) * q0) % 2 = 1 := by
       rw [Nat.mul_mod, show (σ - 1) % 2 = 1 by omega, show q0 % 2 = 1 by omega]
      have : (σ - 1) * q0 + q0 = σ * q0 := by
       rw [show σ * q0 = (σ - 1 + 1) * q0 by congr 1; omega, add_mul, one_mul]
      dsimp only [rm]; omega
  · dsimp only [f, d]; rw [if_neg hs]; split_ifs <;> omega
 have hq2 : 2 * K * M < q0 ^ 2 := by
  nlinarith [show M ^ 2 ≤ 16 * σ ^ 2 * q0 ^ 2 by nlinarith,
   show 32 * σ ^ 2 * K * M < M ^ 2 by nlinarith, show 0 < σ ^ 2 by positivity]
 have hnm : ∀ s a c, 1 ≤ a → a * q0 < K * M → c * f s ≠ a * M := fun s a c ha1 hal he => by
  have hM2 : M = 2 * 2 ^ (m - 1) := by
   dsimp only [M]; conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ, mul_comm]
  let g := if f s % 2 = 1 then f s else f s / 2
  have := hn4 s; have hgo : g % 2 = 1 := by dsimp only [g]; split_ifs <;> omega
  have hdv : 2 ^ (m - 1) ∣ c * g := by
   dsimp only [g]; split_ifs with h
   · exact ⟨2 * a, by rw [he, hM2]; ring⟩
   · exact ⟨a, by have : f s = 2 * (f s / 2) := by omega
                  rw [this, hM2] at he; linarith⟩
  have hcg : 2 ^ (m - 1) ≤ c := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 =>
   (Nat.mul_pos ha1 hMp).ne' (by simpa [h0] using he.symm)) (q6v hgo hdv)
  have hfa := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right (f s) hcg).trans_eq
   (by rw [he, hM2]; ring : c * f s = 2 ^ (m - 1) * (2 * a))) (by positivity)
  nlinarith [hfg s]
 let Y := (K * M + 1) * (M + 1) * M; let w0 := K * M * M + 1
 have hHp : 0 < modelEntropy M f := div_pos (neg_pos.mpr (Finset.sum_neg (fun s _ => by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hMp
  have hfr : 0 < (f s : ℝ) / M := div_pos (Nat.cast_pos.mpr (hfp s)) hMr
  let t : Fin σ := if s.1 = 0 then ⟨1, hσ⟩ else z0
  have hpr := Finset.sum_le_sum_of_subset (f := f) (Finset.subset_univ {s, t})
  rw [Finset.sum_pair fun h => by
   have := congrArg Fin.val h; by_cases h0 : s.1 = 0 <;> simp [t, z0, h0] at this, hfs] at hpr
  have := hfp t
  exact mul_neg_of_pos_of_neg hfr (Real.log_neg hfr ((div_lt_one hMr).mpr (Nat.cast_lt.mpr
   (by omega))))) ⟨z0, Finset.mem_univ _⟩)) log_two_pos
 set ci : ℝ := modelEntropy M f / 2 * (2 * (1 / ((M : ℝ) * Y)) ^ 2 / Real.log 2)
 have hcp : 0 < ci := by
  have := log_two_pos; have : (0 : ℝ) < M := Nat.cast_pos.mpr hMp
  have : (0 : ℝ) < Y := by positivity
  positivity
 have hlg : ∀ w, w0 ≤ w → ci / w ≤ W w := fun w hw => by
  refine (le_of_eq (by simp only [ci, M]; norm_num; ring)).trans
   (q6w (by dsimp [w0] at hw; omega) hσ z0 rfl hfp hfs q0 (by omega) hfg (fun a ha =>
    (by have : a ≤ K * M := (Nat.le_mul_of_pos_right a (by omega)).trans ha.le
        dsimp [w0] at hw; nlinarith : a * M < w).trans Nat.lt_two_pow_self) 1 Y
   (fun r hr1 hrl => by
    have hne : f z0 * r ≠ M * min r (f z0) := fun he =>
     (Nat.le_of_dvd hr1 (q6v hfo ⟨min r (f z0), by rw [mul_comm, he]⟩)).not_gt hrl
    have hiz : (1 : ℤ) ≤ |(f z0 : ℤ) * r - (M : ℤ) * (min r (f z0) : ℕ)| :=
     Int.add_one_le_iff.mpr (abs_pos.mpr fun hz => hne (by exact_mod_cast sub_eq_zero.mp hz))
    simpa only [M, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
     (by exact_mod_cast hiz : (1 : ℝ) ≤ |(f z0 : ℝ) * r - (M : ℝ) * ((min r (f z0) : ℕ) : ℝ)|))
   (fun a ha => by
    have : a ≤ K * M := (Nat.le_mul_of_pos_right a (by omega)).trans ha.le
    exact (Nat.mul_le_mul_right M ((by omega : a + 1 ≤ K * M + 1).trans
     (Nat.le_mul_of_pos_right _ (by positivity)))).trans (Nat.le_succ Y))
   (fun s a y ha1 haw he => ⟨((q6d y hMp).trans_le (Nat.mul_le_mul_right M (by
    have h1 : a < K * M := (Nat.le_mul_of_pos_right a (by omega)).trans_lt haw
    have h2 : y / M ≤ a * M := (Nat.le_mul_of_pos_right _ (by omega)).trans
     ((Nat.mul_le_mul_left _ (hfg s)).trans ((Nat.le_add_right _ _).trans_eq he))
    nlinarith only [h1, h2]))).le, fun ⟨c, hyc⟩ => by
    rw [hyc, Nat.mul_div_cancel_left _ hMp, Nat.mul_mod_right, Nat.zero_sub, Nat.zero_min,
     add_zero] at he; exact hnm s a c ha1 haw he⟩)
   1 zero_le_one (fun _ _ _ => (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans_eq
    (by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, ← Nat.cast_sum, hfs]
        dsimp only [M]; push_cast; exact mul_inv_cancel₀ (by positivity))))
 obtain ⟨c₁, h1m, h1l⟩ := Finset.exists_min_image
  (insert ci ((Finset.Ico 1 w0).image fun w : ℕ => (w : ℝ) * W w)) id
  ⟨ci, Finset.mem_insert_self _ _⟩
 have h1p : 0 < c₁ := by
  rcases Finset.mem_insert.mp h1m with rfl | hm
  · exact hcp
  · obtain ⟨w, wm, rfl⟩ := Finset.mem_image.mp hm; have w1 := (Finset.mem_Ico.mp wm).1
    exact mul_pos (Nat.cast_pos.mpr w1) (q6o w κ σ w1 hσ)
 have hlb : ∀ w : ℕ, 1 ≤ w → c₁ / w ≤ W w := fun w hw =>
  if h : w < w0 then (div_le_iff₀ (Nat.cast_pos.mpr hw)).mpr ((mul_comm (w : ℝ) _).symm ▸
   h1l _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, Finset.mem_Ico.mpr ⟨hw, h⟩, rfl⟩)))
  else (q6dr (h1l ci (Finset.mem_insert_self _ _)) w.cast_nonneg).trans (hlg w (le_of_not_gt h))
 exact ⟨c₁, c₂, h1p, by simpa using (hlb 1 le_rfl).trans (hub 1 le_rfl),
  fun w h => ⟨hlb w h, hub w h⟩⟩

/-!
## Section 7: Combined Resolution Theorem
-/

/-- Combined resolution of the bounded-alphabet worst-case redundancy problem for matched streaming
rANS posed by Kamila Szewczyk (arXiv:2612.05965, Section VII, first open question, p. 8):
(1) unique existence of the matched asymptotic mean redundancy `R` for every valid streaming rANS
model, well-posedness and comparison with Specht's unbounded-alphabet bound `U(2 ^ kappa)`, and
exact zero redundancy at `sigma = 1`;
(2) exact radix-`2` binary and ternary closed form
`r_2(2 ^ kappa; 2) = r_2(2 ^ kappa; 3) = 1 - h_2(2 ^ kappa / (2 * 2 ^ kappa + 1)) < U(2 ^ kappa)`
for every `kappa >= 0` (yielding `5 / 3 - log_2 3` at `K = 1`), strict unattainability on dyadic
table sizes `M = 2 ^ m`, and strict separation `r_2(1; 3) < r_2(1; 4)`;
(3) universal binary period-`M` spread (and hence tANS) rigidity for all integers `K >= 1, M >= 2`
and universal ternary contiguous rANS rigidity for all integers `K >= 1, M >= 3`, together with the
explicit multi-word binary `w`-cycle family strictly improving Szewczyk's Corollary 1 for every
`kappa >= 1` and `M = 2 ^ m >= 8 * (2 ^ kappa) ^ 2`;
(4) explicit exponential convergence
`U(2 ^ kappa) - r_{2 ^ w}(2 ^ kappa; sigma) <= C(2 ^ kappa) / (2 ^ w) ^ (2 * t)` with
`t = floor((sigma - 1) / (2 ^ w - 1))` for all `w >= 1` and `sigma >= 2 ^ w`, and the exact
first-jump threshold `sigma_*(1) = 4`, `sigma_*(2 ^ kappa) = kappa + 3` (`kappa >= 1`) of the
radix-`2` prefix-tree envelope;
(5) sharp all-radix asymptotic phase transition `r_{2 ^ w}(2 ^ kappa; sigma) / U(2 ^ kappa) -> 1`
as `kappa -> infinity` if and only if `sigma >= 2 ^ w`, driven by the uniform sub-radix escape
bound for all `sigma < 2 ^ w`; and
(6) universal `O(1 / w)` upper bound, explicit all-`w` constant `1 / (8000 * w) <= r_{2 ^ w}(1; 2)`,
and matching `Theta_{K, sigma}(1 / w)` word-size scaling for every `kappa >= 0` and `sigma >= 2`. -/
theorem szewczyk_bounded_alphabet_rans_resolution :
    (∀ w κ m σ : ℕ, ∀ f : Fin σ → ℕ, ValidRansModel w m σ f →
      ∃! R : ℝ, HasRansRedundancy w κ m f R) ∧
    (∀ w κ σ : ℕ, 1 ≤ w → 1 ≤ σ →
      IsLUB (ransRedundancySet w κ σ) (worstCaseRedundancy w κ σ) ∧
      0 ≤ worstCaseRedundancy w κ σ ∧
      worstCaseRedundancy w κ σ ≤ spechtRedundancy (2 ^ κ)) ∧
    (∀ w κ : ℕ, 1 ≤ w → worstCaseRedundancy w κ 1 = 0) ∧
    (∀ κ : ℕ,
      worstCaseRedundancy 1 κ 2 = binarySupremum (2 ^ κ) ∧
      worstCaseRedundancy 1 κ 3 = binarySupremum (2 ^ κ) ∧
      binarySupremum (2 ^ κ) < spechtRedundancy (2 ^ κ) ∧
      (∀ R ∈ ransRedundancySet 1 κ 2, R < binarySupremum (2 ^ κ)) ∧
      (∀ R ∈ ransRedundancySet 1 κ 3, R < binarySupremum (2 ^ κ))) ∧
    worstCaseRedundancy 1 0 3 < worstCaseRedundancy 1 0 4 ∧
    (∀ (K M : ℕ) (π : Fin M → Fin 2) (R : ℝ),
      ValidPeriodSpread 2 K M 2 π → HasSpreadRedundancy 2 K π (matchedSource π) R →
      R ≤ binarySupremum K ∧ (R = binarySupremum K ↔ IsExtremalBinarySpread K M π)) ∧
    (∀ (K M : ℕ) (f : Fin 3 → ℕ) (π : Fin M → Fin 3) (R : ℝ),
      1 ≤ K → 3 ≤ M → (∀ s : Fin 3, 0 < f s) → ∑ s : Fin 3, f s = M →
      IsContiguousRansSpread f π → HasSpreadRedundancy 2 K π (matchedSource π) R →
      R ≤ binarySupremum K ∧ (R = binarySupremum K ↔ IsExtremalTernaryFreq K M f)) ∧
    (∀ w κ σ : ℕ, 1 ≤ w → 2 ^ w ≤ σ →
      spechtRedundancy (2 ^ κ) - worstCaseRedundancy w κ σ ≤
        ((2 ^ κ : ℝ) + 1) ^ 2 / (8 * (2 ^ κ : ℝ) ^ 4 * Real.log 2) /
          (2 ^ w : ℝ) ^ (2 * prefixTreeDepth (2 ^ w) σ)) ∧
    (∀ w σ : ℕ, 1 ≤ w → 2 ≤ σ →
      (Filter.Tendsto
        (fun κ : ℕ => worstCaseRedundancy w κ σ / spechtRedundancy (2 ^ κ))
        Filter.atTop (nhds 1) ↔ 2 ^ w ≤ σ)) ∧
    (∀ w : ℕ, 1 ≤ w → 1 / (8000 * (w : ℝ)) ≤ worstCaseRedundancy w 0 2) ∧
    (∀ κ σ : ℕ, 2 ≤ σ →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
        ∀ w : ℕ, 1 ≤ w →
          c₁ / (w : ℝ) ≤ worstCaseRedundancy w κ σ ∧
          worstCaseRedundancy w κ σ ≤ c₂ / (w : ℝ)) :=
  ⟨fun w κ m σ f hmod => (rans_redundancy_wellposed w κ σ hmod.1 hmod.2.1).1 m f hmod,
   fun w κ σ hw hσ =>
     let h := rans_redundancy_wellposed w κ σ hw hσ
     ⟨h.2.1, h.2.2.2.1, le_trans h.2.2.2.2.1 h.2.2.2.2.2⟩,
   fun w κ hw => worstCaseRedundancy_one w κ hw,
   fun κ =>
     let hb := binary_radix_two_exact_supremum κ
     let ht := ternary_radix_two_exact_supremum κ
     ⟨hb.1, ht.1, hb.2.2.1, hb.2.2.2.1, ht.2.2.2.1⟩,
   (ternary_radix_two_exact_supremum 0).2.2.2.2.2,
   fun K M π R hv hR => binary_period_spread_universal_bound K π R hv hR,
   fun K M f π R hK hM hfp hfs hc hR => ternary_rans_universal_bound K M f π R hK hM hfp hfs hc hR,
   fun w κ σ hw hσ => by
     simpa only [Nat.cast_pow, Nat.cast_ofNat] using
       (worstCaseRedundancy_exponential_sandwich w κ σ hw hσ).2.2.2,
   fun w σ hw hσ => (bounded_alphabet_phase_transition w σ hw hσ).1.symm,
   word_size_lower_bound_one_two,
   word_size_theta_scaling⟩

end Arxiv261205965

end
