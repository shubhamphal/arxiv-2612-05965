module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Arxiv261205965

def ValidRansModel (w m σ : ℕ) (f : Fin σ → ℕ) : Prop :=
  1 ≤ w ∧ 1 ≤ σ ∧ (∀ s : Fin σ, 0 < f s) ∧ ∑ s : Fin σ, f s = 2 ^ m

def cumFreq {σ : ℕ} (f : Fin σ → ℕ) (s : Fin σ) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin σ => t < s), f t

def ransCoding {σ : ℕ} (M : ℕ) (f : Fin σ → ℕ) (s : Fin σ) (z : ℕ) : ℕ :=
  z / f s * M + cumFreq f s + z % f s

def ransEmitCount {σ : ℕ} (b K : ℕ) (f : Fin σ → ℕ) (s : Fin σ) (x : ℕ) : ℕ :=
  Nat.log b (x / (K * f s))

def ransStep {σ : ℕ} (b K M : ℕ) (f : Fin σ → ℕ) (s : Fin σ) (x : ℕ) : ℕ :=
  ransCoding M f s (x / b ^ ransEmitCount b K f s x)

noncomputable def ransExpectedBits {σ : ℕ} (w K M : ℕ) (f : Fin σ → ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, x =>
      ∑ s : Fin σ, (f s : ℝ) / (M : ℝ) *
        (((w * ransEmitCount (2 ^ w) K f s x : ℕ) : ℝ) +
          ransExpectedBits w K M f n (ransStep (2 ^ w) K M f s x))

noncomputable def modelEntropy {σ : ℕ} (M : ℕ) (f : Fin σ → ℕ) : ℝ :=
  -(∑ s : Fin σ, (f s : ℝ) / (M : ℝ) * Real.log ((f s : ℝ) / (M : ℝ))) / Real.log 2

def HasRansRedundancy {σ : ℕ} (w κ m : ℕ) (f : Fin σ → ℕ) (R : ℝ) : Prop :=
  ∀ x ∈ Finset.Ico (2 ^ κ * 2 ^ m) (2 ^ w * (2 ^ κ * 2 ^ m)),
    Filter.Tendsto
      (fun n : ℕ =>
        ransExpectedBits w (2 ^ κ) (2 ^ m) f n x / (n : ℝ) - modelEntropy (2 ^ m) f)
      Filter.atTop (nhds R)

def ransRedundancySet (w κ σ : ℕ) : Set ℝ :=
  {R : ℝ | ∃ (m : ℕ) (f : Fin σ → ℕ), ValidRansModel w m σ f ∧ HasRansRedundancy w κ m f R}

noncomputable def worstCaseRedundancy (w κ σ : ℕ) : ℝ :=
  sSup (ransRedundancySet w κ σ)

def cumRansRedundancySet (w κ σ : ℕ) : Set ℝ :=
  {R : ℝ | ∃ σ' ∈ Finset.Icc 1 σ, R ∈ ransRedundancySet w κ σ'}

noncomputable def cumWorstCaseRedundancy (w κ σ : ℕ) : ℝ :=
  sSup (cumRansRedundancySet w κ σ)

def spreadFreq {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) : ℕ :=
  (Finset.univ.filter (fun r : Fin M => π r = s)).card

def ValidPeriodSpread (b K M σ : ℕ) (π : Fin M → Fin σ) : Prop :=
  2 ≤ b ∧ 1 ≤ K ∧ 1 ≤ M ∧ 1 ≤ σ ∧ ∀ s : Fin σ, 0 < spreadFreq π s

def spreadPrefixCount {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) (r : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin M => i.1 < r ∧ π i = s)).card

def spreadSlot {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) (t : ℕ) : ℕ :=
  ((Finset.range M).filter (fun r : ℕ => spreadPrefixCount π s (r + 1) ≤ t)).card

def spreadCoding {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) (z : ℕ) : ℕ :=
  z / spreadFreq π s * M + spreadSlot π s (z % spreadFreq π s)

def spreadEmitCount {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (s : Fin σ) (x : ℕ) : ℕ :=
  Nat.log b (x / (K * spreadFreq π s))

def spreadStep {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (s : Fin σ) (x : ℕ) : ℕ :=
  spreadCoding π s (x / b ^ spreadEmitCount b K π s x)

noncomputable def spreadExpectedWords {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (q : Fin σ → ℝ) :
    ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, x =>
      ∑ s : Fin σ, q s *
        ((spreadEmitCount b K π s x : ℝ) +
          spreadExpectedWords b K π q n (spreadStep b K π s x))

def ValidSource {σ : ℕ} (q : Fin σ → ℝ) : Prop :=
  (∀ s : Fin σ, 0 < q s) ∧ ∑ s : Fin σ, q s = 1

noncomputable def matchedSource {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) : ℝ :=
  (spreadFreq π s : ℝ) / (M : ℝ)

noncomputable def sourceEntropy {σ : ℕ} (q : Fin σ → ℝ) : ℝ :=
  -(∑ s : Fin σ, q s * Real.log (q s)) / Real.log 2

def HasSpreadRedundancy {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (q : Fin σ → ℝ) (R : ℝ) : Prop :=
  ∀ x ∈ Finset.Ico (K * M) (b * (K * M)),
    Filter.Tendsto
      (fun n : ℕ =>
        Real.log (b : ℝ) / Real.log 2 * spreadExpectedWords b K π q n x / (n : ℝ) -
          sourceEntropy q)
      Filter.atTop (nhds R)

def boundaryPre {M σ : ℕ} (π : Fin M → Fin σ) (s : Fin σ) (y : ℕ) : ℕ :=
  y / M * spreadFreq π s + spreadPrefixCount π s (y % M)

def boundaryShift {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (s : Fin σ) (y : ℕ) : ℕ :=
  ((Finset.range (K * M)).filter (fun j : ℕ => b ^ j * boundaryPre π s y < K * M)).card

def boundaryNext {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (s : Fin σ) (y : ℕ) : ℕ :=
  b ^ boundaryShift b K π s y * boundaryPre π s y

noncomputable def boundaryLocalKL {M σ : ℕ} (π : Fin M → Fin σ) (q : Fin σ → ℝ) (y : ℕ) : ℝ :=
  (∑ s : Fin σ, q s * Real.log (q s / ((boundaryPre π s y : ℝ) / (y : ℝ)))) / Real.log 2

def IsBoundaryStationary {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (q : Fin σ → ℝ)
    (ν : ℕ → ℝ) : Prop :=
  (∀ y : ℕ, 0 ≤ ν y) ∧
  (∀ y : ℕ, y ∉ Finset.Ico (K * M) (b * (K * M)) → ν y = 0) ∧
  ∑ y ∈ Finset.Ico (K * M) (b * (K * M)), ν y = 1 ∧
  ∀ y' ∈ Finset.Ico (K * M) (b * (K * M)),
    ∑ y ∈ Finset.Ico (K * M) (b * (K * M)),
      ν y * ∑ s ∈ Finset.univ.filter (fun s : Fin σ => boundaryNext b K π s y = y'), q s = ν y'

def IsContiguousRansSpread {M σ : ℕ} (f : Fin σ → ℕ) (π : Fin M → Fin σ) : Prop :=
  (∀ s : Fin σ, 0 < f s) ∧
  ∑ s : Fin σ, f s = M ∧
  ∀ r : Fin M, ∀ s : Fin σ, cumFreq f s ≤ r.1 ∧ r.1 < cumFreq f s + f s → π r = s

def IsExtremalBinarySpread (K M : ℕ) (π : Fin M → Fin 2) : Prop :=
  (2 * K + 1) ∣ M ∧
  ∃ a : Fin 2, ∀ r : Fin M, (π r = a ↔ (2 * K + 1) * r.1 < K * M)

def IsExtremalTernaryFreq (K M : ℕ) (f : Fin 3 → ℕ) : Prop :=
  ((2 * K + 1) * f 0 = K * M ∧ 2 * (2 * K + 1) * f 1 = (K + 1) * M ∧
    2 * (2 * K + 1) * f 2 = (K + 1) * M) ∨
  (2 * (2 * K + 1) * f 0 = K * M ∧ 2 * (2 * K + 1) * f 1 = K * M ∧
    (2 * K + 1) * f 2 = (K + 1) * M)

noncomputable def binaryEntropy (x : ℝ) : ℝ :=
  (-x * Real.log x - (1 - x) * Real.log (1 - x)) / Real.log 2

noncomputable def chordGap (a u : ℝ) : ℝ :=
  Real.log (a + u) - (1 - u) * Real.log a - u * Real.log (a + 1)

noncomputable def spechtRedundancy (K : ℕ) : ℝ :=
  ((K : ℝ) * Real.log (1 + 1 / (K : ℝ)) - 1 -
    Real.log ((K : ℝ) * Real.log (1 + 1 / (K : ℝ)))) / Real.log 2

noncomputable def binarySupremum (K : ℕ) : ℝ :=
  1 - binaryEntropy ((K : ℝ) / (2 * (K : ℝ) + 1))

def prefixTreeDepth (b σ : ℕ) : ℕ :=
  (σ - 1) / (b - 1)

noncomputable def prefixEnvelope (b K σ : ℕ) : ℝ :=
  sSup ((fun j : ℕ =>
    chordGap (K : ℝ)
      ((K : ℝ) * (j : ℝ) /
        ((b ^ prefixTreeDepth b σ : ℕ) * ((K : ℝ) + 1) - (j : ℝ))) /
      Real.log 2) '' (Finset.Ico 1 (b ^ prefixTreeDepth b σ) : Set ℕ))

def IsCompletePrefixLengths (b : ℕ) {n : ℕ} (ℓ : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, 1 ≤ ℓ i) ∧ ∑ i : Fin n, ((b : ℝ) ^ ℓ i)⁻¹ = 1

theorem binarySupremum_eq_chordGap (K : ℕ) (hK : 1 ≤ K) :
    binarySupremum K = chordGap (K : ℝ) ((K : ℝ) / (2 * (K : ℝ) + 1)) / Real.log 2 := by sorry

theorem binarySupremum_one :
    binarySupremum 1 = 5 / 3 - Real.log 3 / Real.log 2 := by sorry

theorem exists_boundaryStationary {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (q : Fin σ → ℝ)
    (hv : ValidPeriodSpread b K M σ π) (hq : ValidSource q) :
    ∃ ν : ℕ → ℝ, IsBoundaryStationary b K π q ν := by sorry

theorem boundary_drift_rate_identity {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (q : Fin σ → ℝ)
    (ν : ℕ → ℝ) (hv : ValidPeriodSpread b K M σ π) (hq : ValidSource q)
    (hν : IsBoundaryStationary b K π q ν) :
    Real.log (b : ℝ) / Real.log 2 *
        (∑ y ∈ Finset.Ico (K * M) (b * (K * M)),
          ν y * ∑ s : Fin σ, q s * (boundaryShift b K π s y : ℝ)) =
      sourceEntropy q +
        ∑ y ∈ Finset.Ico (K * M) (b * (K * M)), ν y * boundaryLocalKL π q y := by sorry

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
    0 ≤ ∑ y ∈ Finset.Ico (K * M) (b * (K * M)), ν y * boundaryLocalKL π q y := by sorry

theorem spread_matched_le_specht {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (R : ℝ)
    (hv : ValidPeriodSpread b K M σ π)
    (hR : HasSpreadRedundancy b K π (matchedSource π) R) :
    0 ≤ R ∧ R ≤ spechtRedundancy K := by sorry

theorem rans_redundancy_wellposed (w κ σ : ℕ) (hw : 1 ≤ w) (hσ : 1 ≤ σ) :
    (∀ m : ℕ, ∀ f : Fin σ → ℕ, ValidRansModel w m σ f →
      ∃! R : ℝ, HasRansRedundancy w κ m f R) ∧
    IsLUB (ransRedundancySet w κ σ) (worstCaseRedundancy w κ σ) ∧
    IsLUB (cumRansRedundancySet w κ σ) (cumWorstCaseRedundancy w κ σ) ∧
    0 ≤ worstCaseRedundancy w κ σ ∧
    worstCaseRedundancy w κ σ ≤ cumWorstCaseRedundancy w κ σ ∧
    cumWorstCaseRedundancy w κ σ ≤ spechtRedundancy (2 ^ κ) := by sorry

theorem worstCaseRedundancy_one (w κ : ℕ) (hw : 1 ≤ w) :
    worstCaseRedundancy w κ 1 = 0 := by sorry

theorem binary_wcycle_family_redundancy (w κ m : ℕ) (hw : 1 ≤ w)
    (hm : 2 * (2 ^ w * 2 ^ κ + 1) ≤ 2 ^ m) :
    let K := 2 ^ κ
    let M := 2 ^ m
    let D := 2 ^ w * K + 1
    let f₀ := (2 ^ (w - 1) * K * M + D - 1) / D
    let f : Fin 2 → ℕ := ![f₀, M - f₀]
    ValidRansModel w m 2 f ∧
      HasRansRedundancy w κ m f (1 - binaryEntropy ((f₀ : ℝ) / (M : ℝ))) := by sorry

theorem multiword_binary_cycle_lower_bound (w κ : ℕ) (hw : 1 ≤ w) :
    1 - binaryEntropy
        ((2 ^ (w - 1) : ℝ) * (2 ^ κ : ℝ) / ((2 ^ w : ℝ) * (2 ^ κ : ℝ) + 1)) ≤
      worstCaseRedundancy w κ 2 := by sorry

theorem binary_family_improves_szewczyk_corollary1 (κ : ℕ) (hκ : 1 ≤ κ) :
    let K := 2 ^ κ
    let D := 2 * K + 1
    let f₀ : ℕ → ℕ := fun m => (K * 2 ^ m + D - 1) / D
    f₀ (2 * κ + 2) = 2 ^ (2 * κ + 2) / 2 - (K - 1) ∧
    ∀ m : ℕ, 2 * κ + 3 ≤ m →
      1 - binaryEntropy ((f₀ (2 * κ + 2) : ℝ) / (2 ^ (2 * κ + 2) : ℝ)) <
        1 - binaryEntropy ((f₀ m : ℝ) / (2 ^ m : ℝ)) := by sorry

theorem binary_and_specht_exact_asymptotics :
    Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ 2 * binarySupremum K)
      Filter.atTop (nhds (1 / (8 * Real.log 2))) ∧
    Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ 2 * spechtRedundancy K)
      Filter.atTop (nhds (1 / (8 * Real.log 2))) ∧
    Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ 4 * (spechtRedundancy K - binarySupremum K))
      Filter.atTop (nhds (1 / (72 * Real.log 2))) := by sorry

theorem binary_period_spread_universal_bound {M : ℕ} (K : ℕ) (π : Fin M → Fin 2) (R : ℝ)
    (hv : ValidPeriodSpread 2 K M 2 π)
    (hR : HasSpreadRedundancy 2 K π (matchedSource π) R) :
    R ≤ binarySupremum K ∧ (R = binarySupremum K ↔ IsExtremalBinarySpread K M π) := by sorry

theorem binary_tans_universal_bound {L : ℕ} (π : Fin L → Fin 2) (R : ℝ)
    (hv : ValidPeriodSpread 2 1 L 2 π)
    (hR : HasSpreadRedundancy 2 1 π (matchedSource π) R) :
    R ≤ 5 / 3 - Real.log 3 / Real.log 2 ∧
      (R = 5 / 3 - Real.log 3 / Real.log 2 ↔ IsExtremalBinarySpread 1 L π) := by sorry

theorem binary_radix_two_exact_supremum (κ : ℕ) :
    worstCaseRedundancy 1 κ 2 = binarySupremum (2 ^ κ) ∧
    cumWorstCaseRedundancy 1 κ 2 = binarySupremum (2 ^ κ) ∧
    binarySupremum (2 ^ κ) < spechtRedundancy (2 ^ κ) ∧
    (∀ R ∈ ransRedundancySet 1 κ 2, R < binarySupremum (2 ^ κ)) ∧
    worstCaseRedundancy 1 0 2 = 5 / 3 - Real.log 3 / Real.log 2 := by sorry

theorem prefix_subset_sum_characterization (b σ : ℕ) (hb : 2 ≤ b) (hσ : b ≤ σ) (z : ℝ) :
    (∃ (n : ℕ) (ℓ : Fin n → ℕ) (S : Finset (Fin n)),
      n ≤ σ ∧ IsCompletePrefixLengths b ℓ ∧ S.Nonempty ∧ S ≠ Finset.univ ∧
      z = ∑ i ∈ S, ((b : ℝ) ^ ℓ i)⁻¹) ↔
    ∃ j ∈ Finset.Ico 1 (b ^ prefixTreeDepth b σ),
      z = (j : ℝ) / ((b ^ prefixTreeDepth b σ : ℕ) : ℝ) := by sorry

theorem caterpillar_rans_point_lower_bound (w κ σ j : ℕ) (hw : 1 ≤ w) (hσ : 2 ^ w ≤ σ)
    (hj : j ∈ Finset.Ico 1 ((2 ^ w) ^ prefixTreeDepth (2 ^ w) σ)) :
    chordGap ((2 ^ κ : ℕ) : ℝ)
        (((2 ^ κ : ℕ) : ℝ) * (j : ℝ) /
          ((((2 ^ w) ^ prefixTreeDepth (2 ^ w) σ : ℕ) : ℝ) * (((2 ^ κ : ℕ) : ℝ) + 1) -
            (j : ℝ))) /
        Real.log 2 ≤
      worstCaseRedundancy w κ σ := by sorry

theorem worstCaseRedundancy_exponential_sandwich (w κ σ : ℕ) (hw : 1 ≤ w) (hσ : 2 ^ w ≤ σ) :
    let b := 2 ^ w
    let K := 2 ^ κ
    let t := prefixTreeDepth b σ
    prefixEnvelope b K σ ≤ worstCaseRedundancy w κ σ ∧
    worstCaseRedundancy w κ σ ≤ cumWorstCaseRedundancy w κ σ ∧
    cumWorstCaseRedundancy w κ σ ≤ spechtRedundancy K ∧
    spechtRedundancy K - worstCaseRedundancy w κ σ ≤
      ((K : ℝ) + 1) ^ 2 / (8 * (K : ℝ) ^ 4 * Real.log 2) / (b : ℝ) ^ (2 * t) := by sorry

theorem four_symbol_radix_two_separation :
    Real.log (16 / 11 : ℝ) / Real.log 2 - 5 / 11 ≤ worstCaseRedundancy 1 0 4 ∧
    binarySupremum 1 < Real.log (16 / 11 : ℝ) / Real.log 2 - 5 / 11 ∧
    chordGap 2 (10 / 19) / Real.log 2 ≤ worstCaseRedundancy 1 1 4 ∧
    binarySupremum 2 < chordGap 2 (10 / 19) / Real.log 2 := by sorry

theorem prefixEnvelope_first_jump_radix_two :
    (∀ σ : ℕ, 2 ≤ σ →
      (binarySupremum 1 < prefixEnvelope 2 1 σ ↔ 4 ≤ σ)) ∧
    (∀ σ : ℕ, 4 ≤ σ → binarySupremum 1 < worstCaseRedundancy 1 0 σ) ∧
    (∀ κ : ℕ, 1 ≤ κ → ∀ σ : ℕ, 2 ≤ σ →
      (binarySupremum (2 ^ κ) < prefixEnvelope 2 (2 ^ κ) σ ↔ κ + 3 ≤ σ)) ∧
    (∀ κ : ℕ, 1 ≤ κ → ∀ σ : ℕ, κ + 3 ≤ σ →
      binarySupremum (2 ^ κ) < worstCaseRedundancy 1 κ σ) := by sorry

theorem ternary_rans_universal_bound (K M : ℕ) (f : Fin 3 → ℕ) (π : Fin M → Fin 3) (R : ℝ)
    (hK : 1 ≤ K) (hM : 3 ≤ M) (hfp : ∀ s : Fin 3, 0 < f s) (hfs : ∑ s : Fin 3, f s = M)
    (hc : IsContiguousRansSpread f π) (hR : HasSpreadRedundancy 2 K π (matchedSource π) R) :
    R ≤ binarySupremum K ∧ (R = binarySupremum K ↔ IsExtremalTernaryFreq K M f) := by sorry

theorem ternary_radix_two_exact_supremum (κ : ℕ) :
    worstCaseRedundancy 1 κ 3 = binarySupremum (2 ^ κ) ∧
    cumWorstCaseRedundancy 1 κ 3 = binarySupremum (2 ^ κ) ∧
    binarySupremum (2 ^ κ) < spechtRedundancy (2 ^ κ) ∧
    (∀ R ∈ ransRedundancySet 1 κ 3, R < binarySupremum (2 ^ κ)) ∧
    worstCaseRedundancy 1 0 3 = 5 / 3 - Real.log 3 / Real.log 2 ∧
    worstCaseRedundancy 1 0 3 < worstCaseRedundancy 1 0 4 := by sorry

theorem sub_radix_escape_upper_bound {M σ : ℕ} (b K : ℕ) (π : Fin M → Fin σ) (R : ℝ)
    (hb : 4 ≤ b) (hσ2 : 2 ≤ σ) (hσb : σ < b) (hv : ValidPeriodSpread b K M σ π)
    (hR : HasSpreadRedundancy b K π (matchedSource π) R) :
    R ≤ (1 - 1 / (4096 * (b : ℝ) ^ 2 * (2 * (σ : ℝ) + 1))) * spechtRedundancy K := by sorry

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
        Filter.atTop (nhds 1)) := by sorry

theorem universal_inverse_word_size_bound (w κ σ : ℕ) (hw : 1 ≤ w) (hσ : 1 ≤ σ) :
    worstCaseRedundancy w κ σ ≤
      ((2 ^ κ : ℝ) + 1) ^ 2 * (Real.log (σ : ℝ) / Real.log 2 + spechtRedundancy (2 ^ κ)) /
        ((w : ℝ) * (2 ^ κ : ℝ) ^ 4 * Real.log 2) := by sorry

theorem word_size_lower_bound_one_two (w : ℕ) (hw : 1 ≤ w) :
    1 / (8000 * (w : ℝ)) ≤ worstCaseRedundancy w 0 2 := by sorry

theorem word_size_theta_scaling (κ σ : ℕ) (hσ : 2 ≤ σ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ w : ℕ, 1 ≤ w →
        c₁ / (w : ℝ) ≤ worstCaseRedundancy w κ σ ∧
        worstCaseRedundancy w κ σ ≤ c₂ / (w : ℝ) := by sorry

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
          worstCaseRedundancy w κ σ ≤ c₂ / (w : ℝ)) := by sorry

end Arxiv261205965

end
