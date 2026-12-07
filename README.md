# Arxiv261205965

Lean 4 and Mathlib formalization resolving the bounded-alphabet worst-case redundancy problem for matched streaming range asymmetric numeral systems (streaming rANS) posed by Kamila Szewczyk in *The Worst-Case Redundancy of Streaming Range Asymmetric Numeral Systems* (https://arxiv.org/abs/2612.05965, Section VII, first open question, p. 8).

## Main Results

For output word size `w >= 1` (radix `b = 2^w`), renormalization precision parameter `K = 2^kappa` (`kappa >= 0`), and alphabet size `sigma >= 1`, let `r_b(K; sigma)` (`worstCaseRedundancy w kappa sigma`, `Arxiv261205965.lean#L113`) denote the supremum of matched per-symbol redundancy over all dyadic table sizes `M = 2^m` and valid positive integer frequency vectors `f : Fin sigma -> Nat` summing to `2^m`, let `U(K)` (`spechtRedundancy K`, `Arxiv261205965.lean#L253`) denote the variable-alphabet Specht bound, and let `T(K) = 1 - h_2(K / (2K + 1))` (`binarySupremum K`, `Arxiv261205965.lean#L259`). The module `Arxiv261205965.lean` proves:

- **Boundary-chain duality and well-posedness**: existence of boundary-stationary distributions (`exists_boundaryStationary`, `Arxiv261205965.lean#L879`), drift-rate and finite-block duality (`boundary_drift_rate_identity`, `Arxiv261205965.lean#L962`; `boundary_chain_duality`, `Arxiv261205965.lean#L1035`), the general-radix Specht bound (`spread_matched_le_specht`, `Arxiv261205965.lean#L1286`), well-posedness and monotonicity of `r_b(K; sigma)` (`rans_redundancy_wellposed`, `Arxiv261205965.lean#L1300`), and `r_b(K; 1) = 0` (`worstCaseRedundancy_one`, `Arxiv261205965.lean#L1337`).
- **Exact all-`K` binary and ternary radix-2 collapse and rigidity**: multi-word binary `w`-cycle models, strict improvement over Szewczyk Corollary 1 for all `M >= 8K^2`, and fourth-order asymptotics (`binary_wcycle_family_redundancy`, `Arxiv261205965.lean#L1370`; `binary_family_improves_szewczyk_corollary1`, `Arxiv261205965.lean#L1581`; `binary_and_specht_exact_asymptotics`, `Arxiv261205965.lean#L1636`); exact all-`K` collapse `r_2(K; 2) = r_2(K; 3) = 1 - h_2(K / (2K + 1)) < U(K)` with strict unattainability on dyadic tables, universal binary period-`M` (including tANS) rigidity, and universal ternary contiguous rANS rigidity (`binary_period_spread_universal_bound`, `Arxiv261205965.lean#L2358`; `binary_tans_universal_bound`, `Arxiv261205965.lean#L2522`; `binary_radix_two_exact_supremum`, `Arxiv261205965.lean#L2540`; `ternary_rans_universal_bound`, `Arxiv261205965.lean#L6651`; `ternary_radix_two_exact_supremum`, `Arxiv261205965.lean#L6736`).
- **Prefix-tree caterpillar envelope, exponential sandwich, and first-jump threshold**: complete radix-`b` prefix-tree subset-sum characterization (`prefix_subset_sum_characterization`, `Arxiv261205965.lean#L2713`), caterpillar dyadic lower bounds (`caterpillar_rans_point_lower_bound`, `Arxiv261205965.lean#L3475`), the exponential sandwich `U(K) - r_b(K; sigma) <= ((K + 1)^2 / (8 K^4 ln 2)) * b^(-2 * ((sigma - 1) / (b - 1)))` for all `sigma >= b` (`worstCaseRedundancy_exponential_sandwich`, `Arxiv261205965.lean#L3660`), strict four-symbol separation `r_2(1; 3) < r_2(1; 4)` and `r_2(2; 3) < r_2(2; 4)` (`four_symbol_radix_two_separation`, `Arxiv261205965.lean#L3744`), and the exact radix-2 first-jump threshold `sigma_*(1) = 4`, `sigma_*(2^kappa) = kappa + 3` for `kappa >= 1` (`prefixEnvelope_first_jump_radix_two`, `Arxiv261205965.lean#L3911`).
- **All-radix asymptotic phase transition and `Theta(1/w)` word-size law**: uniform sub-radix escape (`sub_radix_escape_upper_bound`, `Arxiv261205965.lean#L6911`), the sharp phase transition `lim_{kappa -> infty} r_{2^w}(2^kappa; sigma) / U(2^kappa) = 1 <-> sigma >= 2^w` for all `w >= 1` and `sigma >= 2` (`bounded_alphabet_phase_transition`, `Arxiv261205965.lean#L7087`), the universal inverse-word-size upper bound (`universal_inverse_word_size_bound`, `Arxiv261205965.lean#L7170`), the explicit all-`w` lower bound `r_{2^w}(1; 2) >= 1 / (8000 w)` and two-sided `Theta_{K,sigma}(1/w)` word-size scaling (`word_size_lower_bound_one_two`, `Arxiv261205965.lean#L7496`; `word_size_theta_scaling`, `Arxiv261205965.lean#L7646`), and the combined resolution theorem (`szewczyk_bounded_alphabet_rans_resolution`, `Arxiv261205965.lean#L7801`).

## Scope

All proofs depend solely on `propext`, `Classical.choice`, and `Quot.sound` and use only `Mathlib.Analysis.SpecialFunctions.Log.Basic` and `Mathlib.Analysis.SpecialFunctions.Log.Deriv`. Closed-form evaluation of `r_2(K; sigma)` for fixed `sigma >= 4` (where the caterpillar envelope provides an explicit lower bound and the exponential sandwich matches `U(K)` to within `O(4^(-sigma))`), sharp leading constants in the `Theta_{K,sigma}(1/w)` word-size law, and worst-case redundancy under mismatched source distributions remain open.

## Repository Layout

- `Arxiv261205965.lean` -- self-contained definitions and proofs (`39` public definitions and `28` exported theorems; `0` `sorry`, `0` custom axioms).
- `Challenge.lean` -- public definitions and theorem statements with `sorry` placeholders for independent kernel checking.
- `Solution.lean` -- wrapper module importing `Arxiv261205965` for comparator verification.
- `comparator.json` -- `leanprover/comparator` configuration across all `28` exported theorems.
- `formalization.yaml` -- Palomar schema `v0.4` metadata and line-level alignment.
- `paper/arxiv_2612_05965.tex` and `paper/arxiv_2612_05965.pdf` -- companion exposition.

## Build and Verification

Using the pinned Lean toolchain (`leanprover/lean4:v4.35.0-rc2` from `lean-toolchain`):

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
./scripts/verify-comparator.sh
```

## License

Licensed under Apache-2.0 (`LICENSE`).

## Registry

Prepared for submission via https://submit.palomar-registry.org/.
