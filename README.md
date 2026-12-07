# Verified BatchCrypt Packed Paillier Cross-Silo Federated Learning in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-batchcrypt/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-batchcrypt/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *BatchCrypt: Efficient Homomorphic Encryption for Cross-Silo Federated Learning* by Chengliang Zhang, Suyi Li, Junzhe Xia, Wei Wang, Feng Yan, and Yang Liu (2020 USENIX Annual Technical Conference — USENIX ATC 2020, pp. 493–506), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **BatchCrypt** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Zero-Carry-Bleed Multi-Slot Homomorphic Addition (`GuardPaddedSlotPacking.lean`)**: Proves that when `K` silos each pack non-negative slot values `u_j^{(k)} < 2^r` separated by stride `W = 2^{r + g}` where `K · (2^r - 1) < W`, the packed integer sum satisfies `∑_{k < K} (u_0^{(k)} + W · u_1^{(k)}) = (∑_k u_0^{(k)}) + W · (∑_k u_1^{(k)})` with `(∑_k u_0^{(k)}) % W = ∑_k u_0^{(k)}` and `(∑_k u_0^{(k)}) / W = 0` (**`0` cross-slot carry corruption**!).
- **Exact Offset-Binary Signed Gradient Recovery (`SignedOffsetQuantizeUnpack.lean`)**: Proves shifting signed gradients `g_k ∈ [-Q, Q]` to `u_k = g_k + Q ≥ 0` keeps every packed slot strictly non-negative (`eliminating two's-complement sign-extension carries!`) and recovers exact `∑_{k < K} g_k = (∑_{k < K} u_k) - K · Q` upon unpacking.
- **`85×–102×` Paillier Exponentiation & Bandwidth Collapse (`BatchPackingSpeedupRatio.lean`)**: Proves packing `B = 85` (`24`-bit padded) or `102` (`20`-bit padded) gradients into `2048`-bit Paillier shrinks ciphertext expansion from `128×` (`4096 bits / 32 bits`) down to **`1.25×` (`4096 bits / (102 × 32 bits)`)**!
- **Zero-Guard-Bit Neighbor-Slot Carry Corruption & Un-Offset Negative Sign-Bleed Counterexamples (`BatchCryptSoundnessExtractor.lean`)**: Machine-checks how omitting the `⌈log_2 K⌉` guard bits corrupts both the overflowing lower gradient AND the innocent higher gradient simultaneously!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| BatchCrypt's USENIX ATC'20 core arithmetic breakthrough (`cutting Paillier encryption CPU overhead by 23×–93× and traffic by 66×–101× in cross-silo Federated Learning!`!): packing `B` quantized `r`-bit gradients `(g_0, ..., g_{B-1})` into ONE single `2048`-bit Paillier plaintext integer `P = ∑_{j < B} u_j · 2^{j · (r + pad)}` with **`pad = ⌈log_2 K⌉ + 1` zero guard bits** separating adjacent slots so summing `K` ciphertexts homomorphically (`∏_{k=1}^K Enc(P^{(k)}) = Enc(∑_{k=1}^K P^{(k)})`) NEVER spills carry/borrow bits into neighbor gradient slots! | `homomorphic_addition_of_packed_plaintexts_sums_slots_componentwise`, `k_silo_packed_sum_homomorphism`, `guard_bound_sum0_lt_W_guarantees_exact_zero_bleed_unpacking_of_both_slots`, `log2_K_guard_bits_suffice_for_K_silos_of_r_bit_values`, `six_guard_bits_bound_sixtyfour_silos_of_sixteen_bit_slots`, `three_slot_hierarchical_unpacking_exactness` | [`GuardPaddedSlotPacking.lean`](VerifiedBatchCrypt/GuardPaddedSlotPacking.lean) |
| Why naive signed two's-complement packing (`representing -1 as 2^r - 1`) leaks a `+1` carry into slot `j + 1` whenever negative and positive numbers mix: BatchCrypt shifts each signed gradient `g ∈ [-Q, Q]` into **non-negative offset-binary `u = g + Q ∈ [0, 2 Q]`** before packing, and subtracts `K · Q` from slot `j` after unpacking! | `offset_shift_maps_signed_interval_into_strictly_nonnegative_2Q_slot`, `subtracting_K_times_Q_after_unpacking_recovers_exact_signed_gradient_sum`, `sum_of_K_shifted_slots_bounded_by_2KQ_inside_guard_window`, `symmetric_clipping_clamp_idempotent_inside_daciq_threshold`, `opposite_signed_gradients_sum_without_wraparound_in_offset_encoding` | [`SignedOffsetQuantizeUnpack.lean`](VerifiedBatchCrypt/SignedOffsetQuantizeUnpack.lean) |
| Exact slot-packing capacity & ciphertext-expansion collapse: `2048`-bit Paillier (`4096`-bit ciphertext) packs `B = ⌊2048 / (16 + 8)⌋ = 85` (`or `B = 102` at `12 + 8` bits!) gradients per modular exponentiation (`reducing `10,000,000` ResNet Paillier encryptions down to `98,039` encryptions — `102×` speedup`!) | `concrete_16bit_grad_plus_8bit_guard_packs_85_gradients_per_paillier_ciphertext`, `concrete_12bit_daciq_grad_plus_8bit_guard_packs_102_gradients_per_ciphertext`, `network_expansion_collapses_from_128x_unpacked_down_to_under_1_3x_packed`, `resnet_10m_parameters_requires_only_98040_ciphertexts_instead_of_10m`, `ceiling_batch_count_covers_all_D_model_weights` | [`BatchPackingSpeedupRatio.lean`](VerifiedBatchCrypt/BatchPackingSpeedupRatio.lean) |
| TWO critical USENIX ATC'20 counterexamples: (1) **Zero-Guard-Bit Carry-Bleed Corruption (`Packing Two Adjacent `8`-Bit Slots `u_0 + 256 · u_1` With `0` Guard Bits Overflows `u_0^{(1)} + u_0^{(2)} = 200 + 150 = 350 = 94 + 1 · 256`, Corrupting Slot `0` From `350 → 94` AND Injecting a Phantom `+1` Into Neighboring Gradient Slot `1`!!`)**, and (2) **Un-Shifted Signed Two's-Complement Borrow/Carry Bleed Across Adjacent Packed Slots**! | `zero_guard_bits_causes_slot0_overflow_to_corrupt_both_slot0_and_innocent_slot1`, `adding_just_2_guard_bits_stride_1024_recovers_exact_350_and_30`, `raw_twos_complement_neg1_plus_pos1_bleeds_phantom_carry_into_slot1`, `unpacked_10m_paillier_ciphertexts_consume_5_12_gigabytes_per_worker_per_epoch` | [`BatchCryptSoundnessExtractor.lean`](VerifiedBatchCrypt/BatchCryptSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Naive Two's-Complement Packing Corrupts Adjacent Gradients Even When the True Signed Sum Is `0`! ([`SignedOffsetQuantizeUnpack.lean`](VerifiedBatchCrypt/SignedOffsetQuantizeUnpack.lean) & [`BatchCryptSoundnessExtractor.lean`](VerifiedBatchCrypt/BatchCryptSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Suppose Silo 1 has gradient `g_0 = -1` and Silo 2 has gradient `g_0 = +1` (`true sum = 0`, zero magnitude overflow!). If you encode `-1` in `8`-bit two's complement as `255` and `+1` as `1` inside `P = slot_0 + 2^8 · slot_1`, what happens when Paillier adds `Enc(P_1) · Enc(P_2)`?
   - **Our Solution**: `255 + 1 = 256 = 0 + 1 · 2^8`! Even though the true sum `(-1) + (+1) = 0` didn't overflow at all, the unsigned wraparound carry **`+1 · 2^8` bleeds directly into `slot_1`**, corrupting gradient `1` (`and cascading across slots 2, 3, ...`)! BatchCrypt's **unsigned offset shift `u = g + Q ≥ 0`** (paired with `⌈log_2 K⌉` guard bits so `0 ≤ ∑_{k=1}^K u_k ≤ 2 K Q < 2^{r + pad}`) prevents **both** wraparound carries and negative borrows 100% deterministically!
2. **Why Paillier Ciphertext Expansion Drops From `128×` to `1.25×` With BatchCrypt ([`BatchPackingSpeedupRatio.lean`](VerifiedBatchCrypt/BatchPackingSpeedupRatio.lean))**:
   - **Open Problem During Verification**: Encrypting each `32`-bit float individually in `2048`-bit Paillier produces a `4096`-bit ciphertext (`128×` network blowup, stalling WAN cross-silo FL).
   - **Our Solution**: Filling ~`2040` of the `2048` plaintext bits with `102` quantized+guarded gradients utilizes `99.6%` of Paillier's plaintext capacity!

## Scope

This repository mechanizes BatchCrypt's guard-padded multi-slot Paillier packing (`(S_0 + W S_1) % W = S_0` and `(S_0 + W S_1) / W = S_1` when `S_0 < W`), offset-binary signed sum recovery, `102×` ciphertext-count compression, and carry-bleed counterexamples.

## Axiom Audit

[`VerifiedBatchCrypt/Audit/Axioms.lean`](VerifiedBatchCrypt/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedBatchCrypt/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_batchcrypt,
  author       = {Xu, Hao},
  title        = {{Verified BatchCrypt}: A {Lean~4} Formalization of Guard-Padded Two's-Complement Multi-Gradient Packing Into Single 2048-Bit Paillier Plaintexts, Analytical dACIQ Clipping Thresholds, Overflow-Free Cross-Slot Homomorphic Summation Across K Silos, and Guard-Bit Under-Allocation Carry-Bleed Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-batchcrypt}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *BatchCrypt: Efficient Homomorphic Encryption for Cross-Silo Federated Learning* by Chengliang Zhang, Suyi Li, Junzhe Xia, Wei Wang, Feng Yan, and Yang Liu (2020 USENIX Annual Technical Conference — USENIX ATC 2020, pp. 493–506). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
