/-!
BatchCrypt (Zhang, Li, Xia, Wang, Yan & Liu, USENIX ATC 2020):
Paillier ciphertext-count and network-bandwidth collapse on a 2048-bit modulus.

A ciphertext is `2 * 2048 = 4096` bits. Slot width is gradient bits plus guard bits,
and one plaintext holds `slotsPerCt` gradients.
-/

namespace VerifiedBatchCrypt.BatchPackingSpeedupRatio

/-- Bit length of the Paillier modulus `N`. -/
def N_bits : Nat := 2048

/-- Gradients packed into one plaintext of bit length `N_bits`. -/
def slotsPerCt (slotBits : Nat) : Nat := N_bits / slotBits

/-- Sixteen-bit gradients plus an eight-bit guard: `2048 / 24 = 85` slots. -/
theorem concrete_16bit_grad_plus_8bit_guard_packs_85_gradients_per_paillier_ciphertext :
    slotsPerCt (16 + 8) = 85 := by
  decide

/-- Twelve-bit DACIQ gradients plus an eight-bit guard: `2048 / 20 = 102` slots. -/
theorem concrete_12bit_daciq_grad_plus_8bit_guard_packs_102_gradients_per_ciphertext :
    slotsPerCt (12 + 8) = 102 := by
  decide

/-- Unpacked expansion is `4096 / 32 = 128`. Packed `102` floats use `3264` payload bits,
so `4096 / 3264 < 13 / 10`. -/
theorem network_expansion_collapses_from_128x_unpacked_down_to_under_1_3x_packed :
    (2 * N_bits) / 32 = 128 ∧ (2 * N_bits) * 10 < 13 * (102 * 32) := by
  decide

/-- A 10M-parameter model needs `ceil(10000000 / 102) = 98040` ciphertexts, under 1% of 10M. -/
theorem resnet_10m_parameters_requires_only_98040_ciphertexts_instead_of_10m :
    (10000000 + 101) / 102 = 98040 ∧ 98040 * 100 < 10000000 := by
  decide

/-- Ceiling batches of width `B` cover every one of `D` weights. -/
theorem ceiling_batch_count_covers_all_D_model_weights (D B : Nat) (hB : 0 < B) :
    D ≤ ((D + B - 1) / B) * B := by
  have h := Nat.div_add_mod (D + B - 1) B
  rw [Nat.mul_comm] at h
  have hm := Nat.mod_lt (D + B - 1) hB
  omega

end VerifiedBatchCrypt.BatchPackingSpeedupRatio
