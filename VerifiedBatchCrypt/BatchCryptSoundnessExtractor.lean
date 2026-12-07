/-!
BatchCrypt (Zhang, Li, Xia, Wang, Yan & Liu, USENIX ATC 2020):
two critical packing counterexamples.

With zero guard bits, one slot overflow wraps the overflowing slot and
poisons its neighbor. Raw two's-complement encodings of a cancelling pair
inject a phantom carry even when the true sum is zero. Two guard bits
restore exact unpacking on the same numeric example, and the bandwidth
cost of unpacking ten million Paillier ciphertexts is recorded exactly.
-/

namespace VerifiedBatchCrypt.BatchCryptSoundnessExtractor

/-- One overflow in slot 0 wraps that slot and increments the innocent neighbor. -/
theorem zero_guard_bits_causes_slot0_overflow_to_corrupt_both_slot0_and_innocent_slot1 :
    ((200 + 256 * 10) + (150 + 256 * 20)) % 256 = 94 ∧ 94 ≠ 350 ∧
      (((200 + 256 * 10) + (150 + 256 * 20)) / 256) = 31 ∧ 31 ≠ 30 := by
  decide

/-- Two guard bits (`W = 2^(8+2) = 1024`) recover both true slot sums. -/
theorem adding_just_2_guard_bits_stride_1024_recovers_exact_350_and_30 :
    ((200 + 1024 * 10) + (150 + 1024 * 20)) % 1024 = 350 ∧
      ((200 + 1024 * 10) + (150 + 1024 * 20)) / 1024 = 30 := by
  decide

/-- Encoding `(-1) + (+1)` as `255 + 1` still carries `+1` into slot 1. -/
theorem raw_twos_complement_neg1_plus_pos1_bleeds_phantom_carry_into_slot1 :
    ((255 + 256 * 5) + (1 + 256 * 5)) / 256 = 11 ∧ 11 ≠ 10 := by
  decide

/-- Ten million unpacked 512-byte Paillier ciphertexts occupy 5.12 GB. -/
theorem unpacked_10m_paillier_ciphertexts_consume_5_12_gigabytes_per_worker_per_epoch :
    10000000 * 512 = 5120000000 := by
  decide

end VerifiedBatchCrypt.BatchCryptSoundnessExtractor
