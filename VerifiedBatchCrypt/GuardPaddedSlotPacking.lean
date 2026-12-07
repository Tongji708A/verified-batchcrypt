import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
BatchCrypt (Zhang, Li, Xia, Wang, Yan & Liu, USENIX ATC 2020):
guard-padded multi-gradient Paillier slot packing.

Quantized non-negative offset gradients sit in adjacent slots of one plaintext,
separated by stride `W = 2^(r + guardBits)`. The guard is chosen so each slot's
sum across `K` silos stays strictly below `W`, and unpacking then has no
cross-slot carry.
-/

namespace VerifiedBatchCrypt.GuardPaddedSlotPacking

/-- Pack two non-negative slot values into one integer with stride `W`. -/
def pack2 (W u0 u1 : ℕ) : ℕ := u0 + W * u1

/-- Adding packed plaintexts adds every gradient slot in parallel. -/
theorem homomorphic_addition_of_packed_plaintexts_sums_slots_componentwise
    (W a0 a1 b0 b1 : ℕ) :
    pack2 W a0 a1 + pack2 W b0 b1 = pack2 W (a0 + b0) (a1 + b1) := by
  unfold pack2
  ring

/-- A sum of packed plaintexts is the packing of the slot-wise sums. -/
theorem k_silo_packed_sum_homomorphism (u0 u1 : ℕ → ℕ) (W K : ℕ) :
    ∑ k ∈ Finset.range K, pack2 W (u0 k) (u1 k) =
      pack2 W (∑ k ∈ Finset.range K, u0 k) (∑ k ∈ Finset.range K, u1 k) := by
  unfold pack2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- If the low slot is strictly below the stride, both slots unpack with no carry. -/
theorem guard_bound_sum0_lt_W_guarantees_exact_zero_bleed_unpacking_of_both_slots
    {W S0 S1 : ℕ} (hS0 : S0 < W) :
    (pack2 W S0 S1) % W = S0 ∧ (pack2 W S0 S1) / W = S1 := by
  unfold pack2
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hS0]
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_zero_iff.mpr (Or.inr hS0), zero_add]

/-- Each `r`-bit summand contributes at most `2^r - 1`, so `K` silos sum to at most `K * (2^r - 1)`. -/
theorem log2_K_guard_bits_suffice_for_K_silos_of_r_bit_values
    (u0 : ℕ → ℕ) (K twoPowR : ℕ)
    (h : ∀ k ∈ Finset.range K, u0 k < twoPowR) :
    ∑ k ∈ Finset.range K, u0 k ≤ K * (twoPowR - 1) := by
  have hle : ∀ k ∈ Finset.range K, u0 k ≤ twoPowR - 1 := by
    intro k hk
    exact Nat.le_sub_one_of_lt (h k hk)
  calc
    ∑ k ∈ Finset.range K, u0 k ≤ ∑ k ∈ Finset.range K, (twoPowR - 1) :=
      Finset.sum_le_sum hle
    _ = K * (twoPowR - 1) := by
      rw [Finset.sum_const, Finset.card_range]
      rfl

/-- Sixty-four 16-bit slots stay strictly below a 22-bit stride: six guard bits suffice. -/
theorem six_guard_bits_bound_sixtyfour_silos_of_sixteen_bit_slots :
    64 * (2 ^ 16 - 1) < 2 ^ (16 + 6) := by
  decide

/-- Three slots unpack exactly when the two low slots each lie strictly below `W`. -/
theorem three_slot_hierarchical_unpacking_exactness
    (W S0 S1 S2 : ℕ) (h0 : S0 < W) (h1 : S1 < W) :
    let P := S0 + W * (S1 + W * S2)
    P % W = S0 ∧ (P / W) % W = S1 ∧ (P / W) / W = S2 := by
  let P := S0 + W * (S1 + W * S2)
  show P % W = S0 ∧ (P / W) % W = S1 ∧ (P / W) / W = S2
  have hLow :=
    guard_bound_sum0_lt_W_guarantees_exact_zero_bleed_unpacking_of_both_slots
      (W := W) (S0 := S0) (S1 := S1 + W * S2) h0
  have hHigh :=
    guard_bound_sum0_lt_W_guarantees_exact_zero_bleed_unpacking_of_both_slots
      (W := W) (S0 := S1) (S1 := S2) h1
  simp only [pack2] at hLow hHigh
  rcases hLow with ⟨hMod0, hDiv0⟩
  rcases hHigh with ⟨hMod1, hDiv1⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [P] using hMod0
  · have hDivP : P / W = S1 + W * S2 := by simpa [P] using hDiv0
    rw [hDivP, hMod1]
  · have hDivP : P / W = S1 + W * S2 := by simpa [P] using hDiv0
    rw [hDivP, hDiv1]

end VerifiedBatchCrypt.GuardPaddedSlotPacking
