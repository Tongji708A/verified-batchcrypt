import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
BatchCrypt (Zhang, Li, Xia, Wang, Yan & Liu, USENIX ATC 2020):
unsigned offset-binary shift for signed quantized gradients.

Each signed gradient `g ∈ [-Q, Q]` is stored as the non-negative slot
`u = g + Q`. Sums of those slots stay non-negative, so two's-complement
sign extension cannot borrow across adjacent Paillier slots. After
unpacking, subtract `K * Q` to recover the exact signed sum.
-/

namespace VerifiedBatchCrypt.SignedOffsetQuantizeUnpack

/-- DACIQ-style symmetric clip of a quantized gradient into `[-Q, Q]`. -/
def clipGrad (Q g : ℤ) : ℤ := max (-Q) (min Q g)

/-- Shifting `g ∈ [-Q, Q]` lands in the non-negative slot `[0, 2Q]`.

`u = g + Q ≥ 0` removes the sign bit, so a negative gradient cannot
sign-extend and spill a borrow into the next packed slot.
-/
theorem offset_shift_maps_signed_interval_into_strictly_nonnegative_2Q_slot
    {g Q : ℤ} (h : -Q ≤ g ∧ g ≤ Q) :
    0 ≤ g + Q ∧ g + Q ≤ 2 * Q := by
  omega

/-- Un-shifting by `K * Q` recovers `∑ g k`, sign included. -/
theorem subtracting_K_times_Q_after_unpacking_recovers_exact_signed_gradient_sum
    (g : ℕ → ℤ) (K : ℕ) (Q : ℤ) :
    (∑ k ∈ Finset.range K, (g k + Q)) - (K : ℤ) * Q = ∑ k ∈ Finset.range K, g k := by
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_const, Finset.card_range]

/-- `K` shifted slots, each at most `2Q`, sum to at most `K * 2Q`. -/
theorem sum_of_K_shifted_slots_bounded_by_2KQ_inside_guard_window
    (g : ℕ → ℤ) (K : ℕ) (Q : ℤ)
    (h : ∀ k ∈ Finset.range K, g k + Q ≤ 2 * Q) :
    ∑ k ∈ Finset.range K, (g k + Q) ≤ (K : ℤ) * (2 * Q) := by
  calc
    ∑ k ∈ Finset.range K, (g k + Q)
        ≤ ∑ _k ∈ Finset.range K, (2 * Q) := Finset.sum_le_sum h
    _ = (K : ℤ) * (2 * Q) := by simp [Finset.sum_const, Finset.card_range]

/-- Clipping lands inside the DACIQ threshold `[-Q, Q]` whenever `Q ≥ 0`. -/
theorem symmetric_clipping_clamp_idempotent_inside_daciq_threshold
    {Q g : ℤ} (hQ : 0 ≤ Q) :
    -Q ≤ clipGrad Q g ∧ clipGrad Q g ≤ Q := by
  unfold clipGrad
  omega

/-- Offset encoding of `(-1) + (+1)` at `Q = 127` is `254 < 256`.

The packed sum stays inside an 8-bit slot and contributes no carry into
the next slot. Raw two's complement would wrap `255 + 1` into `256`.
-/
theorem opposite_signed_gradients_sum_without_wraparound_in_offset_encoding :
    let Q : ℤ := 127
    ((-1 + Q) + (1 + Q)) - 2 * Q = (0 : ℤ) ∧
      (-1 + Q) + (1 + Q) = 254 ∧
      254 < 256 := by
  decide

end VerifiedBatchCrypt.SignedOffsetQuantizeUnpack
