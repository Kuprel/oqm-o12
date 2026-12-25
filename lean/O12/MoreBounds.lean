module

public import O12.Overlap

/-!
# Upper bounds for the mean `G` of the witness, by tangent lines of `x⁶⁴`

`G x < U` is the polynomial inequality
`P x = (U - 8/15) x⁶⁴ + (U - 2/3) x² + (U - 1) x + U > 0`. For `8/15 ≤ U ≤ 2/3`:

* on `[0, a]` the term in `x⁶⁴` is nonnegative and the rest decreases (`G_lt_low`);
* on a piece `[l, r]`, `x⁶⁴` lies above its tangent line at `x₀` (Bernoulli's inequality,
  `pow64_tangent`), which turns `P` into a concave quadratic `Qf U x₀`, positive on `[l, r]` as soon
  as it is positive at both ends (`G_lt_piece`).

The pieces and tangent points were found by an exact rational computation; here `norm_num` checks
the values at the ends. The results are `G_lt_A` (`G < 0.55039` on `[0, 1]`), `G_lt_left` and
`G_lt_right` (`G < U2 = 0.5503487701` outside `[0.992434, 0.992729]`), with `U2 < G (0.99257)`
(`G_xc`) and `0.550343 < G (127/128)` (`G_127`).
-/

open Set

@[expose] public noncomputable section

namespace O12.More

open O12.Witness

/-- Bernoulli's inequality: `x⁶⁴` lies above its tangent line at `x₀ > 0`. -/
theorem pow64_tangent {x₀ x : ℝ} (h0 : 0 < x₀) (hx : 0 ≤ x) :
    x₀ ^ 64 + 64 * x₀ ^ 63 * (x - x₀) ≤ x ^ 64 := by
  have ha : -2 ≤ x / x₀ - 1 := by
    have : 0 ≤ x / x₀ := div_nonneg hx h0.le
    linarith
  have h := one_add_mul_le_pow ha 64
  rw [add_sub_cancel, div_pow] at h
  have hp : 0 < x₀ ^ 64 := pow_pos h0 64
  calc x₀ ^ 64 + 64 * x₀ ^ 63 * (x - x₀) = x₀ ^ 64 * (1 + ((64 : ℕ) : ℝ) * (x / x₀ - 1)) := by
        field_simp
        push_cast
        ring
    _ ≤ x₀ ^ 64 * (x ^ 64 / x₀ ^ 64) := mul_le_mul_of_nonneg_left h hp.le
    _ = x ^ 64 := by field_simp

/-- `G x < U` on `[0, a]` if the quadratic part of the polynomial is positive at `a`. -/
theorem G_lt_low {U a x : ℝ} (hU1 : 8 / 15 ≤ U) (hU2 : U ≤ 2 / 3) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hQ : 0 < (U - 2 / 3) * a ^ 2 + (U - 1) * a + U) : G x < U := by
  rw [G, div_lt_iff₀ (by positivity)]
  have h1 : 0 ≤ (U - 8 / 15) * x ^ 64 := mul_nonneg (by linarith) (by positivity)
  have h2 : (U - 2 / 3) * a ^ 2 ≤ (U - 2 / 3) * x ^ 2 :=
    mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxa 2) (by linarith)
  have h3 : (U - 1) * a ≤ (U - 1) * x := mul_le_mul_of_nonpos_left hxa (by linarith)
  have key : U * (1 + x + x ^ 2 + x ^ 64) - (x + 2 / 3 * x ^ 2 + 8 / 15 * x ^ 64) =
      (U - 8 / 15) * x ^ 64 + (U - 2 / 3) * x ^ 2 + (U - 1) * x + U := by ring
  linarith

/-- The polynomial `P` with `x⁶⁴` replaced by its tangent line at `x₀`. -/
def Qf (U x₀ x : ℝ) : ℝ :=
  (U - 8 / 15) * (x₀ ^ 64 + 64 * x₀ ^ 63 * (x - x₀)) + (U - 2 / 3) * x ^ 2 + (U - 1) * x + U

/-- `G x < U` on a piece `[l, r]` if `Qf U x₀` is positive at both ends. -/
theorem G_lt_piece {U x₀ l r x : ℝ} (hU1 : 8 / 15 ≤ U) (hU2 : U ≤ 2 / 3) (h0 : 0 < x₀)
    (hl : 0 ≤ l) (hQl : 0 < Qf U x₀ l) (hQr : 0 < Qf U x₀ r) (hx : x ∈ Icc l r) : G x < U := by
  obtain ⟨hlx, hxr⟩ := hx
  have hx0 : 0 ≤ x := hl.trans hlx
  have hQx : 0 < Qf U x₀ x := by
    rcases eq_or_lt_of_le (hlx.trans hxr) with hlr | hlr
    · rw [le_antisymm (hlr ▸ hxr) hlx]
      exact hQl
    have hid : (r - l) * Qf U x₀ x = (r - x) * Qf U x₀ l + (x - l) * Qf U x₀ r +
        -(U - 2 / 3) * (x - l) * (r - x) * (r - l) := by
      unfold Qf
      ring
    have hm : 0 < min (Qf U x₀ l) (Qf U x₀ r) := lt_min hQl hQr
    have e1 : (r - x) * min (Qf U x₀ l) (Qf U x₀ r) ≤ (r - x) * Qf U x₀ l :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have e2 : (x - l) * min (Qf U x₀ l) (Qf U x₀ r) ≤ (x - l) * Qf U x₀ r :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have e3 : 0 < (r - l) * min (Qf U x₀ l) (Qf U x₀ r) := mul_pos (by linarith) hm
    have e4 : 0 ≤ -(U - 2 / 3) * (x - l) * (r - x) * (r - l) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
    have e5 : (r - l) * 0 < (r - l) * Qf U x₀ x := by
      rw [mul_zero, hid]
      nlinarith
    exact lt_of_mul_lt_mul_left e5 (by linarith)
  rw [G, div_lt_iff₀ (by positivity)]
  have key : U * (1 + x + x ^ 2 + x ^ 64) - (x + 2 / 3 * x ^ 2 + 8 / 15 * x ^ 64) =
      Qf U x₀ x + (U - 8 / 15) * (x ^ 64 - (x₀ ^ 64 + 64 * x₀ ^ 63 * (x - x₀))) := by
    unfold Qf
    ring
  have h6 : 0 ≤ (U - 8 / 15) * (x ^ 64 - (x₀ ^ 64 + 64 * x₀ ^ 63 * (x - x₀))) :=
    mul_nonneg (by linarith) (by linarith [pow64_tangent h0 hx0])
  linarith

/-! ### The numerical instances -/

/-- `G < 0.55039` on `[0, 1]`. -/
theorem G_lt_A {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : G x < 55039 / 100000 := by
  rcases le_or_gt x (39 / 40) with h | h
  · exact G_lt_low (by norm_num) (by norm_num) h0 h (by norm_num)
  rcases le_or_gt x (9881 / 10000) with h' | h'
  · exact G_lt_piece (x₀ := 1227 / 1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Qf]) (by norm_num [Qf]) ⟨h.le, h'⟩
  rcases le_or_gt x (624 / 625) with h'' | h''
  · exact G_lt_piece (x₀ := 2483 / 2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Qf]) (by norm_num [Qf]) ⟨h'.le, h''⟩
  · exact G_lt_piece (x₀ := 1249 / 1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Qf]) (by norm_num [Qf]) ⟨h''.le, h1⟩

/-- A lower bound for the maximum of `G`. -/
def U2 : ℝ := 5503487701 / 10 ^ 10

/-- `G < U2` on `[0, 0.992434]`. -/
theorem G_lt_left {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 496217 / 500000) : G x < U2 := by
  rcases le_or_gt x (39 / 40) with h | h
  · exact G_lt_low (by norm_num [U2]) (by norm_num [U2]) h0 h (by norm_num [U2])
  rcases le_or_gt x (987579 / 1000000) with h2 | h2
  · exact G_lt_piece (x₀ := 98129 / 100000) (by norm_num [U2]) (by norm_num [U2]) (by norm_num)
      (by norm_num) (by norm_num [Qf, U2]) (by norm_num [Qf, U2]) ⟨h.le, h2⟩
  rcases le_or_gt x (15484 / 15625) with h3 | h3
  · exact G_lt_piece (x₀ := 494639 / 500000) (by norm_num [U2]) (by norm_num [U2]) (by norm_num)
      (by norm_num) (by norm_num [Qf, U2]) (by norm_num [Qf, U2]) ⟨h2.le, h3⟩
  rcases le_or_gt x (992043 / 1000000) with h4 | h4
  · exact G_lt_piece (x₀ := 99151 / 100000) (by norm_num [U2]) (by norm_num [U2]) (by norm_num)
      (by norm_num) (by norm_num [Qf, U2]) (by norm_num [Qf, U2]) ⟨h3.le, h4⟩
  rcases le_or_gt x (124049 / 125000) with h5 | h5
  · exact G_lt_piece (x₀ := 496109 / 500000) (by norm_num [U2]) (by norm_num [U2]) (by norm_num)
      (by norm_num) (by norm_num [Qf, U2]) (by norm_num [Qf, U2]) ⟨h4.le, h5⟩
  · exact G_lt_piece (x₀ := 992413 / 1000000) (by norm_num [U2]) (by norm_num [U2]) (by norm_num)
      (by norm_num) (by norm_num [Qf, U2]) (by norm_num [Qf, U2]) ⟨h5.le, h1⟩

/-- `G < U2` on `[0.992729, 1]`. -/
theorem G_lt_right {x : ℝ} (h0 : 992729 / 1000000 ≤ x) (h1 : x ≤ 1) : G x < U2 := by
  rcases le_or_gt x (248263 / 250000) with h2 | h2
  · exact G_lt_piece (x₀ := 99289 / 100000) (by norm_num [U2]) (by norm_num [U2]) (by norm_num)
      (by norm_num) (by norm_num [Qf, U2]) (by norm_num [Qf, U2]) ⟨h0, h2⟩
  rcases le_or_gt x (497001 / 500000) with h3 | h3
  · exact G_lt_piece (x₀ := 993527 / 1000000) (by norm_num [U2]) (by norm_num [U2]) (by norm_num)
      (by norm_num) (by norm_num [Qf, U2]) (by norm_num [Qf, U2]) ⟨h2.le, h3⟩
  rcases le_or_gt x (31147 / 31250) with h4 | h4
  · exact G_lt_piece (x₀ := 995353 / 1000000) (by norm_num [U2]) (by norm_num [U2]) (by norm_num)
      (by norm_num) (by norm_num [Qf, U2]) (by norm_num [Qf, U2]) ⟨h3.le, h4⟩
  · exact G_lt_piece (x₀ := 62397 / 62500) (by norm_num [U2]) (by norm_num [U2]) (by norm_num)
      (by norm_num) (by norm_num [Qf, U2]) (by norm_num [Qf, U2]) ⟨h4.le, h1⟩

theorem G_xc : U2 < G (99257 / 100000) := by
  norm_num [G, U2]

theorem G_127 : 550343 / 1000000 < G (127 / 128) := by
  norm_num [G]

end O12.More
