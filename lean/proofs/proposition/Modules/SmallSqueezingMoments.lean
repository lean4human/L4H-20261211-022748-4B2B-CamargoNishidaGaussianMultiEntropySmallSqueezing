import D5.S3.Quantum.Entanglement.GaussianMultiEntropy.ResidualLimit

open scoped BigOperators

namespace SmallSqueezing

open D5.S3.Quantum.Entanglement.GaussianMultiEntropy.ResidualLimit

private theorem cos_sum (n j : ℕ) (hj : j ≠ 0) (hjn : j < n) (d : ℝ) :
    ∑ k : Fin n, Real.cos (2 * (j : ℝ) * (Real.pi * (k : ℕ) / n + d)) = 0 := by
  have hn : 0 < n := by omega
  let z := unitRoot n ^ j
  have hz : z ≠ 1 := (unitRoot_primitive n hn).pow_ne_one_of_pos_of_lt hj hjn
  have hzpow : z ^ n = 1 := unitRoot_pow_pow n hn j
  have hsum : ∑ k : Fin n, z ^ (k : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hz n, hzpow, sub_self, zero_div]
  let c := Complex.exp (((2 * (j : ℝ) * d : ℝ) : ℂ) * Complex.I)
  have hterm (k : Fin n) :
      Complex.exp (((2 * (j : ℝ) * (Real.pi * (k : ℕ) / n + d) : ℝ) : ℂ) *
        Complex.I) = c * z ^ (k : ℕ) := by
    unfold c z unitRoot
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he :
      ∑ k : Fin n, Complex.exp
        (((2 * (j : ℝ) * (Real.pi * (k : ℕ) / n + d) : ℝ) : ℂ) * Complex.I) = 0 := by
    simp_rw [hterm]
    rw [← Finset.mul_sum, hsum, mul_zero]
  simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re]
    using congrArg Complex.re he

theorem sine_slice_first (n : ℕ) (hn : 3 ≤ n) (d : ℝ) :
    ∑ k : Fin n, Real.sin (Real.pi * (k : ℕ) / n + d) ^ 2 = (n : ℝ) / 2 := by
  have hc := cos_sum n 1 (by decide) (by omega) d
  have he (k : Fin n) :
      Real.sin (Real.pi * (k : ℕ) / n + d) ^ 2 =
        1 / 2 - (1 / 2 : ℝ) * Real.cos (2 * (Real.pi * (k : ℕ) / n + d)) := by
    rw [Real.sin_sq_eq_half_sub]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Nat.cast_one, mul_one] at hc
  rw [hc, mul_zero, sub_zero]
  simp [nsmul_eq_mul, div_eq_mul_inv]

theorem sine_slice_second (n : ℕ) (hn : 3 ≤ n) (d : ℝ) :
    ∑ k : Fin n, (Real.sin (Real.pi * (k : ℕ) / n + d) ^ 2) ^ 2 =
      3 * (n : ℝ) / 8 := by
  have hc := cos_sum n 1 (by decide) (by omega) d
  have hc' := cos_sum n 2 (by decide) (by omega) d
  simp only [Nat.cast_one, mul_one] at hc
  have hc4 : ∑ k : Fin n, Real.cos (4 * (Real.pi * (k : ℕ) / n + d)) = 0 := by
    simpa only [Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num] using hc'
  have he (x : ℝ) :
      (Real.sin x ^ 2) ^ 2 = 3 / 8 - (1 / 2 : ℝ) * Real.cos (2 * x) +
        (1 / 8 : ℝ) * Real.cos (4 * x) := by
    rw [Real.sin_sq_eq_half_sub, show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul (2 * x)]
    ring
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, hc, ← Finset.mul_sum, hc4, mul_zero, mul_zero, sub_zero, add_zero]
  simp [nsmul_eq_mul]
  ring

noncomputable def cycleSine (n : ℕ) (k : Fin n) : ℝ :=
  Real.sin (Real.pi * (k : ℕ) / n) ^ 2

noncomputable def diffSine (n : ℕ) (p q : Fin n) : ℝ :=
  Real.sin (Real.pi * (((p : ℕ) : ℝ) - (q : ℕ)) / n) ^ 2

private theorem diffSine_shift (n : ℕ) (p q : Fin n) :
    diffSine n p q =
      Real.sin (Real.pi * (p : ℕ) / n + -(Real.pi * (q : ℕ) / n)) ^ 2 := by
  unfold diffSine
  congr 2
  ring

private theorem diffSine_swap (n : ℕ) (p q : Fin n) :
    diffSine n p q = diffSine n q p := by
  unfold diffSine
  rw [show Real.pi * (((p : ℕ) : ℝ) - (q : ℕ)) / n =
      -(Real.pi * (((q : ℕ) : ℝ) - (p : ℕ)) / n) by ring, Real.sin_neg, neg_sq]

private theorem cycle_first (n : ℕ) (hn : 3 ≤ n) :
    ∑ k, cycleSine n k = (n : ℝ) / 2 := by
  simpa only [cycleSine, add_zero] using sine_slice_first n hn 0

private theorem cycle_second (n : ℕ) (hn : 3 ≤ n) :
    ∑ k, cycleSine n k ^ 2 = 3 * (n : ℝ) / 8 := by
  simpa only [cycleSine, add_zero] using sine_slice_second n hn 0

private theorem diff_first (n : ℕ) (hn : 3 ≤ n) (q : Fin n) :
    ∑ p, diffSine n p q = (n : ℝ) / 2 := by
  simp_rw [diffSine_shift]
  exact sine_slice_first n hn _

private theorem diff_second (n : ℕ) (hn : 3 ≤ n) (q : Fin n) :
    ∑ p, diffSine n p q ^ 2 = 3 * (n : ℝ) / 8 := by
  simp_rw [diffSine_shift]
  exact sine_slice_second n hn _

noncomputable def torusWeight (n : ℕ) (u v w : ℝ) (k : Fin n × Fin n) : ℝ :=
  u * diffSine n k.1 k.2 + v * cycleSine n k.1 + w * cycleSine n k.2

noncomputable def cycleWeight (n : ℕ) (c : ℝ) (k : Fin n) : ℝ := c * cycleSine n k

theorem torusWeight_nonneg (n : ℕ) (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (k : Fin n × Fin n) : 0 ≤ torusWeight n u v w k := by
  unfold torusWeight diffSine cycleSine
  positivity

theorem cycleWeight_nonneg (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (k : Fin n) :
    0 ≤ cycleWeight n c k := by
  unfold cycleWeight cycleSine
  positivity

theorem cycleWeight_first (n : ℕ) (hn : 3 ≤ n) (c : ℝ) :
    ∑ k, cycleWeight n c k = c * ((n : ℝ) / 2) := by
  simp only [cycleWeight, ← Finset.mul_sum, cycle_first n hn]

theorem cycleWeight_second (n : ℕ) (hn : 3 ≤ n) (c : ℝ) :
    ∑ k, cycleWeight n c k ^ 2 = c ^ 2 * (3 * (n : ℝ) / 8) := by
  simp only [cycleWeight, mul_pow, ← Finset.mul_sum, cycle_second n hn]

private theorem torus_marginals (n r : ℕ) (z : ℝ)
    (hf : ∑ k, cycleSine n k ^ r = z) (hd : ∀ q, ∑ p, diffSine n p q ^ r = z) :
    (∑ k : Fin n × Fin n, diffSine n k.1 k.2 ^ r) = (n : ℝ) * z ∧
    (∑ k : Fin n × Fin n, cycleSine n k.1 ^ r) = (n : ℝ) * z ∧
    (∑ k : Fin n × Fin n, cycleSine n k.2 ^ r) = (n : ℝ) * z := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type_right]
    simp [hd, nsmul_eq_mul]
  · rw [Fintype.sum_prod_type_right]
    simp [hf, nsmul_eq_mul]
  · rw [Fintype.sum_prod_type]
    simp [hf, nsmul_eq_mul]

private theorem torus_pairs (n : ℕ) (hn : 3 ≤ n) :
    (∑ k : Fin n × Fin n, diffSine n k.1 k.2 * cycleSine n k.1) = ((n : ℝ) / 2) ^ 2 ∧
    (∑ k : Fin n × Fin n, diffSine n k.1 k.2 * cycleSine n k.2) = ((n : ℝ) / 2) ^ 2 ∧
    (∑ k : Fin n × Fin n, cycleSine n k.1 * cycleSine n k.2) = ((n : ℝ) / 2) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    have h (p : Fin n) : ∑ q : Fin n, diffSine n p q = (n : ℝ) / 2 :=
      (Finset.sum_congr rfl (fun q _ => diffSine_swap n p q)).trans (diff_first n hn p)
    simp only [← Finset.sum_mul, h, ← Finset.mul_sum, cycle_first n hn, pow_two]
  · rw [Fintype.sum_prod_type_right]
    simp only [← Finset.sum_mul, diff_first n hn, ← Finset.mul_sum, cycle_first n hn, pow_two]
  · rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum]
    rw [cycle_first n hn, pow_two]

theorem torusWeight_first (n : ℕ) (hn : 3 ≤ n) (u v w : ℝ) :
    ∑ k, torusWeight n u v w k = (n : ℝ) ^ 2 * (u + v + w) / 2 := by
  obtain ⟨hU, hV, hW⟩ := torus_marginals n 1 ((n : ℝ) / 2)
    (by simpa only [pow_one] using cycle_first n hn)
    (fun q => by simpa only [pow_one] using diff_first n hn q)
  simp only [pow_one] at hU hV hW
  simp only [torusWeight, Finset.sum_add_distrib, ← Finset.mul_sum, hU, hV, hW]
  ring

theorem torusWeight_second (n : ℕ) (hn : 3 ≤ n) (u v w : ℝ) :
    ∑ k, torusWeight n u v w k ^ 2 = (n : ℝ) ^ 2 *
      (3 / 8 * (u ^ 2 + v ^ 2 + w ^ 2) + 1 / 2 * (u * v + u * w + v * w)) := by
  obtain ⟨hU, hV, hW⟩ := torus_marginals n 2 (3 * (n : ℝ) / 8)
    (cycle_second n hn) (diff_second n hn)
  obtain ⟨hUV, hUW, hVW⟩ := torus_pairs n hn
  have hexpand (k : Fin n × Fin n) :
      torusWeight n u v w k ^ 2 =
        u ^ 2 * diffSine n k.1 k.2 ^ 2 + v ^ 2 * cycleSine n k.1 ^ 2 +
        w ^ 2 * cycleSine n k.2 ^ 2 +
        (2 * u * v) * (diffSine n k.1 k.2 * cycleSine n k.1) +
        (2 * u * w) * (diffSine n k.1 k.2 * cycleSine n k.2) +
        (2 * v * w) * (cycleSine n k.1 * cycleSine n k.2) := by
    unfold torusWeight
    ring
  simp only [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, hU, hV, hW, hUV, hUW, hVW]
  ring

end SmallSqueezing
