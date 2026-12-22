import SmallSqueezingMoments
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Filter
open scoped BigOperators Topology

namespace SmallSqueezing

open D5.S3.Quantum.Entanglement.GaussianMultiEntropy.ResidualLimit

theorem log_quadratic_remainder {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    |Real.log (1 + t) - t + t ^ 2 / 2| ≤ 2 * t ^ 3 := by
  have hsmall : |(-t : ℝ)| < 1 := by rw [abs_neg, abs_of_nonneg ht]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hsmall 2
  rw [abs_neg, abs_of_nonneg ht] at h
  have he :
      |Real.log (1 + t) - t + t ^ 2 / 2| =
        |(∑ i ∈ Finset.range 2, (-t) ^ (i + 1) / ((i : ℝ) + 1)) +
          Real.log (1 - -t)| := by
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  rw [he]
  refine h.trans ?_
  apply (div_le_iff₀ (by linarith : 0 < 1 - t)).2
  have hh := mul_nonneg (pow_nonneg ht 3) (show 0 ≤ 1 - 2 * t by linarith)
  norm_num only at *
  nlinarith only [hh]

noncomputable def logTail (c x : ℝ) : ℝ :=
  (Real.log (1 + x * c) - x * c + (x * c) ^ 2 / 2) / x ^ 2

private theorem logTail_tendsto (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (logTail c) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have hxpos : ∀ᶠ x in l, 0 < x := eventually_mem_nhdsWithin
  have hid : Tendsto (fun x : ℝ => x) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hxc : Tendsto (fun x : ℝ => x * c) l (𝓝 0) := by
    simpa only [zero_mul] using hid.mul (tendsto_const_nhds (x := c))
  have hsmall : ∀ᶠ x in l, x * c < 1 / 2 := hxc.eventually (Iio_mem_nhds (by norm_num))
  have hbound : ∀ᶠ x in l, |logTail c x| ≤ (2 * c ^ 3) * x := by
    filter_upwards [hxpos, hsmall] with x hx hsmall'
    have hh := log_quadratic_remainder (mul_nonneg hx.le hc) hsmall'.le
    unfold logTail
    rw [abs_div, abs_of_nonneg (sq_nonneg x)]
    apply (div_le_iff₀ (pow_pos hx 2)).2
    convert hh using 1
    ring
  have hr : Tendsto (fun x : ℝ => (2 * c ^ 3) * x) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * c ^ 3)).mul hid
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using hr.neg) hr ?_ ?_
  · filter_upwards [hbound] with x hx
    have h := neg_le_abs (logTail c x)
    linarith only [hx, h]
  · filter_upwards [hbound] with x hx
    exact (le_abs_self (logTail c x)).trans hx

private theorem log_sum_expand {ι : Type*} [Fintype ι] (f : ι → ℝ) (x : ℝ)
    (hx : x ≠ 0) :
    (∑ i, Real.log (1 + x * f i)) =
      x * (∑ i, f i) - (x ^ 2 / 2) * (∑ i, f i ^ 2) +
        x ^ 2 * (∑ i, logTail (f i) x) := by
  have he (i : ι) : Real.log (1 + x * f i) =
      x * f i - (x ^ 2 / 2) * f i ^ 2 + x ^ 2 * logTail (f i) x := by
    unfold logTail
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hx)]
    ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

noncomputable def fourierCore (n : ℕ) (u v w x : ℝ) : ℝ :=
  (2 * (∑ k, Real.log (1 + x * torusWeight n u v w k)) -
    (n : ℝ) * ((∑ k, Real.log (1 + x * cycleWeight n (u + v) k)) +
      (∑ k, Real.log (1 + x * cycleWeight n (u + w) k)) +
      (∑ k, Real.log (1 + x * cycleWeight n (v + w) k)))) /
    (4 * (n : ℝ) * ((n : ℝ) - 1))

private noncomputable def coreTail (n : ℕ) (u v w x : ℝ) : ℝ :=
  (2 * (∑ k, logTail (torusWeight n u v w k) x) -
    (n : ℝ) * ((∑ k, logTail (cycleWeight n (u + v) k) x) +
      (∑ k, logTail (cycleWeight n (u + w) k) x) +
      (∑ k, logTail (cycleWeight n (v + w) k) x))) /
    (4 * (n : ℝ) * ((n : ℝ) - 1))

private theorem core_eq_tail (n : ℕ) (hn : 3 ≤ n) (u v w x : ℝ) (hx : x ≠ 0) :
    fourierCore n u v w x / x ^ 2 =
      -(n : ℝ) * (u * v + u * w + v * w) / (32 * ((n : ℝ) - 1)) +
        coreTail n u v w x := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold fourierCore coreTail
  simp only [log_sum_expand _ x hx, torusWeight_first n hn, torusWeight_second n hn,
    cycleWeight_first n hn, cycleWeight_second n hn]
  field_simp [hn0, hn1, hx]
  ring

theorem fourierCore_tendsto (n : ℕ) (hn : 3 ≤ n) (u v w : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    Tendsto (fun x : ℝ => fourierCore n u v w x / x ^ 2)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (-(n : ℝ) * (u * v + u * w + v * w) / (32 * ((n : ℝ) - 1)))) := by
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have hsum {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
      Tendsto (fun x => ∑ i, logTail (f i) x) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => logTail_tendsto (f i) (hf i))
  have hF := hsum (ι := Fin n × Fin n) (torusWeight n u v w)
    (torusWeight_nonneg n u v w hu hv hw)
  have hA := hsum (ι := Fin n) (cycleWeight n (u + v))
    (cycleWeight_nonneg n (u + v) (add_nonneg hu hv))
  have hB := hsum (ι := Fin n) (cycleWeight n (u + w))
    (cycleWeight_nonneg n (u + w) (add_nonneg hu hw))
  have hC := hsum (ι := Fin n) (cycleWeight n (v + w))
    (cycleWeight_nonneg n (v + w) (add_nonneg hv hw))
  have hTail : Tendsto (coreTail n u v w) l (𝓝 0) := by
    have h := ((hF.const_mul 2).sub (((hA.add hB).add hC).const_mul (n : ℝ))).div_const
      (4 * (n : ℝ) * ((n : ℝ) - 1))
    simp only [mul_zero, add_zero, sub_zero, zero_div] at h
    exact h
  refine (show Tendsto (fun x => _ + coreTail n u v w x) l
    (𝓝 (-(n : ℝ) * (u * v + u * w + v * w) / (32 * ((n : ℝ) - 1)))) from
    by simpa only [add_zero] using
      (tendsto_const_nhds (x := -(n : ℝ) * (u * v + u * w + v * w) /
        (32 * ((n : ℝ) - 1)))).add hTail).congr' ?_
  filter_upwards [show ∀ᶠ x in l, 0 < x from eventually_mem_nhdsWithin] with x hx
  exact (core_eq_tail n hn u v w x hx.ne').symm

private theorem fourierGM_eq_core (n : ℕ) (m a : ℝ) (hm : 0 ≤ m) (ha : 1 ≤ a) :
    fourierGM n m 1 1 a =
      fourierCore n m m 1 ((a ^ 2 - 1) / (m + 1)) := by
  let x : ℝ := (a ^ 2 - 1) / (m + 1)
  have hx : 0 ≤ x := by
    unfold x
    exact div_nonneg (by nlinarith) (by linarith)
  have hs : squeezing (m + 1 + 1) a = x := by unfold squeezing x; ring
  have ht : Real.log (tripartiteProduct n m 1 1 x) =
      ∑ k, Real.log (1 + x * torusWeight n m m 1 k) := by
    unfold tripartiteProduct
    rw [Real.log_prod (fun k _ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hx (tripartiteWeight_nonneg n m 1 1 hm zero_le_one zero_le_one _ _))))]
    apply Finset.sum_congr rfl
    intro k _
    congr 2
    unfold tripartiteWeight torusWeight diffSine cycleSine
    simp only [mul_one]
  have hc (c : ℝ) (hc' : 0 ≤ c) :
      Real.log (cutProduct n c x) = ∑ k, Real.log (1 + x * cycleWeight n c k) := by
    unfold cutProduct
    rw [Real.log_prod (fun k _ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hx (cutWeight_nonneg n c hc' _))))]
    rfl
  unfold fourierGM fourierCore
  rw [hs, ht]
  simp only [show m * (1 + 1) = m + m by ring, one_mul]
  rw [hc (m + m) (by positivity), hc (m + 1) (by positivity)]

theorem fourierGM_tendsto_at_one (n m : ℕ) (hn : 3 ≤ n) :
    Tendsto (fun a : ℝ => fourierGM n m 1 1 a / (a - 1) ^ 2)
      (nhdsWithin (1 : ℝ) (Set.Ioi 1))
      (𝓝 (-(n : ℝ) * (m : ℝ) * ((m : ℝ) + 2) /
        (8 * ((n : ℝ) - 1) * ((m : ℝ) + 1) ^ 2))) := by
  let l := nhdsWithin (1 : ℝ) (Set.Ioi 1)
  let x : ℝ → ℝ := fun a => (a ^ 2 - 1) / ((m : ℝ) + 1)
  let b : ℝ → ℝ := fun a => (a + 1) / ((m : ℝ) + 1)
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  have hr : ∀ᶠ a in l, 1 < a := eventually_mem_nhdsWithin
  have hx0 : Tendsto x l (𝓝 0) := by
    have h : ContinuousAt x 1 := by unfold x; fun_prop
    simpa [x] using h.tendsto.mono_left (show l ≤ 𝓝 (1 : ℝ) from nhdsWithin_le_nhds)
  have hxpos : ∀ᶠ a in l, 0 < x a := hr.mono fun a ha =>
    div_pos (by nlinarith) hm1
  have hx : Tendsto x l (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hx0, hxpos⟩
  have hb : Tendsto b l (𝓝 (2 / ((m : ℝ) + 1))) := by
    have h : ContinuousAt b 1 := by unfold b; fun_prop
    convert h.tendsto.mono_left (show l ≤ 𝓝 (1 : ℝ) from nhdsWithin_le_nhds) using 1
    norm_num [b]
  have hprod :=
    ((fourierCore_tendsto n hn m m 1 hm hm zero_le_one).comp hx).mul (hb.pow 2)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hvalue :
      (-(n : ℝ) * ((m : ℝ) * m + (m : ℝ) * 1 + (m : ℝ) * 1) /
          (32 * ((n : ℝ) - 1))) * (2 / ((m : ℝ) + 1)) ^ 2 =
        -(n : ℝ) * (m : ℝ) * ((m : ℝ) + 2) /
          (8 * ((n : ℝ) - 1) * ((m : ℝ) + 1) ^ 2) := by
    field_simp [hm1.ne', show (n : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [hvalue] at hprod
  refine hprod.congr' ?_
  filter_upwards [hr, hxpos] with a ha hxa
  change fourierCore n m m 1 (x a) / (x a) ^ 2 * b a ^ 2 =
    fourierGM n m 1 1 a / (a - 1) ^ 2
  rw [fourierGM_eq_core n m a hm ha.le]
  change fourierCore n m m 1 (x a) / (x a) ^ 2 * b a ^ 2 =
    fourierCore n m m 1 (x a) / (a - 1) ^ 2
  have hfactor : x a = (a - 1) * b a := by unfold x b; ring
  field_simp [hxa.ne', sub_ne_zero.mpr ha.ne']
  rw [hfactor]
  ring

end SmallSqueezing
