-- trureturing-ref: 37c195e0b4b9b7a7f87805071bb3fc87a92f1074
import Target
import SmallSqueezingLimit

open Filter
open scoped Topology
open D5.S3.Quantum.Entanglement.GaussianMultiEntropyAsymptotic
open D5.S3.Quantum.Entanglement.GaussianMultiEntropy.ResidualLimit

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  intro n m hn hm
  change Tendsto (fun a : ℝ => GM3 n m 1 1 a / (a - 1) ^ 2)
    (nhdsWithin (1 : ℝ) (Set.Ioi 1))
    (𝓝 (-(n : ℝ) * (m : ℝ) * ((m : ℝ) + 2) /
      (8 * ((n : ℝ) - 1) * ((m : ℝ) + 1) ^ 2)))
  refine (SmallSqueezing.fourierGM_tendsto_at_one n m (by omega)).congr' ?_
  filter_upwards [show ∀ᶠ a in nhdsWithin (1 : ℝ) (Set.Ioi 1), 1 < a from
    eventually_mem_nhdsWithin] with a ha
  rw [GM3_eq_fourierGM n m 1 1 (by omega) a ha.le (by omega) (by decide) (by decide)]
  norm_num
