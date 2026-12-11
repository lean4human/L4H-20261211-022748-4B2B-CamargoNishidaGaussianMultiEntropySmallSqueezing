import Mathlib

def wishpool_target_prop : Prop :=
  let offDiagonal (a : ℝ) (N : ℕ) : ℝ :=
    ((a ^ 2 - 1) * ((N : ℝ) - 2) -
      Real.sqrt (a ^ 2 - 1) *
        Real.sqrt ((a ^ 2 - 1) * (N : ℝ) ^ 2 + 4 * ((N : ℝ) - 1))) /
      (2 * a * ((N : ℝ) - 1))
  let Mode (sizes : List ℕ) : Type :=
    Σ party : Fin sizes.length, Fin (sizes.get party)
  let partition {Replica : Type} [Fintype Replica] (sizes : List ℕ)
      (twist : Fin sizes.length → Equiv.Perm Replica) (a : ℝ) : ℝ :=
    let precision : Matrix (Mode sizes) (Mode sizes) ℝ :=
      fun i j => if i = j then a else offDiagonal a sizes.sum
    let quadratic (q : Mode sizes → ℝ) : ℝ :=
      Finset.univ.sum fun i : Mode sizes =>
        q i * (Finset.univ.sum fun j : Mode sizes => precision i j * q j)
    let normalizer := Real.sqrt (Matrix.det (Real.pi⁻¹ • precision))
    MeasureTheory.integral MeasureTheory.volume fun (x : Replica → Mode sizes → ℝ) =>
      Finset.univ.prod fun r : Replica =>
        normalizer *
          Real.exp (-(quadratic (x r) +
            quadratic (fun p => x (twist p.1 r) p)) / 2)
  let tripartition (n m : ℕ) (a : ℝ) : ℝ :=
    partition [m, 1, 1] (fun k =>
      if k = 0 then Equiv.prodCongr (finRotate n) (Equiv.refl (Fin n))
      else if k = 1 then Equiv.prodCongr (Equiv.refl (Fin n)) (finRotate n)
      else Equiv.refl (Fin n × Fin n)) a
  let bipartition (n left right : ℕ) (a : ℝ) : ℝ :=
    partition [left, right] (fun k =>
      if k = 0 then finRotate n else Equiv.refl (Fin n)) a
  let cutEntropy (n left right : ℕ) (a : ℝ) : ℝ :=
    (1 / (1 - (n : ℝ))) *
      Real.log (bipartition n left right a / (bipartition 1 left right a) ^ n)
  let genuine (n m : ℕ) (a : ℝ) : ℝ :=
    (1 / (1 - (n : ℝ))) * (1 / (n : ℝ)) *
      Real.log (tripartition n m a / (tripartition 1 m a) ^ (n ^ 2)) -
      (1 / 2) * (cutEntropy n (m + 1) 1 a + cutEntropy n 2 m a +
        cutEntropy n (1 + m) 1 a)
  ∀ (n m : ℕ), 4 ≤ n → 1 ≤ m →
    Filter.Tendsto (fun a : ℝ => genuine n m a / (a - 1) ^ 2)
      (nhdsWithin (1 : ℝ) (Set.Ioi 1))
      (nhds (-(n : ℝ) * (m : ℝ) * ((m : ℝ) + 2) /
        (8 * ((n : ℝ) - 1) * ((m : ℝ) + 1) ^ 2)))
