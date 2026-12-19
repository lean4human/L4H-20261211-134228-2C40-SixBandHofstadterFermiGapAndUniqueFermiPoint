import Target

open Matrix Complex

private noncomputable def tVal : ℝ := -13 + 3 * Real.sqrt 33

private noncomputable def dVal : ℝ :=
  (2 / 3) * (4 - 4 * Real.rpow 2 (2 / 3) / Real.rpow tVal (1 / 3) + Real.rpow (2 * tVal) (1 / 3))

private lemma tVal_pos : 0 < tVal := by
  unfold tVal
  have h33 : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ 3 * Real.sqrt 33 := by positivity
  nlinarith

private lemma tVal_sq : tVal ^ 2 + 26 * tVal - 128 = 0 := by
  unfold tVal
  have h33 : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma dVal_cubic : dVal ^ 3 - 8 * dVal ^ 2 + 32 * dVal - 32 = 0 := by
  have ht : 0 < tVal := tVal_pos
  have htne : tVal ≠ 0 := ne_of_gt ht
  set u : ℝ := (2 * tVal) ^ ((1 : ℝ) / 3)
  set v : ℝ := 4 * (2 : ℝ) ^ ((2 : ℝ) / 3) / tVal ^ ((1 : ℝ) / 3)
  have hu3 : u ^ 3 = 2 * tVal := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * tVal)]
    norm_num
  have ht13_pos : 0 < tVal ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos ht _
  have ht13_ne : tVal ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt ht13_pos
  have ht13_3 : (tVal ^ ((1 : ℝ) / 3)) ^ 3 = tVal := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht)]
    norm_num
  have h2_23_3 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hv3 : v ^ 3 = 256 / tVal := by
    dsimp only [v]
    rw [div_pow, mul_pow, h2_23_3, ht13_3]
    norm_num
  have huv : u * v = 8 := by
    dsimp only [u, v]
    rw [Real.mul_rpow (by norm_num) (le_of_lt ht)]
    have h2prod : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) = 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    field_simp [ht13_ne]
    linear_combination 4 * h2prod
  have hsub3 : u ^ 3 - v ^ 3 = -52 := by
    rw [hu3, hv3]
    have htsq := tVal_sq
    field_simp [htne]
    linarith
  have hd : dVal = (2 / 3) * (4 - v + u) := rfl
  have hw : (u - v) ^ 3 + 24 * (u - v) + 52 = 0 := by
    linear_combination hsub3 - 3 * (u - v) * huv
  rw [hd]
  linear_combination (8 / 27 : ℝ) * hw

private lemma dVal_bounds : (140880 : ℝ) / 100000 < dVal ∧ dVal < (140881 : ℝ) / 100000 := by
  have hc := dVal_cubic
  have hmono : ∀ a b : ℝ, a < b →
      a ^ 3 - 8 * a ^ 2 + 32 * a - 32 < b ^ 3 - 8 * b ^ 2 + 32 * b - 32 := by
    intro a b hab
    have hpos : 0 < b ^ 2 + a * b + a ^ 2 - 8 * (a + b) + 32 := by
      nlinarith [sq_nonneg (a + b - 16 / 3), sq_nonneg (a - b)]
    nlinarith
  constructor
  · by_contra h
    have hle : dVal ≤ 140880 / 100000 := le_of_not_gt h
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hc; norm_num at hc
    · have := hmono dVal (140880 / 100000) hlt; norm_num at this; linarith
  · by_contra h
    have hle : 140881 / 100000 ≤ dVal := le_of_not_gt h
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hc; norm_num at hc
    · have := hmono (140881 / 100000) dVal hlt; norm_num at this; linarith

private lemma det_fin4_sparse (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    pow_zero, pow_one, pow_two, one_mul, neg_one_mul]
  have h1 : (Fin.succAbove (1 : Fin 4) 0 : Fin 4) = 0 := by decide
  have h2 : (Fin.succAbove (1 : Fin 4) 1 : Fin 4) = 2 := by decide
  have h3 : (Fin.succAbove (1 : Fin 4) 2 : Fin 4) = 3 := by decide
  have h4 : (Fin.succAbove (2 : Fin 4) 0 : Fin 4) = 0 := by decide
  have h5 : (Fin.succAbove (2 : Fin 4) 1 : Fin 4) = 1 := by decide
  have h6 : (Fin.succAbove (2 : Fin 4) 2 : Fin 4) = 3 := by decide
  have h7 : (Fin.succAbove (3 : Fin 4) 0 : Fin 4) = 0 := by decide
  have h8 : (Fin.succAbove (3 : Fin 4) 1 : Fin 4) = 1 := by decide
  have h9 : (Fin.succAbove (3 : Fin 4) 2 : Fin 4) = 2 := by decide
  have h10 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := by decide
  have h11 : ((3 : Fin 4) : ℕ) = 3 := by decide
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  ring

private lemma det_periodic_tridiag6 (a0 a1 a2 a3 a4 a5 z zi : ℂ) (hz : z * zi = 1) :
    (!![a0, -1, 0, 0, 0, -z;
        -1, a1, -1, 0, 0, 0;
        0, -1, a2, -1, 0, 0;
        0, 0, -1, a3, -1, 0;
        0, 0, 0, -1, a4, -1;
        -zi, 0, 0, 0, -1, a5] : Matrix (Fin 6) (Fin 6) ℂ).det =
      a0 * a1 * a2 * a3 * a4 * a5
        - a0 * a1 * a2 * a3 - a0 * a1 * a2 * a5 - a0 * a1 * a4 * a5
        - a0 * a3 * a4 * a5 - a1 * a2 * a3 * a4 - a2 * a3 * a4 * a5
        + a0 * a1 + a0 * a3 + a0 * a5 + a1 * a2 + a1 * a4
        + a2 * a3 + a2 * a5 + a3 * a4 + a4 * a5
        - 2 - z - zi := by
  let M : Matrix (Fin 6) (Fin 6) ℂ :=
    !![a0, -1, 0, 0, 0, -z;
       -1, a1, -1, 0, 0, 0;
       0, -1, a2, -1, 0, 0;
       0, 0, -1, a3, -1, 0;
       0, 0, 0, -1, a4, -1;
       -zi, 0, 0, 0, -1, a5]
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
  have hM00 : M 0 0 = a0 := rfl
  have hM01 : M 0 1 = -1 := rfl
  have hM02 : M 0 2 = 0 := rfl
  have hM03 : M 0 3 = 0 := rfl
  have hM04 : M 0 4 = 0 := rfl
  have hM05 : M 0 5 = -z := rfl
  rw [hM00, hM01, hM02, hM03, hM04, hM05]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    one_mul, neg_one_mul, zero_mul, mul_zero, add_zero]
  have h5_0 : (M.submatrix Fin.succ (0 : Fin 6).succAbove).det =
      a1 * a2 * a3 * a4 * a5 - a1 * a2 * a3 - a1 * a2 * a5 - a1 * a4 * a5 - a3 * a4 * a5
        + a1 + a3 + a5 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp only [Matrix.submatrix_apply, det_fin4_sparse]
    norm_num [M, Fin.succAbove, Fin.succ]
    ring
  have h5_1 : (M.submatrix Fin.succ (1 : Fin 6).succAbove).det =
      -(a2 * a3 * a4 * a5 - a2 * a3 - a2 * a5 - a4 * a5 + 1) - zi := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp only [Matrix.submatrix_apply, det_fin4_sparse]
    norm_num [M, Fin.succAbove, Fin.succ]
    ring
  have h5_5 : (M.submatrix Fin.succ (5 : Fin 6).succAbove).det =
      -1 - zi * (a1 * a2 * a3 * a4 - a1 * a2 - a1 * a4 - a3 * a4 + 1) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp only [Matrix.submatrix_apply, det_fin4_sparse]
    norm_num [M, Fin.succAbove, Fin.succ]
    ring
  rw [h5_0, h5_1, h5_5]
  have h5p : ((-1 : ℂ) ^ (5 : Fin 6).val) = -1 := by norm_num
  rw [h5p]
  linear_combination -(a1 * a2 * a3 * a4 - a1 * a2 - a1 * a4 - a3 * a4 + 1) * hz

private noncomputable def Qx (x d lam : ℝ) : ℝ :=
  d ^ 3 * lam ^ 3 / 4 - 3 * d ^ 3 * lam / 4 + 2 * d ^ 3 * x ^ 3 - 3 * d ^ 3 * x / 2
    - 3 * d ^ 2 * lam ^ 4 / 4 - 3 * d ^ 2 * lam ^ 3 * x / 2 + 15 * d ^ 2 * lam ^ 2 / 4
    - 6 * d ^ 2 * lam * x ^ 3 + 15 * d ^ 2 * lam * x / 2
    - 12 * d ^ 2 * x ^ 4 + 12 * d ^ 2 * x ^ 2 - 3 * d ^ 2
    + 3 * d * lam ^ 4 * x + 6 * d * lam ^ 3 * x ^ 2 - 3 * d * lam ^ 3
    - 12 * d * lam ^ 2 * x + 24 * d * lam * x ^ 4 - 30 * d * lam * x ^ 2 + 6 * d * lam
    + 48 * d * x ^ 5 - 60 * d * x ^ 3 + 18 * d * x
    + lam ^ 6 - 12 * lam ^ 4 + 24 * lam ^ 2 - 64 * x ^ 6 + 96 * x ^ 4 - 36 * x ^ 2 - 2

private lemma Qx_neg_m2 (x : ℝ) (hx : |x| ≤ 1) : Qx x dVal (-2) + 2 < 0 := by
  have hd := dVal_bounds
  let d0 : ℝ := 14088 / 10000
  have hd_diff : |dVal - d0| ≤ 1 / 100000 := by
    rw [abs_le]; dsimp only [d0]; constructor <;> linarith
  have hx2 : |x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hx3 : |x ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hx4 : |x ^ 4| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hx5 : |x ^ 5| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  set A : ℝ := x ^ 3 - 5283 / 10000 * x ^ 2 - 409 / 500 * x + 199 / 1000
  set B : ℝ := -5669 / 5000 * x ^ 2 + 1769 / 10000 * x + 1243 / 5000
  have hP0 : -(Qx x d0 (-2) + 2) =
      64 * (A ^ 2 + B ^ 2)
        + (0.00839616 * x ^ 4 + 0.004987821056 * x ^ 3 - 0.01365568 * x ^ 2
           - 0.003146305792 * x + 10.002645524736) := by
    dsimp only [Qx, A, B, d0]; ring
  have hrem0 : 9 < -(Qx x d0 (-2) + 2) := by
    rw [hP0]
    have hsq : 0 ≤ 64 * (A ^ 2 + B ^ 2) := by positivity
    linarith [abs_le.mp hx4, abs_le.mp hx3, abs_le.mp hx2, abs_le.mp hx]
  let c3 : ℝ := dVal ^ 2 + dVal * d0 + d0 ^ 2
  let c2 : ℝ := dVal + d0
  let t3 : ℝ := 2 * x ^ 3 - 3 / 2 * x - 1 / 2
  let t2 : ℝ := -12 * x ^ 4 + 12 * x ^ 3 + 12 * x ^ 2 - 3 * x
  let t1 : ℝ := 48 * x ^ 5 - 48 * x ^ 4 - 60 * x ^ 3 + 12 * x ^ 2 + 18 * x + 12
  have hdiff : Qx x dVal (-2) - Qx x d0 (-2) = (dVal - d0) * (c3 * t3 + c2 * t2 + t1) := by
    dsimp only [Qx, c3, c2, t3, t2, t1]; ring
  have h1 : |c3| ≤ 10 := by
    rw [abs_le]; dsimp only [c3, d0]; constructor <;> nlinarith [hd.1, hd.2]
  have h2 : |c2| ≤ 4 := by
    rw [abs_le]; dsimp only [c2, d0]; constructor <;> linarith [hd.1, hd.2]
  have h3 : |t3| ≤ 4 := by
    rw [abs_le]; dsimp only [t3]; constructor <;> linarith [abs_le.mp hx3, abs_le.mp hx]
  have h4 : |t2| ≤ 40 := by
    rw [abs_le]; dsimp only [t2]; constructor <;> linarith [abs_le.mp hx4, abs_le.mp hx3, abs_le.mp hx2, abs_le.mp hx]
  have h5 : |t1| ≤ 200 := by
    rw [abs_le]; dsimp only [t1]; constructor <;> linarith [abs_le.mp hx5, abs_le.mp hx4, abs_le.mp hx3, abs_le.mp hx2, abs_le.mp hx]
  have hR_le : |c3 * t3 + c2 * t2 + t1| ≤ 500 := by
    have hab : |c3 * t3 + c2 * t2 + t1| ≤ |c3 * t3| + |c2 * t2| + |t1| := by
      linarith [abs_add_le (c3 * t3 + c2 * t2) t1, abs_add_le (c3 * t3) (c2 * t2)]
    rw [abs_mul, abs_mul] at hab
    nlinarith [abs_nonneg c3, abs_nonneg c2, abs_nonneg t3, abs_nonneg t2]
  have hpert : |Qx x dVal (-2) - Qx x d0 (-2)| ≤ 500 / 100000 := by
    rw [hdiff, abs_mul]
    calc |dVal - d0| * |c3 * t3 + c2 * t2 + t1|
        ≤ (1 / 100000) * 500 := mul_le_mul hd_diff hR_le (abs_nonneg _) (by norm_num)
      _ = 500 / 100000 := by norm_num
  have hlt := (abs_le.mp hpert).2
  generalize Qx x d0 (-2) = q0 at hrem0 hlt
  generalize Qx x dVal (-2) = q1 at hlt ⊢
  linarith

private lemma Qx_p04_sos (x : ℝ) :
    -(Qx x (14088 / 10000) (1 / 25) + 2) =
      64 * ((x ^ 3 - 5283 / 10000 * x ^ 2 - 74029 / 100000 * x + 2441 / 10000) ^ 2
            + (-5727 / 25000 * x ^ 2 + 6453 / 100000 * x + 16917 / 100000) ^ 2)
        + (9959 / 39062500 * x ^ 4 - 153814 / 244140625 * x ^ 3 + 8047 / 78125000 * x ^ 2
           + 40448701 / 97656250000 * x + 74207499493 / 15258789062500) := by
  dsimp only [Qx]; ring

private lemma Qx_p04_diff (x d d0 : ℝ) :
    Qx x d (1 / 25) - Qx x d0 (1 / 25) = (d - d0) *
      ((d ^ 2 + d * d0 + d0 ^ 2) * (2 * x ^ 3 - 3 / 2 * x - 937 / 31250)
       + (d + d0) * (-12 * x ^ 4 - 6 / 25 * x ^ 3 + 12 * x ^ 2 + 4686 / 15625 * x - 1169532 / 390625)
       + (48 * x ^ 5 + 24 / 25 * x ^ 4 - 60 * x ^ 3 - 18744 / 15625 * x ^ 2 + 7023753 / 390625 * x + 3747 / 15625)) := by
  dsimp only [Qx]; ring

private lemma Qx_neg_p04 (x : ℝ) (hx : |x| ≤ 1) : Qx x dVal (1 / 25) + 2 < 0 := by
  have hd := dVal_bounds
  have hd_diff : |dVal - (14088 / 10000 : ℝ)| ≤ 1 / 100000 := by
    rw [abs_le]; constructor <;> linarith
  have hx2 : |x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hx3 : |x ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hx4 : |x ^ 4| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hx5 : |x ^ 5| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hrem0 : (34 / 10000 : ℝ) < -(Qx x (14088 / 10000) (1 / 25) + 2) := by
    rw [Qx_p04_sos]
    have hsq : 0 ≤ 64 * ((x ^ 3 - 5283 / 10000 * x ^ 2 - 74029 / 100000 * x + 2441 / 10000) ^ 2
            + (-5727 / 25000 * x ^ 2 + 6453 / 100000 * x + 16917 / 100000) ^ 2) := by positivity
    have h4 : -26 / 100000 ≤ 9959 / 39062500 * x ^ 4 := by
      have := (abs_le.mp hx4).1; nlinarith
    have h3 : -64 / 100000 ≤ -(153814 / 244140625 * x ^ 3) := by
      have := (abs_le.mp hx3).2; nlinarith
    have h2 : -11 / 100000 ≤ 8047 / 78125000 * x ^ 2 := by
      have := (abs_le.mp hx2).1; nlinarith
    have h1 : -42 / 100000 ≤ 40448701 / 97656250000 * x := by
      have := (abs_le.mp hx).1; nlinarith
    have h0 : (486 / 100000 : ℝ) ≤ 74207499493 / 15258789062500 := by norm_num
    linarith
  set c3 : ℝ := dVal ^ 2 + dVal * (14088 / 10000) + (14088 / 10000) ^ 2
  set c2 : ℝ := dVal + (14088 / 10000)
  set t3 : ℝ := 2 * x ^ 3 - 3 / 2 * x - 937 / 31250
  set t2 : ℝ := -12 * x ^ 4 - 6 / 25 * x ^ 3 + 12 * x ^ 2 + 4686 / 15625 * x - 1169532 / 390625
  set t1 : ℝ := 48 * x ^ 5 + 24 / 25 * x ^ 4 - 60 * x ^ 3 - 18744 / 15625 * x ^ 2 + 7023753 / 390625 * x + 3747 / 15625
  have h1 : |c3| ≤ 7 := by
    rw [abs_le]; dsimp only [c3]; constructor <;> nlinarith [hd.1, hd.2]
  have h2 : |c2| ≤ 3 := by
    rw [abs_le]; dsimp only [c2]; constructor <;> linarith [hd.1, hd.2]
  have h3 : |t3| ≤ 4 := by
    rw [abs_le]; dsimp only [t3]; constructor <;> linarith [abs_le.mp hx3, abs_le.mp hx]
  have h4 : |t2| ≤ 30 := by
    rw [abs_le]; dsimp only [t2]; constructor <;> linarith [abs_le.mp hx4, abs_le.mp hx3, abs_le.mp hx2, abs_le.mp hx]
  have h5 : |t1| ≤ 130 := by
    rw [abs_le]; dsimp only [t1]; constructor <;> linarith [abs_le.mp hx5, abs_le.mp hx4, abs_le.mp hx3, abs_le.mp hx2, abs_le.mp hx]
  have hR_le : |c3 * t3 + c2 * t2 + t1| ≤ 300 := by
    have hab : |c3 * t3 + c2 * t2 + t1| ≤ |c3 * t3| + |c2 * t2| + |t1| := by
      linarith only [abs_add_le (c3 * t3 + c2 * t2) t1, abs_add_le (c3 * t3) (c2 * t2)]
    rw [abs_mul, abs_mul] at hab
    nlinarith only [hab, h1, h2, h3, h4, h5, abs_nonneg c3, abs_nonneg c2, abs_nonneg t3, abs_nonneg t2]
  have hpert : |Qx x dVal (1 / 25) - Qx x (14088 / 10000) (1 / 25)| ≤ 300 / 100000 := by
    rw [Qx_p04_diff, abs_mul]
    have hmul : |dVal - (14088 / 10000 : ℝ)| * |c3 * t3 + c2 * t2 + t1| ≤ (1 / 100000) * 300 :=
      mul_le_mul hd_diff hR_le (abs_nonneg _) (by norm_num)
    change |dVal - (14088 / 10000 : ℝ)| * |c3 * t3 + c2 * t2 + t1| ≤ 300 / 100000
    linarith only [hmul]
  have hlt := (abs_le.mp hpert).2
  generalize Qx x (14088 / 10000) (1 / 25) = q0 at hrem0 hlt
  generalize Qx x dVal (1 / 25) = q1 at hlt ⊢
  linarith

private noncomputable def diagEntry (k : ℝ) (r : ℕ) : ℝ :=
  -2 * Real.cos (k - (r : ℝ) * Real.pi / 3)

private noncomputable def blochMatD (k₁ k₂ d : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let phase : ℂ := -Complex.exp (((6 * k₂ : ℝ) : ℂ) * Complex.I)
  !![((diagEntry k₁ 0 + d / 2 : ℝ) : ℂ), -1, 0, 0, 0, phase;
     -1, ((diagEntry k₁ 1 : ℝ) : ℂ), -1, 0, 0, 0;
     0, -1, ((diagEntry k₁ 2 - d : ℝ) : ℂ), -1, 0, 0;
     0, 0, -1, ((diagEntry k₁ 3 : ℝ) : ℂ), -1, 0;
     0, 0, 0, -1, ((diagEntry k₁ 4 + d / 2 : ℝ) : ℂ), -1;
     star phase, 0, 0, 0, -1, ((diagEntry k₁ 5 : ℝ) : ℂ)]

private lemma blochMatD_det_sub_smul (k₁ k₂ d lam : ℝ) :
    (blochMatD k₁ k₂ d - (lam : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)).det =
      ((Qx (Real.cos (k₁ + Real.pi / 3)) d lam - 2 * Real.cos (6 * k₂) : ℝ) : ℂ) := by
  set z : ℂ := Complex.exp (((6 * k₂ : ℝ) : ℂ) * Complex.I)
  set zi : ℂ := star z
  have hz_eq : z = (Real.cos (6 * k₂) : ℂ) + (Real.sin (6 * k₂) : ℂ) * Complex.I := by
    dsimp only [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hzi_eq : zi = (Real.cos (6 * k₂) : ℂ) - (Real.sin (6 * k₂) : ℂ) * Complex.I := by
    dsimp only [zi]
    rw [hz_eq]
    change starRingEnd ℂ ((Real.cos (6 * k₂) : ℂ) + (Real.sin (6 * k₂) : ℂ) * Complex.I) = _
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hz_mul : z * zi = 1 := by
    rw [hz_eq, hzi_eq]
    have hcs := Real.cos_sq_add_sin_sq (6 * k₂)
    have hcs' : ((Real.cos (6 * k₂) : ℂ) ^ 2 + (Real.sin (6 * k₂) : ℂ) ^ 2) = 1 := by
      exact_mod_cast hcs
    linear_combination hcs' - (Real.sin (6 * k₂) : ℂ) ^ 2 * Complex.I_sq
  have hz_add : z + zi = ((2 * Real.cos (6 * k₂) : ℝ) : ℂ) := by
    rw [hz_eq, hzi_eq]
    push_cast; ring
  have hsub : blochMatD k₁ k₂ d - (lam : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) =
      !![(((diagEntry k₁ 0 + d / 2 - lam : ℝ) : ℂ)), -1, 0, 0, 0, -z;
         -1, (((diagEntry k₁ 1 - lam : ℝ) : ℂ)), -1, 0, 0, 0;
         0, -1, (((diagEntry k₁ 2 - d - lam : ℝ) : ℂ)), -1, 0, 0;
         0, 0, -1, (((diagEntry k₁ 3 - lam : ℝ) : ℂ)), -1, 0;
         0, 0, 0, -1, (((diagEntry k₁ 4 + d / 2 - lam : ℝ) : ℂ)), -1;
         -zi, 0, 0, 0, -1, (((diagEntry k₁ 5 - lam : ℝ) : ℂ))] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochMatD, z, zi, Matrix.one_apply, Complex.ofReal_sub]
  rw [hsub, det_periodic_tridiag6 _ _ _ _ _ _ z zi hz_mul]
  set θ : ℝ := k₁ + Real.pi / 3
  set x : ℝ := Real.cos θ
  set y : ℝ := Real.sin θ
  set w : ℝ := Real.sqrt 3 * y
  have hd0 : diagEntry k₁ 0 = -x - w := by
    dsimp only [diagEntry, x, w, y, θ]
    have harg : k₁ - ((0 : ℕ) : ℝ) * Real.pi / 3 = (k₁ + Real.pi / 3) - Real.pi / 3 := by ring
    rw [harg, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hd1 : diagEntry k₁ 1 = x - w := by
    dsimp only [diagEntry, x, w, y, θ]
    have harg : k₁ - ((1 : ℕ) : ℝ) * Real.pi / 3 = (k₁ + Real.pi / 3) - 2 * Real.pi / 3 := by ring
    have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [harg, Real.cos_sub, hc23, hs23]; ring
  have hd2 : diagEntry k₁ 2 = 2 * x := by
    dsimp only [diagEntry, x, θ]
    have harg : k₁ - ((2 : ℕ) : ℝ) * Real.pi / 3 = (k₁ + Real.pi / 3) - Real.pi := by ring
    rw [harg, Real.cos_sub_pi]; ring
  have hd3 : diagEntry k₁ 3 = x + w := by
    dsimp only [diagEntry, x, w, y, θ]
    have harg : k₁ - ((3 : ℕ) : ℝ) * Real.pi / 3 = ((k₁ + Real.pi / 3) - Real.pi / 3) - Real.pi := by ring
    rw [harg, Real.cos_sub_pi, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hd4 : diagEntry k₁ 4 = -x + w := by
    dsimp only [diagEntry, x, w, y, θ]
    have harg : k₁ - ((4 : ℕ) : ℝ) * Real.pi / 3 = ((k₁ + Real.pi / 3) - 2 * Real.pi / 3) - Real.pi := by ring
    have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [harg, Real.cos_sub_pi, Real.cos_sub, hc23, hs23]; ring
  have hd5 : diagEntry k₁ 5 = -2 * x := by
    dsimp only [diagEntry, x, θ]
    have harg : k₁ - ((5 : ℕ) : ℝ) * Real.pi / 3 = (k₁ + Real.pi / 3) - 2 * Real.pi := by ring
    rw [harg, Real.cos_sub_two_pi]
  have hw2 : w ^ 2 = 3 * (1 - x ^ 2) := by
    dsimp only [w, x, y]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hcs := Real.cos_sq_add_sin_sq θ
    linarith
  have hreal :
      ((-x - w + d / 2 - lam) * (x - w - lam) * (2 * x - d - lam) *
        (x + w - lam) * (-x + w + d / 2 - lam) * (-2 * x - lam)
      - (-x - w + d / 2 - lam) * (x - w - lam) * (2 * x - d - lam) * (x + w - lam)
      - (-x - w + d / 2 - lam) * (x - w - lam) * (2 * x - d - lam) * (-2 * x - lam)
      - (-x - w + d / 2 - lam) * (x - w - lam) * (-x + w + d / 2 - lam) * (-2 * x - lam)
      - (-x - w + d / 2 - lam) * (x + w - lam) * (-x + w + d / 2 - lam) * (-2 * x - lam)
      - (x - w - lam) * (2 * x - d - lam) * (x + w - lam) * (-x + w + d / 2 - lam)
      - (2 * x - d - lam) * (x + w - lam) * (-x + w + d / 2 - lam) * (-2 * x - lam)
      + (-x - w + d / 2 - lam) * (x - w - lam)
      + (-x - w + d / 2 - lam) * (x + w - lam)
      + (-x - w + d / 2 - lam) * (-2 * x - lam)
      + (x - w - lam) * (2 * x - d - lam)
      + (x - w - lam) * (-x + w + d / 2 - lam)
      + (2 * x - d - lam) * (x + w - lam)
      + (2 * x - d - lam) * (-2 * x - lam)
      + (x + w - lam) * (-x + w + d / 2 - lam)
      + (-x + w + d / 2 - lam) * (-2 * x - lam)
      - 2) = Qx x d lam := by
    dsimp only [Qx]
    have hw2' : w ^ 2 - 3 * (1 - x ^ 2) = 0 := by linarith
    have hw4' : w ^ 4 - 9 * (1 - x ^ 2) ^ 2 = 0 := by nlinarith
    linear_combination
      (d * lam + 2 * d * x + lam ^ 2 - 4 * x ^ 2) * hw4'
      + (-d ^ 3 * lam / 4 - d ^ 3 * x / 2 + 3 * d ^ 2 * lam ^ 2 / 4
         + 3 * d ^ 2 * lam * x + 3 * d ^ 2 * x ^ 2 - d ^ 2
         - d * lam ^ 3 - 3 * d * lam ^ 2 * x - 6 * d * lam * x ^ 2
         - d * lam - 8 * d * x ^ 3 - 2 * lam ^ 4 + 6 * lam ^ 2 * x ^ 2
         + 2 * lam ^ 2 + 8 * x ^ 4) * hw2'
  rw [hd0, hd1, hd2, hd3, hd4, hd5]
  have hreal_c : (((-x - w + d / 2 - lam) * (x - w - lam) * (2 * x - d - lam) *
        (x + w - lam) * (-x + w + d / 2 - lam) * (-2 * x - lam)
      - (-x - w + d / 2 - lam) * (x - w - lam) * (2 * x - d - lam) * (x + w - lam)
      - (-x - w + d / 2 - lam) * (x - w - lam) * (2 * x - d - lam) * (-2 * x - lam)
      - (-x - w + d / 2 - lam) * (x - w - lam) * (-x + w + d / 2 - lam) * (-2 * x - lam)
      - (-x - w + d / 2 - lam) * (x + w - lam) * (-x + w + d / 2 - lam) * (-2 * x - lam)
      - (x - w - lam) * (2 * x - d - lam) * (x + w - lam) * (-x + w + d / 2 - lam)
      - (2 * x - d - lam) * (x + w - lam) * (-x + w + d / 2 - lam) * (-2 * x - lam)
      + (-x - w + d / 2 - lam) * (x - w - lam)
      + (-x - w + d / 2 - lam) * (x + w - lam)
      + (-x - w + d / 2 - lam) * (-2 * x - lam)
      + (x - w - lam) * (2 * x - d - lam)
      + (x - w - lam) * (-x + w + d / 2 - lam)
      + (2 * x - d - lam) * (x + w - lam)
      + (2 * x - d - lam) * (-2 * x - lam)
      + (x + w - lam) * (-x + w + d / 2 - lam)
      + (-x + w + d / 2 - lam) * (-2 * x - lam)
      - 2 : ℝ) : ℂ) = ((Qx x d lam : ℝ) : ℂ) := by
    exact_mod_cast hreal
  rw [Complex.ofReal_sub (Qx x d lam) (2 * Real.cos (6 * k₂)), ← hz_add]
  have hreal_c' :
      (((-x - w + d / 2 - lam : ℝ) : ℂ)) * (((x - w - lam : ℝ) : ℂ)) *
        (((2 * x - d - lam : ℝ) : ℂ)) * (((x + w - lam : ℝ) : ℂ)) *
        (((-x + w + d / 2 - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      - (((-x - w + d / 2 - lam : ℝ) : ℂ)) * (((x - w - lam : ℝ) : ℂ)) *
        (((2 * x - d - lam : ℝ) : ℂ)) * (((x + w - lam : ℝ) : ℂ))
      - (((-x - w + d / 2 - lam : ℝ) : ℂ)) * (((x - w - lam : ℝ) : ℂ)) *
        (((2 * x - d - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      - (((-x - w + d / 2 - lam : ℝ) : ℂ)) * (((x - w - lam : ℝ) : ℂ)) *
        (((-x + w + d / 2 - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      - (((-x - w + d / 2 - lam : ℝ) : ℂ)) * (((x + w - lam : ℝ) : ℂ)) *
        (((-x + w + d / 2 - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      - (((x - w - lam : ℝ) : ℂ)) * (((2 * x - d - lam : ℝ) : ℂ)) *
        (((x + w - lam : ℝ) : ℂ)) * (((-x + w + d / 2 - lam : ℝ) : ℂ))
      - (((2 * x - d - lam : ℝ) : ℂ)) * (((x + w - lam : ℝ) : ℂ)) *
        (((-x + w + d / 2 - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      + (((-x - w + d / 2 - lam : ℝ) : ℂ)) * (((x - w - lam : ℝ) : ℂ))
      + (((-x - w + d / 2 - lam : ℝ) : ℂ)) * (((x + w - lam : ℝ) : ℂ))
      + (((-x - w + d / 2 - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      + (((x - w - lam : ℝ) : ℂ)) * (((2 * x - d - lam : ℝ) : ℂ))
      + (((x - w - lam : ℝ) : ℂ)) * (((-x + w + d / 2 - lam : ℝ) : ℂ))
      + (((2 * x - d - lam : ℝ) : ℂ)) * (((x + w - lam : ℝ) : ℂ))
      + (((2 * x - d - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      + (((x + w - lam : ℝ) : ℂ)) * (((-x + w + d / 2 - lam : ℝ) : ℂ))
      + (((-x + w + d / 2 - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      - 2 = ((Qx x d lam : ℝ) : ℂ) := by
    exact_mod_cast hreal
  linear_combination hreal_c'


private noncomputable def blochMat (k₁ k₂ : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  blochMatD k₁ k₂ dVal

private lemma blochMat_det_sub_smul (k₁ k₂ lam : ℝ) :
    (blochMat k₁ k₂ - (lam : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)).det =
      ((Qx (Real.cos (k₁ + Real.pi / 3)) dVal lam - 2 * Real.cos (6 * k₂) : ℝ) : ℂ) :=
  blochMatD_det_sub_smul k₁ k₂ dVal lam

private lemma isHermitian_det_sub_smul_fin6
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.IsHermitian) (μ : ℝ) :
    (A - (μ : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)).det =
      ∏ i : Fin 6, ((hA.eigenvalues₀ i : ℂ) - (μ : ℂ)) := by
  have hspec := hA.spectral_theorem
  set U : Matrix (Fin 6) (Fin 6) ℂ := (hA.eigenvectorUnitary : Matrix (Fin 6) (Fin 6) ℂ)
  have hUU : U * star U = 1 := hA.eigenvectorUnitary.2.2
  have hA_eq : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hspec
  have hdiag_const : Matrix.diagonal (fun _ : Fin 6 => (μ : ℂ)) = (μ : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hsub : A - (μ : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) =
      U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ) - (μ : ℂ)) * star U := by
    conv_lhs => rw [hA_eq]
    have h1 : (μ : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) =
        U * Matrix.diagonal (fun _ : Fin 6 => (μ : ℂ)) * star U := by
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    rfl
  rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU,
    Matrix.det_one, one_mul, Matrix.det_diagonal]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin 6)).symm _ _
    (fun i => by simp [Matrix.IsHermitian.eigenvalues]; rfl)

private lemma det_bloch_real (k₁ k₂ lam : ℝ) (hH : (blochMat k₁ k₂).IsHermitian) :
    ∏ i : Fin 6, (hH.eigenvalues₀ i - lam) =
      Qx (Real.cos (k₁ + Real.pi / 3)) dVal lam - 2 * Real.cos (6 * k₂) := by
  have hc := isHermitian_det_sub_smul_fin6 hH lam
  rw [blochMat_det_sub_smul] at hc
  have hc' : ((∏ i : Fin 6, (hH.eigenvalues₀ i - lam) : ℝ) : ℂ) =
      ((Qx (Real.cos (k₁ + Real.pi / 3)) dVal lam - 2 * Real.cos (6 * k₂) : ℝ) : ℂ) := by
    simpa [Complex.ofReal_prod, Complex.ofReal_sub] using hc.symm
  exact_mod_cast hc'

private lemma det_bloch_neg_m2 (k₁ k₂ : ℝ) (hH : (blochMat k₁ k₂).IsHermitian) :
    ∏ i : Fin 6, (hH.eigenvalues₀ i - (-2)) < 0 := by
  rw [det_bloch_real]
  have hx : |Real.cos (k₁ + Real.pi / 3)| ≤ 1 := Real.abs_cos_le_one _
  have hq := Qx_neg_m2 (Real.cos (k₁ + Real.pi / 3)) hx
  have hcos : -1 ≤ Real.cos (6 * k₂) := Real.neg_one_le_cos _
  linarith

private lemma det_bloch_neg_p04 (k₁ k₂ : ℝ) (hH : (blochMat k₁ k₂).IsHermitian) :
    ∏ i : Fin 6, (hH.eigenvalues₀ i - (1 / 25)) < 0 := by
  rw [det_bloch_real]
  have hx : |Real.cos (k₁ + Real.pi / 3)| ≤ 1 := Real.abs_cos_le_one _
  have hq := Qx_neg_p04 (Real.cos (k₁ + Real.pi / 3)) hx
  have hcos : -1 ≤ Real.cos (6 * k₂) := Real.neg_one_le_cos _
  linarith

private lemma weyl_upper_fin6 {A B : Matrix (Fin 6) (Fin 6) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin 6) :
    hA.eigenvalues₀ k - hB.eigenvalues₀ k ≤ ∑ p : Fin 6, ∑ q : Fin 6, ‖A p q - B p q‖ := by
  let e : Fin 6 ≃ Fin 6 := Fintype.equivOfCardEq (Fintype.card_fin 6)
  let u : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)) := hA.eigenvectorBasis.reindex e.symm
  let v : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)) := hB.eigenvectorBasis.reindex e.symm
  let V : Submodule ℂ (EuclideanSpace ℂ (Fin 6)) :=
    Submodule.span ℂ (Set.range fun i : {i : Fin 6 // i ≤ k} => u i.1)
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin 6)) :=
    Submodule.span ℂ (Set.range fun i : {i : Fin 6 // k ≤ i} => v i.1)
  have hV_dim : Module.finrank ℂ V = Fintype.card {i : Fin 6 // i ≤ k} := by
    apply finrank_span_eq_card
    exact u.toBasis.linearIndependent.comp (fun i : {i : Fin 6 // i ≤ k} => i.1) Subtype.val_injective
  have hW_dim : Module.finrank ℂ W = Fintype.card {i : Fin 6 // k ≤ i} := by
    apply finrank_span_eq_card
    exact v.toBasis.linearIndependent.comp (fun i : {i : Fin 6 // k ≤ i} => i.1) Subtype.val_injective
  have hcard : Fintype.card {i : Fin 6 // i ≤ k} + Fintype.card {i : Fin 6 // k ≤ i} = 7 := by
    fin_cases k <;> decide
  have htot : Module.finrank ℂ (EuclideanSpace ℂ (Fin 6)) = 6 := by simp
  have hinf_pos : 0 < Module.finrank ℂ (V ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin 6))) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V W
    have h2 : Module.finrank ℂ (V ⊔ W : Submodule ℂ (EuclideanSpace ℂ (Fin 6))) ≤ 6 := by
      simpa [htot] using Submodule.finrank_le (V ⊔ W)
    omega
  have hinf_ne : (V ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin 6))) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    omega
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  set w : EuclideanSpace ℂ (Fin 6) := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
  have hwV : w ∈ V := Submodule.smul_mem V _ hx_mem.1
  have hwW : w ∈ W := Submodule.smul_mem W _ hx_mem.2
  have hu_orth : ∀ i : Fin 6, k < i → inner ℂ (u i) w = 0 := by
    intro i hi
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hwV
    · rintro _ ⟨⟨j, hj⟩, rfl⟩
      exact u.orthonormal.2 (ne_of_gt (lt_of_le_of_lt hj hi))
    · simp
    · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
  have hv_orth : ∀ i : Fin 6, i < k → inner ℂ (v i) w = 0 := by
    intro i hi
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hwW
    · rintro _ ⟨⟨j, hj⟩, rfl⟩
      exact v.orthonormal.2 (ne_of_lt (lt_of_lt_of_le hi hj))
    · simp
    · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
  have hquad : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ) (hM : M.IsHermitian)
      (b : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6))),
      (∀ i, M *ᵥ (b i).ofLp = (hM.eigenvalues₀ i : ℂ) • (b i).ofLp) →
      (inner ℂ w (WithLp.toLp 2 (M *ᵥ w.ofLp))).re =
        ∑ i : Fin 6, hM.eigenvalues₀ i * ‖inner ℂ (b i) w‖ ^ 2 := by
    intro M hM b hb
    have hw_exp : w = ∑ i : Fin 6, inner ℂ (b i) w • b i := (b.sum_repr' w).symm
    have hMw : WithLp.toLp 2 (M *ᵥ w.ofLp) =
        ∑ i : Fin 6, (inner ℂ (b i) w * (hM.eigenvalues₀ i : ℂ)) • b i := by
      conv_lhs => rw [hw_exp]
      ext p
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hMw, inner_sum]
    simp only [Complex.re_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hconj : inner ℂ w (b i) = star (inner ℂ (b i) w) := (inner_conj_symm w (b i)).symm
    rw [hconj]
    have hmul : inner ℂ (b i) w * (hM.eigenvalues₀ i : ℂ) * star (inner ℂ (b i) w) =
        ((hM.eigenvalues₀ i * ‖inner ℂ (b i) w‖ ^ 2 : ℝ) : ℂ) := by
      have hnsq : (inner ℂ (b i) w) * star (inner ℂ (b i) w) = ((‖inner ℂ (b i) w‖ ^ 2 : ℝ) : ℂ) := by
        change inner ℂ (b i) w * starRingEnd ℂ (inner ℂ (b i) w) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul]
      linear_combination (hM.eigenvalues₀ i : ℂ) * hnsq
    rw [hmul, Complex.ofReal_re]
  have hAu : ∀ i : Fin 6, A *ᵥ (u i).ofLp = (hA.eigenvalues₀ i : ℂ) • (u i).ofLp := by
    intro i
    have hui : u i = hA.eigenvectorBasis (e i) := by
      simp [u, OrthonormalBasis.reindex_apply]
    rw [hui]
    have h1 := hA.mulVec_eigenvectorBasis (e i)
    have h2 : hA.eigenvalues (e i) = hA.eigenvalues₀ i :=
      congrArg hA.eigenvalues₀ (Equiv.symm_apply_apply e i)
    simpa [h2] using h1
  have hBv : ∀ i : Fin 6, B *ᵥ (v i).ofLp = (hB.eigenvalues₀ i : ℂ) • (v i).ofLp := by
    intro i
    have hvi : v i = hB.eigenvectorBasis (e i) := by
      simp [v, OrthonormalBasis.reindex_apply]
    rw [hvi]
    have h1 := hB.mulVec_eigenvectorBasis (e i)
    have h2 : hB.eigenvalues (e i) = hB.eigenvalues₀ i :=
      congrArg hB.eigenvalues₀ (Equiv.symm_apply_apply e i)
    simpa [h2] using h1
  have hA_lb : hA.eigenvalues₀ k ≤ (inner ℂ w (WithLp.toLp 2 (A *ᵥ w.ofLp))).re := by
    rw [hquad A hA u hAu]
    have hsum1 : ∑ i : Fin 6, ‖inner ℂ (u i) w‖ ^ 2 = 1 := by
      have := u.sum_sq_norm_inner_right w
      rw [hw_norm] at this
      simpa using this
    calc hA.eigenvalues₀ k = ∑ i : Fin 6, hA.eigenvalues₀ k * ‖inner ℂ (u i) w‖ ^ 2 := by
          rw [← Finset.mul_sum, hsum1, mul_one]
      _ ≤ ∑ i : Fin 6, hA.eigenvalues₀ i * ‖inner ℂ (u i) w‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hik : i ≤ k
          · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hik) (sq_nonneg _)
          · rw [hu_orth i (lt_of_not_ge hik), norm_zero, sq, mul_zero, mul_zero, mul_zero]
  have hB_ub : (inner ℂ w (WithLp.toLp 2 (B *ᵥ w.ofLp))).re ≤ hB.eigenvalues₀ k := by
    rw [hquad B hB v hBv]
    have hsum1 : ∑ i : Fin 6, ‖inner ℂ (v i) w‖ ^ 2 = 1 := by
      have := v.sum_sq_norm_inner_right w
      rw [hw_norm] at this
      simpa using this
    calc ∑ i : Fin 6, hB.eigenvalues₀ i * ‖inner ℂ (v i) w‖ ^ 2
        ≤ ∑ i : Fin 6, hB.eigenvalues₀ k * ‖inner ℂ (v i) w‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hki : k ≤ i
          · exact mul_le_mul_of_nonneg_right (hB.eigenvalues₀_antitone hki) (sq_nonneg _)
          · rw [hv_orth i (lt_of_not_ge hki), norm_zero, sq, mul_zero, mul_zero, mul_zero]
      _ = hB.eigenvalues₀ k := by rw [← Finset.mul_sum, hsum1, mul_one]
  have hdiff_eq :
      (inner ℂ w (WithLp.toLp 2 (A *ᵥ w.ofLp))).re - (inner ℂ w (WithLp.toLp 2 (B *ᵥ w.ofLp))).re =
        (inner ℂ w (WithLp.toLp 2 ((A - B) *ᵥ w.ofLp))).re := by
    have hsub : WithLp.toLp 2 ((A - B) *ᵥ w.ofLp) =
        WithLp.toLp 2 (A *ᵥ w.ofLp) - WithLp.toLp 2 (B *ᵥ w.ofLp) := by
      ext p; simp [Matrix.sub_mulVec]
    rw [hsub, inner_sub_right, Complex.sub_re]
  have hbound : (inner ℂ w (WithLp.toLp 2 ((A - B) *ᵥ w.ofLp))).re ≤
      ∑ p : Fin 6, ∑ q : Fin 6, ‖A p q - B p q‖ := by
    calc (inner ℂ w (WithLp.toLp 2 ((A - B) *ᵥ w.ofLp))).re
        ≤ ‖inner ℂ w (WithLp.toLp 2 ((A - B) *ᵥ w.ofLp))‖ := Complex.re_le_norm _
      _ = ‖∑ p : Fin 6, star (w.ofLp p) * ∑ q : Fin 6, (A p q - B p q) * w.ofLp q‖ := by
          congr 1
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Matrix.mulVec, mul_comm]
      _ ≤ ∑ p : Fin 6, ‖star (w.ofLp p) * ∑ q : Fin 6, (A p q - B p q) * w.ofLp q‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p : Fin 6, ∑ q : Fin 6, ‖A p q - B p q‖ := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hwp : ‖w.ofLp p‖ ≤ 1 := by
            simpa [hw_norm] using PiLp.norm_apply_le w p
          calc ‖star (w.ofLp p) * ∑ q : Fin 6, (A p q - B p q) * w.ofLp q‖
              = ‖w.ofLp p‖ * ‖∑ q : Fin 6, (A p q - B p q) * w.ofLp q‖ := by
                rw [norm_mul, norm_star]
            _ ≤ 1 * ‖∑ q : Fin 6, (A p q - B p q) * w.ofLp q‖ :=
                mul_le_mul_of_nonneg_right hwp (norm_nonneg _)
            _ = ‖∑ q : Fin 6, (A p q - B p q) * w.ofLp q‖ := one_mul _
            _ ≤ ∑ q : Fin 6, ‖(A p q - B p q) * w.ofLp q‖ := norm_sum_le _ _
            _ ≤ ∑ q : Fin 6, ‖A p q - B p q‖ := by
                refine Finset.sum_le_sum fun q _ => ?_
                have hwq : ‖w.ofLp q‖ ≤ 1 := by
                  simpa [hw_norm] using PiLp.norm_apply_le w q
                rw [norm_mul]
                exact mul_le_of_le_one_right (norm_nonneg _) hwq
  linarith

private lemma weyl_abs_fin6 {A B : Matrix (Fin 6) (Fin 6) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin 6) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ ∑ p : Fin 6, ∑ q : Fin 6, ‖A p q - B p q‖ := by
  rw [abs_le]
  constructor
  · have h := weyl_upper_fin6 hB hA k
    have hsym : ∑ p : Fin 6, ∑ q : Fin 6, ‖B p q - A p q‖ =
        ∑ p : Fin 6, ∑ q : Fin 6, ‖A p q - B p q‖ := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => norm_sub_rev _ _
    linarith
  · exact weyl_upper_fin6 hA hB k

private lemma blochMat_entry_continuous (k₁ k₂ : ℝ) (p q : Fin 6) :
    Continuous (fun s : ℝ => blochMat ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂) p q) := by
  have hk1 : Continuous (fun s : ℝ => (1 - s) * (-Real.pi / 3) + s * k₁) := by fun_prop
  have hk2 : Continuous (fun s : ℝ => s * k₂) := by fun_prop
  fin_cases p <;> fin_cases q <;>
    simp only [blochMat, blochMatD, diagEntry, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
    fun_prop

private lemma band_path_continuous (k₁ k₂ : ℝ) (j : Fin 6)
    (hH : ∀ a b : ℝ, (blochMat a b).IsHermitian) :
    Continuous (fun s : ℝ => (hH ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂)).eigenvalues₀ j) := by
  rw [Metric.continuous_iff]
  intro s0 ε hε
  have hentry : ∀ p q : Fin 6, ∃ δ > 0, ∀ s : ℝ, |s - s0| < δ →
      ‖blochMat ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂) p q -
        blochMat ((1 - s0) * (-Real.pi / 3) + s0 * k₁) (s0 * k₂) p q‖ < ε / 36 := by
    intro p q
    have hc := Metric.continuous_iff.mp (blochMat_entry_continuous k₁ k₂ p q) s0 (ε / 36) (by positivity)
    simpa [Real.dist_eq, dist_eq_norm] using hc
  choose δ hδ_pos hδ using hentry
  let S : Finset (Fin 6 × Fin 6) := Finset.univ
  have hS : S.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  let δmin : ℝ := S.inf' hS fun pq => δ pq.1 pq.2
  have hδmin_pos : 0 < δmin := by
    rw [Finset.lt_inf'_iff]
    intro pq _; exact hδ_pos pq.1 pq.2
  refine ⟨δmin, hδmin_pos, fun s hs => ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have hle := weyl_abs_fin6
    (hH ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂))
    (hH ((1 - s0) * (-Real.pi / 3) + s0 * k₁) (s0 * k₂)) j
  have hsum : ∑ p : Fin 6, ∑ q : Fin 6,
      ‖blochMat ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂) p q -
        blochMat ((1 - s0) * (-Real.pi / 3) + s0 * k₁) (s0 * k₂) p q‖ <
      ∑ _p : Fin 6, ∑ _q : Fin 6, (ε / 36) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ => ?_
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ => ?_
    have hδle : δmin ≤ δ p q := Finset.inf'_le (fun pq : Fin 6 × Fin 6 => δ pq.1 pq.2) (Finset.mem_univ (p, q))
    exact hδ p q s (lt_of_lt_of_le hs hδle)
  have hconst : ∑ _p : Fin 6, ∑ _q : Fin 6, (ε / 36) = ε := by
    simp; ring
  linarith

private lemma fermi_eigenvalue_bounds (hH0 : (blochMat (-Real.pi / 3) 0).IsHermitian) :
    hH0.eigenvalues₀ (0 : Fin 6).rev < -2 ∧
      -1 < hH0.eigenvalues₀ (1 : Fin 6).rev ∧
      hH0.eigenvalues₀ (1 : Fin 6).rev < -1 / 2 ∧
      (1 / 25 : ℝ) < hH0.eigenvalues₀ (3 : Fin 6).rev := by
  have hd := dVal_bounds
  let f2 : ℝ → ℝ := fun lam => dVal * lam - dVal - 2 * lam ^ 2 + 4
  let f4 : ℝ → ℝ := fun lam =>
    dVal ^ 2 * lam ^ 2 + dVal ^ 2 * lam - 2 * dVal ^ 2 - dVal * lam ^ 3
      - 5 * dVal * lam ^ 2 + 2 * dVal * lam + 4 * dVal - 2 * lam ^ 4 + 20 * lam ^ 2 - 8
  have hdet0 : ∀ lam : ℝ, ∏ i : Fin 6, (hH0.eigenvalues₀ i - lam) = f2 lam * f4 lam / 4 := by
    intro lam
    rw [det_bloch_real]
    have harg1 : (-Real.pi / 3 : ℝ) + Real.pi / 3 = 0 := by ring
    have harg2 : (6 : ℝ) * 0 = 0 := by ring
    rw [harg1, harg2, Real.cos_zero]
    dsimp only [Qx, f2, f4]; ring
  have hf2_cont : Continuous f2 := by fun_prop
  have hf4_cont : Continuous f4 := by fun_prop
  have hr1_ex : ∃ r1 ∈ Set.Ioo (-1 : ℝ) (-1 / 2), f2 r1 = 0 := by
    have h1 : f2 (-1) < 0 := by dsimp only [f2]; nlinarith
    have h2 : 0 < f2 (-1 / 2) := by dsimp only [f2]; nlinarith
    exact intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ -1 / 2) hf2_cont.continuousOn ⟨h1, h2⟩
  have hr2_ex : ∃ r2 ∈ Set.Ioo (1 : ℝ) 2, f2 r2 = 0 := by
    have h1 : 0 < f2 1 := by dsimp only [f2]; nlinarith
    have h2 : f2 2 < 0 := by dsimp only [f2]; nlinarith
    exact intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 2) hf2_cont.continuousOn ⟨h2, h1⟩
  have hs0_ex : ∃ s0 ∈ Set.Ioo (-3 : ℝ) (-2), f4 s0 = 0 := by
    have h1 : f4 (-3) < 0 := by dsimp only [f4]; nlinarith
    have h2 : 0 < f4 (-2) := by dsimp only [f4]; nlinarith
    exact intermediate_value_Ioo (by norm_num : (-3 : ℝ) ≤ -2) hf4_cont.continuousOn ⟨h1, h2⟩
  have hs1_ex : ∃ s1 ∈ Set.Ioo (-1 : ℝ) (-1 / 2), f4 s1 = 0 := by
    have h1 : 0 < f4 (-1) := by dsimp only [f4]; nlinarith
    have h2 : f4 (-1 / 2) < 0 := by dsimp only [f4]; nlinarith
    exact intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ -1 / 2) hf4_cont.continuousOn ⟨h2, h1⟩
  have hs2_ex : ∃ s2 ∈ Set.Ioo (1 / 25 : ℝ) 1, f4 s2 = 0 := by
    have h1 : f4 (1 / 25) < 0 := by dsimp only [f4]; nlinarith
    have h2 : 0 < f4 1 := by dsimp only [f4]; nlinarith
    exact intermediate_value_Ioo (by norm_num : (1 / 25 : ℝ) ≤ 1) hf4_cont.continuousOn ⟨h1, h2⟩
  have hs3_ex : ∃ s3 ∈ Set.Ioo (2 : ℝ) 3, f4 s3 = 0 := by
    have h1 : 0 < f4 2 := by dsimp only [f4]; nlinarith
    have h2 : f4 3 < 0 := by dsimp only [f4]; nlinarith
    exact intermediate_value_Ioo' (by norm_num : (2 : ℝ) ≤ 3) hf4_cont.continuousOn ⟨h2, h1⟩
  rcases hr1_ex with ⟨r1, ⟨hr1_lo, hr1_hi⟩, hr1_eq⟩
  rcases hr2_ex with ⟨r2, ⟨hr2_lo, hr2_hi⟩, hr2_eq⟩
  rcases hs0_ex with ⟨s0, ⟨hs0_lo, hs0_hi⟩, hs0_eq⟩
  rcases hs1_ex with ⟨s1, ⟨hs1_lo, hs1_hi⟩, hs1_eq⟩
  rcases hs2_ex with ⟨s2, ⟨hs2_lo, hs2_hi⟩, hs2_eq⟩
  rcases hs3_ex with ⟨s3, ⟨hs3_lo, hs3_hi⟩, hs3_eq⟩
  open Polynomial in
  have hf2_fac : ∀ lam : ℝ, f2 lam = -2 * (lam - r1) * (lam - r2) := by
    let p : Polynomial ℝ :=
      C (-2) * X ^ 2 + C dVal * X + C (4 - dVal) - C (-2) * (X - C r1) * (X - C r2)
    have hdeg : p.natDegree ≤ 1 := by
      have hp_eq : p = C (dVal - 2 * (r1 + r2)) * X + C (4 - dVal + 2 * r1 * r2) := by
        dsimp only [p]
        simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
        ring
      rw [hp_eq]
      compute_degree!
    have hp_r1 : p.eval r1 = 0 := by
      dsimp only [p]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      dsimp only [f2] at hr1_eq; linarith
    have hp_r2 : p.eval r2 = 0 := by
      dsimp only [p]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      dsimp only [f2] at hr2_eq; linarith
    have hp0 : p = 0 := by
      by_contra hne
      have hcard := Polynomial.card_roots' p
      let S : Finset ℝ := {r1, r2}
      have hS2 : S.card = 2 := Finset.card_pair (by linarith)
      have hle : S.val ≤ p.roots := by
        rw [Multiset.le_iff_subset S.nodup]
        intro a ha
        rw [Polynomial.mem_roots hne]
        have ha' : a ∈ S := ha
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha'
        rcases ha' with rfl | rfl <;> assumption
      have h2le : 2 ≤ p.roots.card := by
        calc 2 = S.val.card := hS2.symm
          _ ≤ p.roots.card := Multiset.card_le_card hle
      omega
    intro lam
    have hev := congrArg (fun q : Polynomial ℝ => q.eval lam) hp0
    dsimp only [p] at hev
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero] at hev
    dsimp only [f2]; linarith
  open Polynomial in
  have hf4_fac : ∀ lam : ℝ, f4 lam = -2 * (lam - s0) * (lam - s1) * (lam - s2) * (lam - s3) := by
    let p : Polynomial ℝ :=
      C (-2) * X ^ 4 + C (-dVal) * X ^ 3 + C (dVal ^ 2 - 5 * dVal + 20) * X ^ 2
        + C (dVal ^ 2 + 2 * dVal) * X + C (-2 * dVal ^ 2 + 4 * dVal - 8)
        - C (-2) * (X - C s0) * (X - C s1) * (X - C s2) * (X - C s3)
    have hdeg : p.natDegree ≤ 3 := by
      have hp_eq : p =
          C (-dVal - 2 * (s0 + s1 + s2 + s3)) * X ^ 3
          + C (dVal ^ 2 - 5 * dVal + 20 + 2 * (s0 * s1 + s0 * s2 + s0 * s3 + s1 * s2 + s1 * s3 + s2 * s3)) * X ^ 2
          + C (dVal ^ 2 + 2 * dVal - 2 * (s0 * s1 * s2 + s0 * s1 * s3 + s0 * s2 * s3 + s1 * s2 * s3)) * X
          + C (-2 * dVal ^ 2 + 4 * dVal - 8 + 2 * s0 * s1 * s2 * s3) := by
        dsimp only [p]
        simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
        ring
      rw [hp_eq]
      compute_degree!
    have hp_ev : ∀ a, f4 a = 0 → (a = s0 ∨ a = s1 ∨ a = s2 ∨ a = s3) → p.eval a = 0 := by
      intro a ha hmem
      dsimp only [p]
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      have hzero : (a - s0) * (a - s1) * (a - s2) * (a - s3) = 0 := by
        rcases hmem with rfl | rfl | rfl | rfl <;> ring
      dsimp only [f4] at ha
      linear_combination ha + 2 * hzero
    have hp0 : p = 0 := by
      by_contra hne
      have hcard := Polynomial.card_roots' p
      let S : Finset ℝ := {s0, s1, s2, s3}
      have hS4 : S.card = 4 := by
        have h01 : s0 ≠ s1 := by linarith
        have h02 : s0 ≠ s2 := by linarith
        have h03 : s0 ≠ s3 := by linarith
        have h12 : s1 ≠ s2 := by linarith
        have h13 : s1 ≠ s3 := by linarith
        have h23 : s2 ≠ s3 := by linarith
        simp [S, h01, h02, h03, h12, h13, h23]
      have hle : S.val ≤ p.roots := by
        rw [Multiset.le_iff_subset S.nodup]
        intro a ha
        rw [Polynomial.mem_roots hne]
        have ha' : a ∈ S := ha
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha'
        rcases ha' with rfl | rfl | rfl | rfl
        · exact hp_ev _ hs0_eq (Or.inl rfl)
        · exact hp_ev _ hs1_eq (Or.inr (Or.inl rfl))
        · exact hp_ev _ hs2_eq (Or.inr (Or.inr (Or.inl rfl)))
        · exact hp_ev _ hs3_eq (Or.inr (Or.inr (Or.inr rfl)))
      have h4le : 4 ≤ p.roots.card := by
        calc 4 = S.val.card := hS4.symm
          _ ≤ p.roots.card := Multiset.card_le_card hle
      omega
    intro lam
    have hev := congrArg (fun q : Polynomial ℝ => q.eval lam) hp0
    dsimp only [p] at hev
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero] at hev
    dsimp only [f4]; linarith
  let eL : List ℝ :=
    [hH0.eigenvalues₀ (0 : Fin 6).rev, hH0.eigenvalues₀ (1 : Fin 6).rev,
     hH0.eigenvalues₀ (2 : Fin 6).rev, hH0.eigenvalues₀ (3 : Fin 6).rev,
     hH0.eigenvalues₀ (4 : Fin 6).rev, hH0.eigenvalues₀ (5 : Fin 6).rev]
  let rL : List ℝ := [s0, min r1 s1, max r1 s1, s2, r2, s3]
  open Polynomial in
  have hpoly_eq : (eL.map fun a => X - C a).prod = (rL.map fun a => X - C a).prod := by
    apply Polynomial.funext
    intro lam
    simp only [eL, rL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      eval_mul, eval_sub, eval_X, eval_C, eval_one, mul_one]
    have hprod_eq : ∏ i : Fin 6, (hH0.eigenvalues₀ i - lam) =
        (lam - hH0.eigenvalues₀ (0 : Fin 6).rev) *
        ((lam - hH0.eigenvalues₀ (1 : Fin 6).rev) *
        ((lam - hH0.eigenvalues₀ (2 : Fin 6).rev) *
        ((lam - hH0.eigenvalues₀ (3 : Fin 6).rev) *
        ((lam - hH0.eigenvalues₀ (4 : Fin 6).rev) *
         (lam - hH0.eigenvalues₀ (5 : Fin 6).rev))))) := by
      rw [Fin.prod_univ_six]
      change (hH0.eigenvalues₀ 0 - lam) * (hH0.eigenvalues₀ 1 - lam) * (hH0.eigenvalues₀ 2 - lam) *
        (hH0.eigenvalues₀ 3 - lam) * (hH0.eigenvalues₀ 4 - lam) * (hH0.eigenvalues₀ 5 - lam) =
        (lam - hH0.eigenvalues₀ 5) * ((lam - hH0.eigenvalues₀ 4) * ((lam - hH0.eigenvalues₀ 3) *
        ((lam - hH0.eigenvalues₀ 2) * ((lam - hH0.eigenvalues₀ 1) * (lam - hH0.eigenvalues₀ 0)))))
      ring
    have hmin_max : (lam - min r1 s1) * (lam - max r1 s1) = (lam - r1) * (lam - s1) := by
      rcases le_total r1 s1 with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]; ring
    rw [← hprod_eq, hdet0 lam, hf2_fac lam, hf4_fac lam]
    linear_combination (lam - s0) * (lam - s2) * (lam - r2) * (lam - s3) * hmin_max.symm
  have hperm : eL.Perm rL := by
    rw [← Multiset.coe_eq_coe]
    have h1 : ((eL.map fun a => Polynomial.X - Polynomial.C a).prod).roots = (eL : Multiset ℝ) := by
      simpa using Polynomial.roots_multiset_prod_X_sub_C (eL : Multiset ℝ)
    have h2 : ((rL.map fun a => Polynomial.X - Polynomial.C a).prod).roots = (rL : Multiset ℝ) := by
      simpa using Polynomial.roots_multiset_prod_X_sub_C (rL : Multiset ℝ)
    rw [← h1, ← h2, hpoly_eq]
  have he_sorted : eL.Pairwise (· ≤ ·) := by
    have h54 : hH0.eigenvalues₀ 5 ≤ hH0.eigenvalues₀ 4 := hH0.eigenvalues₀_antitone (by decide)
    have h43 : hH0.eigenvalues₀ 4 ≤ hH0.eigenvalues₀ 3 := hH0.eigenvalues₀_antitone (by decide)
    have h32 : hH0.eigenvalues₀ 3 ≤ hH0.eigenvalues₀ 2 := hH0.eigenvalues₀_antitone (by decide)
    have h21 : hH0.eigenvalues₀ 2 ≤ hH0.eigenvalues₀ 1 := hH0.eigenvalues₀_antitone (by decide)
    have h10 : hH0.eigenvalues₀ 1 ≤ hH0.eigenvalues₀ 0 := hH0.eigenvalues₀_antitone (by decide)
    change [hH0.eigenvalues₀ 5, hH0.eigenvalues₀ 4, hH0.eigenvalues₀ 3,
      hH0.eigenvalues₀ 2, hH0.eigenvalues₀ 1, hH0.eigenvalues₀ 0].Pairwise (· ≤ ·)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, IsEmpty.forall_iff, forall_const, and_true]
    refine ⟨⟨h54, le_trans h54 h43, le_trans h54 (le_trans h43 h32),
      le_trans h54 (le_trans h43 (le_trans h32 h21)),
      le_trans h54 (le_trans h43 (le_trans h32 (le_trans h21 h10)))⟩,
      ⟨h43, le_trans h43 h32, le_trans h43 (le_trans h32 h21),
      le_trans h43 (le_trans h32 (le_trans h21 h10))⟩,
      ⟨h32, le_trans h32 h21, le_trans h32 (le_trans h21 h10)⟩,
      ⟨h21, le_trans h21 h10⟩, h10⟩
  have hr_sorted : rL.Pairwise (· ≤ ·) := by
    dsimp only [rL]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, IsEmpty.forall_iff, forall_const, and_true]
    refine ⟨⟨le_min (by linarith) (by linarith), le_max_of_le_left (by linarith), by linarith, by linarith, by linarith⟩,
      ⟨min_le_max, min_le_of_left_le (by linarith), min_le_of_left_le (by linarith), min_le_of_left_le (by linarith)⟩,
      ⟨max_le (by linarith) (by linarith), max_le (by linarith) (by linarith), max_le (by linarith) (by linarith)⟩,
      ⟨by linarith, by linarith⟩, by linarith⟩
  have hlist_eq : eL = rL :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) he_sorted hr_sorted
  have he0 : hH0.eigenvalues₀ (0 : Fin 6).rev = s0 := by
    have h := congrArg (fun l => l[0]?) hlist_eq
    dsimp only [eL, rL] at h; injection h
  have he1 : hH0.eigenvalues₀ (1 : Fin 6).rev = min r1 s1 := by
    have h := congrArg (fun l => l[1]?) hlist_eq
    dsimp only [eL, rL] at h; injection h
  have he3 : hH0.eigenvalues₀ (3 : Fin 6).rev = s2 := by
    have h := congrArg (fun l => l[3]?) hlist_eq
    dsimp only [eL, rL] at h; injection h
  refine ⟨by linarith, ?_, ?_, by linarith⟩
  · rw [he1]; exact lt_min hr1_lo hs1_lo
  · rw [he1]; exact lt_of_le_of_lt (min_le_left _ _) hr1_hi

private lemma det_blochD_real (k₁ k₂ d lam : ℝ) (hH : (blochMatD k₁ k₂ d).IsHermitian) :
    ∏ i : Fin 6, (hH.eigenvalues₀ i - lam) =
      Qx (Real.cos (k₁ + Real.pi / 3)) d lam - 2 * Real.cos (6 * k₂) := by
  have hc := isHermitian_det_sub_smul_fin6 hH lam
  rw [blochMatD_det_sub_smul] at hc
  have hc' : ((∏ i : Fin 6, (hH.eigenvalues₀ i - lam) : ℝ) : ℂ) =
      ((Qx (Real.cos (k₁ + Real.pi / 3)) d lam - 2 * Real.cos (6 * k₂) : ℝ) : ℂ) := by
    conv_lhs => simp only [Complex.ofReal_prod, Complex.ofReal_sub]
    exact hc.symm
  exact Complex.ofReal_injective hc'

private lemma blochMatD_isHermitian (a b d : ℝ) : (blochMatD a b d).IsHermitian := by
  have realEntry (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  change Matrix.conjTranspose (blochMatD a b d) = blochMatD a b d
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [blochMatD, Matrix.conjTranspose_apply, realEntry]

private lemma blochMat_isHermitian (a b : ℝ) : (blochMat a b).IsHermitian :=
  blochMatD_isHermitian a b dVal

private noncomputable def muVal : ℝ := -dVal ^ 2 / 8 + dVal - 2

private lemma muVal_bounds : (-84 / 100 : ℝ) < muVal ∧ muVal < (-83 / 100 : ℝ) := by
  have hd := dVal_bounds
  dsimp only [muVal]
  constructor <;> nlinarith

private lemma fermi_mu_eq (hH0 : (blochMat (-Real.pi / 3) 0).IsHermitian) :
    hH0.eigenvalues₀ (0 : Fin 6).rev < -2 ∧
      hH0.eigenvalues₀ (1 : Fin 6).rev = muVal ∧
      hH0.eigenvalues₀ (2 : Fin 6).rev = muVal ∧
      (1 / 25 : ℝ) < hH0.eigenvalues₀ (3 : Fin 6).rev := by
  have hd := dVal_bounds
  have hc := dVal_cubic
  have hmu := muVal_bounds
  let f2 : ℝ → ℝ := fun lam => dVal * lam - dVal - 2 * lam ^ 2 + 4
  let f4 : ℝ → ℝ := fun lam =>
    dVal ^ 2 * lam ^ 2 + dVal ^ 2 * lam - 2 * dVal ^ 2 - dVal * lam ^ 3
      - 5 * dVal * lam ^ 2 + 2 * dVal * lam + 4 * dVal - 2 * lam ^ 4 + 20 * lam ^ 2 - 8
  have hdet0 : ∀ lam : ℝ, ∏ i : Fin 6, (hH0.eigenvalues₀ i - lam) = f2 lam * f4 lam / 4 := by
    intro lam
    rw [det_bloch_real]
    have harg1 : (-Real.pi / 3 : ℝ) + Real.pi / 3 = 0 := by ring
    have harg2 : (6 : ℝ) * 0 = 0 := by ring
    rw [harg1, harg2, Real.cos_zero]
    dsimp only [Qx, f2, f4]; ring
  have hf2_mu : f2 muVal = 0 := by
    dsimp only [f2, muVal]
    linear_combination (1 / 8 - dVal / 32) * hc
  have hf4_mu : f4 muVal = 0 := by
    dsimp only [f4, muVal]
    linear_combination (-dVal ^ 5 / 2048 + 7 * dVal ^ 4 / 512 - dVal ^ 3 / 8
      + 7 * dVal ^ 2 / 16 - 3 * dVal / 8 - 5 / 4) * hc
  have hf2_cont : Continuous f2 := by fun_prop
  have hf4_cont : Continuous f4 := by fun_prop
  have hr2_ex : ∃ r2 ∈ Set.Ioo (1 : ℝ) 2, f2 r2 = 0 := by
    have h1 : 0 < f2 1 := by dsimp only [f2]; nlinarith
    have h2 : f2 2 < 0 := by dsimp only [f2]; nlinarith
    exact intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 2) hf2_cont.continuousOn ⟨h2, h1⟩
  have hs0_ex : ∃ s0 ∈ Set.Ioo (-3 : ℝ) (-2), f4 s0 = 0 := by
    have h1 : f4 (-3) < 0 := by dsimp only [f4]; nlinarith
    have h2 : 0 < f4 (-2) := by dsimp only [f4]; nlinarith
    exact intermediate_value_Ioo (by norm_num : (-3 : ℝ) ≤ -2) hf4_cont.continuousOn ⟨h1, h2⟩
  have hs2_ex : ∃ s2 ∈ Set.Ioo (1 / 25 : ℝ) 1, f4 s2 = 0 := by
    have h1 : f4 (1 / 25) < 0 := by dsimp only [f4]; nlinarith
    have h2 : 0 < f4 1 := by dsimp only [f4]; nlinarith
    exact intermediate_value_Ioo (by norm_num : (1 / 25 : ℝ) ≤ 1) hf4_cont.continuousOn ⟨h1, h2⟩
  have hs3_ex : ∃ s3 ∈ Set.Ioo (2 : ℝ) 3, f4 s3 = 0 := by
    have h1 : 0 < f4 2 := by dsimp only [f4]; nlinarith
    have h2 : f4 3 < 0 := by dsimp only [f4]; nlinarith
    exact intermediate_value_Ioo' (by norm_num : (2 : ℝ) ≤ 3) hf4_cont.continuousOn ⟨h2, h1⟩
  rcases hr2_ex with ⟨r2, ⟨hr2_lo, hr2_hi⟩, hr2_eq⟩
  rcases hs0_ex with ⟨s0, ⟨hs0_lo, hs0_hi⟩, hs0_eq⟩
  rcases hs2_ex with ⟨s2, ⟨hs2_lo, hs2_hi⟩, hs2_eq⟩
  rcases hs3_ex with ⟨s3, ⟨hs3_lo, hs3_hi⟩, hs3_eq⟩
  open Polynomial in
  have hf2_fac : ∀ lam : ℝ, f2 lam = -2 * (lam - muVal) * (lam - r2) := by
    let p : Polynomial ℝ :=
      C (-2) * X ^ 2 + C dVal * X + C (4 - dVal) - C (-2) * (X - C muVal) * (X - C r2)
    have hdeg : p.natDegree ≤ 1 := by
      have hp_eq : p = C (dVal - 2 * (muVal + r2)) * X + C (4 - dVal + 2 * muVal * r2) := by
        dsimp only [p]
        simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
        ring
      rw [hp_eq]
      compute_degree!
    have hp_r1 : p.eval muVal = 0 := by
      dsimp only [p]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      dsimp only [f2] at hf2_mu; linarith
    have hp_r2 : p.eval r2 = 0 := by
      dsimp only [p]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      dsimp only [f2] at hr2_eq; linarith
    have hp0 : p = 0 := by
      by_contra hne
      have hcard := Polynomial.card_roots' p
      let S : Finset ℝ := {muVal, r2}
      have hS2 : S.card = 2 := Finset.card_pair (by linarith)
      have hle : S.val ≤ p.roots := by
        rw [Multiset.le_iff_subset S.nodup]
        intro a ha
        rw [Polynomial.mem_roots hne]
        have ha' : a ∈ S := ha
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha'
        rcases ha' with rfl | rfl <;> assumption
      have h2le : 2 ≤ p.roots.card := by
        calc 2 = S.val.card := hS2.symm
          _ ≤ p.roots.card := Multiset.card_le_card hle
      omega
    intro lam
    have hev := congrArg (fun q : Polynomial ℝ => q.eval lam) hp0
    dsimp only [p] at hev
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero] at hev
    dsimp only [f2]; linarith
  open Polynomial in
  have hf4_fac : ∀ lam : ℝ, f4 lam = -2 * (lam - s0) * (lam - muVal) * (lam - s2) * (lam - s3) := by
    let p : Polynomial ℝ :=
      C (-2) * X ^ 4 + C (-dVal) * X ^ 3 + C (dVal ^ 2 - 5 * dVal + 20) * X ^ 2
        + C (dVal ^ 2 + 2 * dVal) * X + C (-2 * dVal ^ 2 + 4 * dVal - 8)
        - C (-2) * (X - C s0) * (X - C muVal) * (X - C s2) * (X - C s3)
    have hdeg : p.natDegree ≤ 3 := by
      have hp_eq : p =
          C (-dVal - 2 * (s0 + muVal + s2 + s3)) * X ^ 3
          + C (dVal ^ 2 - 5 * dVal + 20 + 2 * (s0 * muVal + s0 * s2 + s0 * s3 + muVal * s2 + muVal * s3 + s2 * s3)) * X ^ 2
          + C (dVal ^ 2 + 2 * dVal - 2 * (s0 * muVal * s2 + s0 * muVal * s3 + s0 * s2 * s3 + muVal * s2 * s3)) * X
          + C (-2 * dVal ^ 2 + 4 * dVal - 8 + 2 * s0 * muVal * s2 * s3) := by
        dsimp only [p]
        simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
        ring
      rw [hp_eq]
      compute_degree!
    have hp_ev : ∀ a, f4 a = 0 → (a = s0 ∨ a = muVal ∨ a = s2 ∨ a = s3) → p.eval a = 0 := by
      intro a ha hmem
      dsimp only [p]
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      have hzero : (a - s0) * (a - muVal) * (a - s2) * (a - s3) = 0 := by
        rcases hmem with rfl | rfl | rfl | rfl <;> ring
      dsimp only [f4] at ha
      linear_combination ha + 2 * hzero
    have hp0 : p = 0 := by
      by_contra hne
      have hcard := Polynomial.card_roots' p
      let S : Finset ℝ := {s0, muVal, s2, s3}
      have hS4 : S.card = 4 := by
        have h01 : s0 ≠ muVal := by linarith
        have h02 : s0 ≠ s2 := by linarith
        have h03 : s0 ≠ s3 := by linarith
        have h12 : muVal ≠ s2 := by linarith
        have h13 : muVal ≠ s3 := by linarith
        have h23 : s2 ≠ s3 := by linarith
        simp [S, h01, h02, h03, h12, h13, h23]
      have hle : S.val ≤ p.roots := by
        rw [Multiset.le_iff_subset S.nodup]
        intro a ha
        rw [Polynomial.mem_roots hne]
        have ha' : a ∈ S := ha
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha'
        rcases ha' with rfl | rfl | rfl | rfl
        · exact hp_ev _ hs0_eq (Or.inl rfl)
        · exact hp_ev _ hf4_mu (Or.inr (Or.inl rfl))
        · exact hp_ev _ hs2_eq (Or.inr (Or.inr (Or.inl rfl)))
        · exact hp_ev _ hs3_eq (Or.inr (Or.inr (Or.inr rfl)))
      have h4le : 4 ≤ p.roots.card := by
        calc 4 = S.val.card := hS4.symm
          _ ≤ p.roots.card := Multiset.card_le_card hle
      omega
    intro lam
    have hev := congrArg (fun q : Polynomial ℝ => q.eval lam) hp0
    dsimp only [p] at hev
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero] at hev
    dsimp only [f4]; linarith
  let eL : List ℝ :=
    [hH0.eigenvalues₀ (0 : Fin 6).rev, hH0.eigenvalues₀ (1 : Fin 6).rev,
     hH0.eigenvalues₀ (2 : Fin 6).rev, hH0.eigenvalues₀ (3 : Fin 6).rev,
     hH0.eigenvalues₀ (4 : Fin 6).rev, hH0.eigenvalues₀ (5 : Fin 6).rev]
  let rL : List ℝ := [s0, muVal, muVal, s2, r2, s3]
  open Polynomial in
  have hpoly_eq : (eL.map fun a => X - C a).prod = (rL.map fun a => X - C a).prod := by
    apply Polynomial.funext
    intro lam
    simp only [eL, rL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      eval_mul, eval_sub, eval_X, eval_C, mul_one]
    have hprod_eq : ∏ i : Fin 6, (hH0.eigenvalues₀ i - lam) =
        (lam - hH0.eigenvalues₀ (0 : Fin 6).rev) *
        ((lam - hH0.eigenvalues₀ (1 : Fin 6).rev) *
        ((lam - hH0.eigenvalues₀ (2 : Fin 6).rev) *
        ((lam - hH0.eigenvalues₀ (3 : Fin 6).rev) *
        ((lam - hH0.eigenvalues₀ (4 : Fin 6).rev) *
         (lam - hH0.eigenvalues₀ (5 : Fin 6).rev))))) := by
      rw [Fin.prod_univ_six]
      change (hH0.eigenvalues₀ 0 - lam) * (hH0.eigenvalues₀ 1 - lam) * (hH0.eigenvalues₀ 2 - lam) *
        (hH0.eigenvalues₀ 3 - lam) * (hH0.eigenvalues₀ 4 - lam) * (hH0.eigenvalues₀ 5 - lam) =
        (lam - hH0.eigenvalues₀ 5) * ((lam - hH0.eigenvalues₀ 4) * ((lam - hH0.eigenvalues₀ 3) *
        ((lam - hH0.eigenvalues₀ 2) * ((lam - hH0.eigenvalues₀ 1) * (lam - hH0.eigenvalues₀ 0)))))
      ring
    rw [← hprod_eq, hdet0 lam, hf2_fac lam, hf4_fac lam]
    ring
  have hperm : eL.Perm rL := by
    rw [← Multiset.coe_eq_coe]
    have h1 : ((eL.map fun a => Polynomial.X - Polynomial.C a).prod).roots = (eL : Multiset ℝ) := by
      simpa using Polynomial.roots_multiset_prod_X_sub_C (eL : Multiset ℝ)
    have h2 : ((rL.map fun a => Polynomial.X - Polynomial.C a).prod).roots = (rL : Multiset ℝ) := by
      simpa using Polynomial.roots_multiset_prod_X_sub_C (rL : Multiset ℝ)
    rw [← h1, ← h2, hpoly_eq]
  have he_sorted : eL.Pairwise (· ≤ ·) := by
    have h54 : hH0.eigenvalues₀ 5 ≤ hH0.eigenvalues₀ 4 := hH0.eigenvalues₀_antitone (by decide)
    have h43 : hH0.eigenvalues₀ 4 ≤ hH0.eigenvalues₀ 3 := hH0.eigenvalues₀_antitone (by decide)
    have h32 : hH0.eigenvalues₀ 3 ≤ hH0.eigenvalues₀ 2 := hH0.eigenvalues₀_antitone (by decide)
    have h21 : hH0.eigenvalues₀ 2 ≤ hH0.eigenvalues₀ 1 := hH0.eigenvalues₀_antitone (by decide)
    have h10 : hH0.eigenvalues₀ 1 ≤ hH0.eigenvalues₀ 0 := hH0.eigenvalues₀_antitone (by decide)
    change [hH0.eigenvalues₀ 5, hH0.eigenvalues₀ 4, hH0.eigenvalues₀ 3,
      hH0.eigenvalues₀ 2, hH0.eigenvalues₀ 1, hH0.eigenvalues₀ 0].Pairwise (· ≤ ·)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, IsEmpty.forall_iff, forall_const, and_true]
    refine ⟨⟨h54, le_trans h54 h43, le_trans h54 (le_trans h43 h32),
      le_trans h54 (le_trans h43 (le_trans h32 h21)),
      le_trans h54 (le_trans h43 (le_trans h32 (le_trans h21 h10)))⟩,
      ⟨h43, le_trans h43 h32, le_trans h43 (le_trans h32 h21),
      le_trans h43 (le_trans h32 (le_trans h21 h10))⟩,
      ⟨h32, le_trans h32 h21, le_trans h32 (le_trans h21 h10)⟩,
      ⟨h21, le_trans h21 h10⟩, h10⟩
  have hr_sorted : rL.Pairwise (· ≤ ·) := by
    dsimp only [rL]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, IsEmpty.forall_iff, forall_const, and_true]
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by linarith⟩
  have hlist_eq : eL = rL :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) he_sorted hr_sorted
  have he0 : hH0.eigenvalues₀ (0 : Fin 6).rev = s0 := by
    have h := congrArg (fun l => l[0]?) hlist_eq
    dsimp only [eL, rL] at h; injection h
  have he1 : hH0.eigenvalues₀ (1 : Fin 6).rev = muVal := by
    have h := congrArg (fun l => l[1]?) hlist_eq
    dsimp only [eL, rL] at h; injection h
  have he2 : hH0.eigenvalues₀ (2 : Fin 6).rev = muVal := by
    have h := congrArg (fun l => l[2]?) hlist_eq
    dsimp only [eL, rL] at h; injection h
  have he3 : hH0.eigenvalues₀ (3 : Fin 6).rev = s2 := by
    have h := congrArg (fun l => l[3]?) hlist_eq
    dsimp only [eL, rL] at h; injection h
  exact ⟨by linarith, he1, he2, by linarith⟩

private lemma band0_band3_zero_mass (k₁ k₂ : ℝ) :
    (blochMat_isHermitian k₁ k₂).eigenvalues₀ (0 : Fin 6).rev < -2 ∧
      (1 / 25 : ℝ) < (blochMat_isHermitian k₁ k₂).eigenvalues₀ (3 : Fin 6).rev := by
  obtain ⟨h0_lt, _, _, h3_gt⟩ := fermi_mu_eq (blochMat_isHermitian (-Real.pi / 3) 0)
  constructor
  · by_contra hge
    have hge' : -2 ≤ (blochMat_isHermitian k₁ k₂).eigenvalues₀ (0 : Fin 6).rev := not_lt.mp hge
    let g : ℝ → ℝ := fun s =>
      (blochMat_isHermitian ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂)).eigenvalues₀ (0 : Fin 6).rev
    have hg_cont : Continuous g := band_path_continuous k₁ k₂ (0 : Fin 6).rev blochMat_isHermitian
    have hg0 : g 0 = (blochMat_isHermitian (-Real.pi / 3) 0).eigenvalues₀ (0 : Fin 6).rev := by
      dsimp only [g]; congr 2 <;> ring
    have hg1 : g 1 = (blochMat_isHermitian k₁ k₂).eigenvalues₀ (0 : Fin 6).rev := by
      dsimp only [g]; congr 2 <;> ring
    have hmem : (-2 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨by linarith, by linarith⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn hmem
    have hneg := det_bloch_neg_m2 ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂)
      (blochMat_isHermitian ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂))
    have hzero : ∏ i : Fin 6,
        ((blochMat_isHermitian ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂)).eigenvalues₀ i - (-2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 6).rev) (by dsimp only [g] at hs; linarith)
    linarith
  · by_contra hle
    have hle' : (blochMat_isHermitian k₁ k₂).eigenvalues₀ (3 : Fin 6).rev ≤ 1 / 25 := not_lt.mp hle
    let g : ℝ → ℝ := fun s =>
      (blochMat_isHermitian ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂)).eigenvalues₀ (3 : Fin 6).rev
    have hg_cont : Continuous g := band_path_continuous k₁ k₂ (3 : Fin 6).rev blochMat_isHermitian
    have hg0 : g 0 = (blochMat_isHermitian (-Real.pi / 3) 0).eigenvalues₀ (3 : Fin 6).rev := by
      dsimp only [g]; congr 2 <;> ring
    have hg1 : g 1 = (blochMat_isHermitian k₁ k₂).eigenvalues₀ (3 : Fin 6).rev := by
      dsimp only [g]; congr 2 <;> ring
    have hmem : (1 / 25 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨by linarith, by linarith⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn hmem
    have hneg := det_bloch_neg_p04 ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂)
      (blochMat_isHermitian ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂))
    have hzero : ∏ i : Fin 6,
        ((blochMat_isHermitian ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂)).eigenvalues₀ i - (1 / 25)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 6).rev) (by dsimp only [g] at hs; linarith)
    linarith

private lemma weyl_mass_shift (k₁ k₂ m : ℝ) (j : Fin 6) :
    |(blochMatD_isHermitian k₁ k₂ (dVal + m)).eigenvalues₀ j -
      (blochMat_isHermitian k₁ k₂).eigenvalues₀ j| ≤ 2 * |m| := by
  have hle := weyl_abs_fin6 (blochMatD_isHermitian k₁ k₂ (dVal + m)) (blochMat_isHermitian k₁ k₂) j
  have hsub_real (a b : ℝ) : ‖((a : ℂ) - (b : ℂ))‖ = |a - b| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h0 : ‖(((diagEntry k₁ 0 + (dVal + m) / 2 : ℝ) : ℂ) - ((diagEntry k₁ 0 + dVal / 2 : ℝ) : ℂ))‖ = |m| / 2 := by
    rw [hsub_real]
    have : diagEntry k₁ 0 + (dVal + m) / 2 - (diagEntry k₁ 0 + dVal / 2) = m / 2 := by ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : ‖(((diagEntry k₁ 2 - (dVal + m) : ℝ) : ℂ) - ((diagEntry k₁ 2 - dVal : ℝ) : ℂ))‖ = |m| := by
    rw [hsub_real]
    have : diagEntry k₁ 2 - (dVal + m) - (diagEntry k₁ 2 - dVal) = -m := by ring
    rw [this, abs_neg]
  have h4 : ‖(((diagEntry k₁ 4 + (dVal + m) / 2 : ℝ) : ℂ) - ((diagEntry k₁ 4 + dVal / 2 : ℝ) : ℂ))‖ = |m| / 2 := by
    rw [hsub_real]
    have : diagEntry k₁ 4 + (dVal + m) / 2 - (diagEntry k₁ 4 + dVal / 2) = m / 2 := by ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hentry : ∀ p q : Fin 6,
      ‖blochMatD k₁ k₂ (dVal + m) p q - blochMat k₁ k₂ p q‖ =
        if p = 0 ∧ q = 0 then |m| / 2
        else if p = 2 ∧ q = 2 then |m|
        else if p = 4 ∧ q = 4 then |m| / 2
        else 0 := by
    intro p q
    fin_cases p <;> fin_cases q
    all_goals
      dsimp only [blochMat, blochMatD, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons]
      first | exact h0 | exact h2 | exact h4 | (rw [sub_self, norm_zero]; rfl) | simp [h0, h2, h4]
  have hsum : ∑ p : Fin 6, ∑ q : Fin 6, ‖blochMatD k₁ k₂ (dVal + m) p q - blochMat k₁ k₂ p q‖ = 2 * |m| := by
    simp_rw [hentry]
    simp only [Fin.sum_univ_six]
    norm_num; ring
  linarith

private lemma eig_abs_bound (k₁ k₂ m : ℝ) (hm : |m| ≤ 1 / 1000) (j : Fin 6) :
    |(blochMatD_isHermitian k₁ k₂ (dVal + m)).eigenvalues₀ j| ≤ 54 := by
  have h0 : (0 : Matrix (Fin 6) (Fin 6) ℂ).IsHermitian := Matrix.isHermitian_zero
  have hle := weyl_abs_fin6 (blochMatD_isHermitian k₁ k₂ (dVal + m)) h0 j
  have h0eig : h0.eigenvalues₀ j = 0 := by
    let e : Fin (Fintype.card (Fin 6)) ≃ Fin 6 := Fintype.equivOfCardEq (Fintype.card_fin 6)
    have hspec := h0.mulVec_eigenvectorBasis (e j)
    have hzero : (0 : Matrix (Fin 6) (Fin 6) ℂ) *ᵥ (h0.eigenvectorBasis (e j)).ofLp = 0 := by simp
    rw [hzero] at hspec
    have hne : (h0.eigenvectorBasis (e j)).ofLp ≠ 0 := by
      intro h
      have hn := h0.eigenvectorBasis.orthonormal.1 (e j)
      have hlp : h0.eigenvectorBasis (e j) = 0 := by ext i; exact congrFun h i
      rw [hlp, norm_zero] at hn; norm_num at hn
    have hreal : h0.eigenvalues (e j) = 0 := by
      rcases smul_eq_zero.mp hspec.symm with h1 | h2
      · exact h1
      · exact absurd h2 hne
    have heq : h0.eigenvalues (e j) = h0.eigenvalues₀ j :=
      congrArg h0.eigenvalues₀ (Equiv.symm_apply_apply e j)
    rw [← heq]; exact hreal
  rw [h0eig, sub_zero] at hle
  have hd := dVal_bounds
  have hdiag : ∀ r : ℕ, |diagEntry k₁ r| ≤ 2 := by
    intro r; dsimp only [diagEntry]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_cos_le_one (k₁ - (r : ℝ) * Real.pi / 3)]
  have hphase : ‖-Complex.exp (((6 * k₂ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
  have hsphase : ‖star (-Complex.exp (((6 * k₂ : ℝ) : ℂ) * Complex.I))‖ = 1 := by
    rw [norm_star, hphase]
  have hm1 := (abs_le.mp hm).1; have hm2 := (abs_le.mp hm).2
  have h0b : ‖((diagEntry k₁ 0 + (dVal + m) / 2 : ℝ) : ℂ)‖ ≤ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; have := abs_le.mp (hdiag 0); constructor <;> linarith
  have h1b : ‖((diagEntry k₁ 1 : ℝ) : ℂ)‖ ≤ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hdiag 1]
  have h2b : ‖((diagEntry k₁ 2 - (dVal + m) : ℝ) : ℂ)‖ ≤ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; have := abs_le.mp (hdiag 2); constructor <;> linarith
  have h3b : ‖((diagEntry k₁ 3 : ℝ) : ℂ)‖ ≤ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hdiag 3]
  have h4b : ‖((diagEntry k₁ 4 + (dVal + m) / 2 : ℝ) : ℂ)‖ ≤ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; have := abs_le.mp (hdiag 4); constructor <;> linarith
  have h5b : ‖((diagEntry k₁ 5 : ℝ) : ℂ)‖ ≤ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hdiag 5]
  have hentry : ∀ p q : Fin 6, ‖blochMatD k₁ k₂ (dVal + m) p q - (0 : Matrix (Fin 6) (Fin 6) ℂ) p q‖ ≤ (if p = q then 4 else 1) := by
    intro p q
    rw [Matrix.zero_apply, sub_zero]
    fin_cases p <;> fin_cases q
    all_goals
      dsimp only [blochMatD, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons]
      first | exact h0b | exact h1b | exact h2b | exact h3b | exact h4b | exact h5b
            | (simp [hphase, hsphase, show ‖Complex.exp (6 * (k₂ : ℂ) * Complex.I)‖ = 1 by rw [show (6 : ℂ) * (k₂ : ℂ) * Complex.I = ((6 * k₂ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]])
  have hsum : ∑ p : Fin 6, ∑ q : Fin 6, ‖blochMatD k₁ k₂ (dVal + m) p q - (0 : Matrix (Fin 6) (Fin 6) ℂ) p q‖ ≤ 54 := by
    have hle1 : ∑ p : Fin 6, ∑ q : Fin 6, ‖blochMatD k₁ k₂ (dVal + m) p q - (0 : Matrix (Fin 6) (Fin 6) ℂ) p q‖ ≤
        ∑ p : Fin 6, ∑ q : Fin 6, (if p = q then (4 : ℝ) else 1) :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hentry p q
    have hval : ∑ p : Fin 6, ∑ q : Fin 6, (if p = q then (4 : ℝ) else 1) = 54 := by
      simp only [Fin.sum_univ_six]; norm_num
    linarith
  exact le_trans hle hsum

private noncomputable def P0 (x : ℝ) : ℝ :=
  64 * x ^ 5 - 48 * x ^ 4 * dVal + 64 * x ^ 4 + 12 * x ^ 3 * dVal ^ 2 - 96 * x ^ 3 * dVal + 64 * x ^ 3
    + 8 * x ^ 2 * dVal ^ 2 + 4 * x ^ 2 * dVal - 10 * x * dVal ^ 2 + 76 * x * dVal - 84 * x
    - 4 * dVal ^ 2 + 16 * dVal - 12

private noncomputable def P1 (x : ℝ) : ℝ :=
  -48 * x ^ 4 + 3 * x ^ 3 * dVal ^ 2 - 3 * x ^ 2 * dVal ^ 2 + 24 * x ^ 2 * dVal + 12 * x ^ 2
    - 27 * x * dVal ^ 2 / 4 + 24 * x * dVal - 36 * x - 6 * dVal + 6

private noncomputable def P2 (x : ℝ) : ℝ :=
  12 * x ^ 3 - 3 * x ^ 2 * dVal ^ 2 / 4 - 3 * x * dVal ^ 2 / 4 - 12 * x + 3 * dVal ^ 2 / 16 - 3 * dVal / 2

private noncomputable def P3 (x : ℝ) : ℝ :=
  -2 * x ^ 2 - 2 * x - 1 / 2

private noncomputable def r2Val : ℝ := 3 * dVal ^ 2 / 8 - 21 * dVal / 8 + 6

private noncomputable def r3Val : ℝ := 3 * dVal ^ 2 / 32 - dVal / 2 + 3 / 2

private lemma P0_ge_half (x : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) : (1 / 2 : ℝ) ≤ P0 x := by
  have hd := dVal_bounds
  by_cases h1 : x ≤ -1 / 2
  · set s : ℝ := -2 * x - 1
    set t : ℝ := 2 * x + 2
    have hs : 0 ≤ s := by dsimp only [s]; linarith
    have ht : 0 ≤ t := by dsimp only [t]; linarith
    have hid : P0 x - 1 / 2 =
        (3 * dVal ^ 2 / 2 - 12 * dVal + 47 / 2) * t ^ 5
        + (12 * dVal ^ 2 - 72 * dVal + 283 / 2) * s * t ^ 4
        + (61 * dVal ^ 2 / 2 - 149 * dVal + 311) * s ^ 2 * t ^ 3
        + (33 * dVal ^ 2 - 135 * dVal + 307) * s ^ 3 * t ^ 2
        + (15 * dVal ^ 2 - 54 * dVal + 247 / 2) * s ^ 4 * t
        + (2 * dVal ^ 2 - 8 * dVal + 15 / 2) * s ^ 5 := by
      dsimp only [P0, s, t]; ring
    have hc0 : 0 ≤ 3 * dVal ^ 2 / 2 - 12 * dVal + 47 / 2 := by nlinarith only [hd.1, hd.2]
    have hc1 : 0 ≤ 12 * dVal ^ 2 - 72 * dVal + 283 / 2 := by nlinarith only [hd.1, hd.2]
    have hc2 : 0 ≤ 61 * dVal ^ 2 / 2 - 149 * dVal + 311 := by nlinarith only [hd.1, hd.2]
    have hc3 : 0 ≤ 33 * dVal ^ 2 - 135 * dVal + 307 := by nlinarith only [hd.1, hd.2]
    have hc4 : 0 ≤ 15 * dVal ^ 2 - 54 * dVal + 247 / 2 := by nlinarith only [hd.1, hd.2]
    have hc5 : 0 ≤ 2 * dVal ^ 2 - 8 * dVal + 15 / 2 := by nlinarith only [hd.1, hd.2]
    have hpos : 0 ≤ P0 x - 1 / 2 := by rw [hid]; positivity
    linarith
  · by_cases h2 : x ≤ 0
    · set s : ℝ := -2 * x
      set t : ℝ := 2 * x + 1
      have hs : 0 ≤ s := by dsimp only [s]; linarith
      have ht : 0 ≤ t := by dsimp only [t]; linarith
      have hid : P0 x - 1 / 2 =
          (-4 * dVal ^ 2 + 16 * dVal - 25 / 2) * t ^ 5
          + (-15 * dVal ^ 2 + 42 * dVal - 41 / 2) * s * t ^ 4
          + (-18 * dVal ^ 2 + 9 * dVal + 43) * s ^ 2 * t ^ 3
          + (-11 * dVal ^ 2 / 2 - 53 * dVal + 119) * s ^ 3 * t ^ 2
          + (3 * dVal ^ 2 - 48 * dVal + 187 / 2) * s ^ 4 * t
          + (3 * dVal ^ 2 / 2 - 12 * dVal + 47 / 2) * s ^ 5 := by
        dsimp only [P0, s, t]; ring
      have hc0 : 0 ≤ -4 * dVal ^ 2 + 16 * dVal - 25 / 2 := by nlinarith only [hd.1, hd.2]
      have hc1 : 0 ≤ -15 * dVal ^ 2 + 42 * dVal - 41 / 2 := by nlinarith only [hd.1, hd.2]
      have hc2 : 0 ≤ -18 * dVal ^ 2 + 9 * dVal + 43 := by nlinarith only [hd.1, hd.2]
      have hc3 : 0 ≤ -11 * dVal ^ 2 / 2 - 53 * dVal + 119 := by nlinarith only [hd.1, hd.2]
      have hc4 : 0 ≤ 3 * dVal ^ 2 - 48 * dVal + 187 / 2 := by nlinarith only [hd.1, hd.2]
      have hc5 : 0 ≤ 3 * dVal ^ 2 / 2 - 12 * dVal + 47 / 2 := by nlinarith only [hd.1, hd.2]
      have hpos : 0 ≤ P0 x - 1 / 2 := by rw [hid]; positivity
      linarith
    · by_cases h3 : x ≤ 1 / 2
      · set s : ℝ := 1 - 2 * x
        set t : ℝ := 2 * x
        have hs : 0 ≤ s := by dsimp only [s]; linarith
        have ht : 0 ≤ t := by dsimp only [t]; linarith
        have hid : P0 x - 1 / 2 =
            (-11 * dVal ^ 2 / 2 + 40 * dVal - 81 / 2) * t ^ 5
            + (-31 * dVal ^ 2 + 208 * dVal - 421 / 2) * s * t ^ 4
            + (-125 * dVal ^ 2 / 2 + 379 * dVal - 369) * s ^ 2 * t ^ 3
            + (-58 * dVal ^ 2 + 313 * dVal - 293) * s ^ 3 * t ^ 2
            + (-25 * dVal ^ 2 + 118 * dVal - 209 / 2) * s ^ 4 * t
            + (-4 * dVal ^ 2 + 16 * dVal - 25 / 2) * s ^ 5 := by
          dsimp only [P0, s, t]; ring
        have hc0 : 0 ≤ -11 * dVal ^ 2 / 2 + 40 * dVal - 81 / 2 := by nlinarith only [hd.1, hd.2]
        have hc1 : 0 ≤ -31 * dVal ^ 2 + 208 * dVal - 421 / 2 := by nlinarith only [hd.1, hd.2]
        have hc2 : 0 ≤ -125 * dVal ^ 2 / 2 + 379 * dVal - 369 := by nlinarith only [hd.1, hd.2]
        have hc3 : 0 ≤ -58 * dVal ^ 2 + 313 * dVal - 293 := by nlinarith only [hd.1, hd.2]
        have hc4 : 0 ≤ -25 * dVal ^ 2 + 118 * dVal - 209 / 2 := by nlinarith only [hd.1, hd.2]
        have hc5 : 0 ≤ -4 * dVal ^ 2 + 16 * dVal - 25 / 2 := by nlinarith only [hd.1, hd.2]
        have hpos : 0 ≤ P0 x - 1 / 2 := by rw [hid]; positivity
        linarith
      · set s : ℝ := 2 - 2 * x
        set t : ℝ := 2 * x - 1
        have hs : 0 ≤ s := by dsimp only [s]; linarith
        have ht : 0 ≤ t := by dsimp only [t]; linarith
        have hid : P0 x - 1 / 2 =
            (6 * dVal ^ 2 - 48 * dVal + 191 / 2) * t ^ 5
            + (9 * dVal ^ 2 - 42 * dVal + 271 / 2) * s * t ^ 4
            + (-13 * dVal ^ 2 + 169 * dVal - 109) * s ^ 2 * t ^ 3
            + (-69 * dVal ^ 2 / 2 + 315 * dVal - 305) * s ^ 3 * t ^ 2
            + (-24 * dVal ^ 2 + 192 * dVal - 389 / 2) * s ^ 4 * t
            + (-11 * dVal ^ 2 / 2 + 40 * dVal - 81 / 2) * s ^ 5 := by
          dsimp only [P0, s, t]; ring
        have hc0 : 0 ≤ 6 * dVal ^ 2 - 48 * dVal + 191 / 2 := by nlinarith only [hd.1, hd.2]
        have hc1 : 0 ≤ 9 * dVal ^ 2 - 42 * dVal + 271 / 2 := by nlinarith only [hd.1, hd.2]
        have hc2 : 0 ≤ -13 * dVal ^ 2 + 169 * dVal - 109 := by nlinarith only [hd.1, hd.2]
        have hc3 : 0 ≤ -69 * dVal ^ 2 / 2 + 315 * dVal - 305 := by nlinarith only [hd.1, hd.2]
        have hc4 : 0 ≤ -24 * dVal ^ 2 + 192 * dVal - 389 / 2 := by nlinarith only [hd.1, hd.2]
        have hc5 : 0 ≤ -11 * dVal ^ 2 / 2 + 40 * dVal - 81 / 2 := by nlinarith only [hd.1, hd.2]
        have hpos : 0 ≤ P0 x - 1 / 2 := by rw [hid]; positivity
        linarith

private lemma P123_bounds (x : ℝ) (hx : |x| ≤ 1) :
    |P1 x| ≤ 300 ∧ |P2 x| ≤ 50 ∧ |P3 x| ≤ 10 := by
  have hd := dVal_bounds
  have hx2 : |x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hx3 : |x ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hx4 : |x ^ 4| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hmul : ∀ a b M N : ℝ, |a| ≤ M → |b| ≤ N → |a * b| ≤ M * N := by
    intro a b M N ha hb; rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) (le_trans (abs_nonneg a) ha)
  have hd_abs : |dVal| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hd2_abs : |dVal ^ 2| ≤ 4 := by rw [abs_pow]; nlinarith [abs_nonneg dVal]
  have hx1 := abs_le.mp hx; have hx2' := abs_le.mp hx2
  have hx3' := abs_le.mp hx3; have hx4' := abs_le.mp hx4
  have hxd := abs_le.mp (hmul x dVal 1 2 hx hd_abs)
  have hx2d := abs_le.mp (hmul (x ^ 2) dVal 1 2 hx2 hd_abs)
  have hxd2 := abs_le.mp (hmul x (dVal ^ 2) 1 4 hx hd2_abs)
  have hx2d2 := abs_le.mp (hmul (x ^ 2) (dVal ^ 2) 1 4 hx2 hd2_abs)
  have hx3d2 := abs_le.mp (hmul (x ^ 3) (dVal ^ 2) 1 4 hx3 hd2_abs)
  have hd2 := abs_le.mp hd2_abs
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; dsimp only [P1]
    constructor <;> linarith only [hx1.1, hx1.2, hx2'.1, hx2'.2, hx4'.1, hx4'.2, hxd.1, hxd.2, hx2d.1, hx2d.2, hxd2.1, hxd2.2, hx2d2.1, hx2d2.2, hx3d2.1, hx3d2.2, hd.1, hd.2]
  · rw [abs_le]; dsimp only [P2]
    constructor <;> linarith only [hx1.1, hx1.2, hx3'.1, hx3'.2, hxd2.1, hxd2.2, hx2d2.1, hx2d2.2, hd2.1, hd2.2, hd.1, hd.2]
  · rw [abs_le]; dsimp only [P3]
    constructor <;> linarith only [hx1.1, hx1.2, hx2'.1, hx2'.2]

private lemma Qx_mu_decomp (x m u : ℝ) :
    Qx x (dVal + m) muVal - 2 * u =
      2 * (1 - u) + (1 - x) * (P0 x + m * P1 x + m ^ 2 * P2 x + m ^ 3 * P3 x)
        + m ^ 2 * (r2Val + m * r3Val) := by
  have hc := dVal_cubic
  dsimp only [Qx, muVal, P0, P1, P2, P3, r2Val, r3Val]
  linear_combination
    (dVal ^ 9 / 262144 - 5 * dVal ^ 8 / 32768 + 41 * dVal ^ 7 / 16384
     - 3 * dVal ^ 6 * m / 8192 + 3 * dVal ^ 6 * x / 4096 - 191 * dVal ^ 6 / 8192
     - 3 * dVal ^ 5 * m ^ 2 / 16384 + 3 * dVal ^ 5 * m * x / 4096 + 15 * dVal ^ 5 * m / 2048
     - 15 * dVal ^ 5 * x / 1024 + 71 * dVal ^ 5 / 512 + 3 * dVal ^ 4 * m ^ 2 / 1024
     - 3 * dVal ^ 4 * m * x / 256 - 15 * dVal ^ 4 * m / 256 - 3 * dVal ^ 4 * x ^ 2 / 256
     + 15 * dVal ^ 4 * x / 128 - 133 * dVal ^ 4 / 256 - dVal ^ 3 * m ^ 3 / 2048
     + 3 * dVal ^ 3 * m ^ 2 * x / 1024 - 9 * dVal ^ 3 * m ^ 2 / 512 - 3 * dVal ^ 3 * m * x ^ 2 / 256
     + 9 * dVal ^ 3 * m * x / 128 + 129 * dVal ^ 3 * m / 512 + 3 * dVal ^ 3 * x ^ 2 / 16
     - 63 * dVal ^ 3 * x / 128 + 67 * dVal ^ 3 / 64 + dVal ^ 2 * m ^ 3 / 128
     - 3 * dVal ^ 2 * m ^ 2 * x / 64 + 33 * dVal ^ 2 * m ^ 2 / 512 + 3 * dVal ^ 2 * m * x ^ 2 / 16
     - 33 * dVal ^ 2 * m * x / 128 - 75 * dVal ^ 2 * m / 128 - 15 * dVal ^ 2 * x ^ 2 / 16
     + 33 * dVal ^ 2 * x / 32 - 3 * dVal ^ 2 / 8 - 5 * dVal * m ^ 3 / 128
     + 15 * dVal * m ^ 2 * x / 64 - 45 * dVal * m ^ 2 / 256 - 15 * dVal * m * x ^ 2 / 16
     + 3 * dVal * m * x / 4 + 9 * dVal * m / 16 + 3 * dVal * x ^ 3 / 4
     + 9 * dVal * x ^ 2 / 8 - 15 * dVal * x / 16 - 17 * dVal / 8
     + 3 * m ^ 3 / 64 - 9 * m ^ 2 * x / 32 + 3 * m ^ 2 / 16 + 3 * m * x ^ 3 / 2
     + 9 * m * x ^ 2 / 8 - 15 * m * x / 8 - 3 * m / 16 - 3 * x ^ 4
     + 2 * x ^ 3 + 15 * x ^ 2 / 4 - 9 * x / 4 + 3 / 4) * hc

private lemma cos_eq_one_in_zone1 (k₁ : ℝ) (hlo : -Real.pi < k₁) (hhi : k₁ ≤ Real.pi)
    (hcos : Real.cos (k₁ + Real.pi / 3) = 1) : k₁ = -Real.pi / 3 := by
  have hsin : Real.sin ((k₁ + Real.pi / 3) / 2) = 0 := by
    have h2 : Real.cos (k₁ + Real.pi / 3) = 1 - 2 * Real.sin ((k₁ + Real.pi / 3) / 2) ^ 2 := by
      have harg : k₁ + Real.pi / 3 = 2 * ((k₁ + Real.pi / 3) / 2) := by ring
      conv_lhs => rw [harg]
      rw [Real.cos_two_mul']
      linarith [Real.cos_sq_add_sin_sq ((k₁ + Real.pi / 3) / 2)]
    have hsq : Real.sin ((k₁ + Real.pi / 3) / 2) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨n, hn⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith
  have hn_lt : (n : ℝ) < 1 := by nlinarith
  have hn_gt' : (-1 : ℤ) < n := by exact_mod_cast hn_gt
  have hn_lt' : n < (1 : ℤ) := by exact_mod_cast hn_lt
  have hn0 : n = 0 := by omega
  rw [hn0] at hn; simp at hn; linarith

private lemma cos_eq_one_in_zone2 (k₂ : ℝ) (hlo : -Real.pi / 6 < k₂) (hhi : k₂ ≤ Real.pi / 6)
    (hcos : Real.cos (6 * k₂) = 1) : k₂ = 0 := by
  have hsin : Real.sin (3 * k₂) = 0 := by
    have h2 : Real.cos (6 * k₂) = 1 - 2 * Real.sin (3 * k₂) ^ 2 := by
      have harg : 6 * k₂ = 2 * (3 * k₂) := by ring
      conv_lhs => rw [harg]
      rw [Real.cos_two_mul']
      linarith [Real.cos_sq_add_sin_sq (3 * k₂)]
    have hsq : Real.sin (3 * k₂) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨n, hn⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith
  have hn_lt : (n : ℝ) < 1 := by nlinarith
  have hn_gt' : (-1 : ℤ) < n := by exact_mod_cast hn_gt
  have hn_lt' : n < (1 : ℤ) := by exact_mod_cast hn_lt
  have hn0 : n = 0 := by omega
  rw [hn0] at hn; simp at hn; linarith

private lemma bloch_target_eq_blochMatD (k₁ k₂ m : ℝ) :
    (let d : ℝ := dVal + m
     let a (j : ℝ) : ℝ := -2 * Real.cos (k₁ - j * Real.pi / 3)
     let z : ℂ := Complex.exp (6 * Complex.I * (k₂ : ℂ))
     let upper : Matrix (Fin 6) (Fin 6) ℂ :=
       !![(((a 0 + d / 2) / 2 : ℝ) : ℂ), -1, 0, 0, 0, -z;
          0, ((a 1 / 2 : ℝ) : ℂ), -1, 0, 0, 0;
          0, 0, (((a 2 - d) / 2 : ℝ) : ℂ), -1, 0, 0;
          0, 0, 0, ((a 3 / 2 : ℝ) : ℂ), -1, 0;
          0, 0, 0, 0, (((a 4 + d / 2) / 2 : ℝ) : ℂ), -1;
          0, 0, 0, 0, 0, ((a 5 / 2 : ℝ) : ℂ)]
     upper + upper.conjTranspose) = blochMatD k₁ k₂ (dVal + m) := by
  have hphase : Complex.exp (6 * Complex.I * (k₂ : ℂ)) = Complex.exp (((6 * k₂ : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  have hcos_conj (x : ℝ) : (starRingEnd ℂ) (Complex.cos (x : ℂ)) = Complex.cos (x : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  ext p q
  fin_cases p <;> fin_cases q <;>
    (simp [blochMatD, diagEntry, Matrix.conjTranspose_apply, hphase, hcos_conj, ← Complex.cos_conj, Complex.conj_ofReal, map_ofNat]; try ring)

private lemma hermitian_eigenvalues₀_congr {A B : Matrix (Fin 6) (Fin 6) ℂ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (j : Fin 6) :
    hA.eigenvalues₀ j = hB.eigenvalues₀ j := by
  subst hAB; rfl

private lemma prod_pos_implies_band_sep {e0 e1 e2 e3 e4 e5 mu : ℝ}
    (h0 : e0 < mu) (h3 : mu < e3) (h34 : e3 ≤ e4) (h45 : e4 ≤ e5)
    (h12 : e1 ≤ e2)
    (hprod : 0 < (e0 - mu) * (e1 - mu) * (e2 - mu) * (e3 - mu) * (e4 - mu) * (e5 - mu)) :
    e1 < mu ∧ mu < e2 := by
  have h0n : e0 - mu < 0 := by linarith
  have h3p : 0 < e3 - mu := by linarith
  have h4p : 0 < e4 - mu := by linarith
  have h5p : 0 < e5 - mu := by linarith
  have hrest : (e0 - mu) * ((e3 - mu) * (e4 - mu) * (e5 - mu)) < 0 := by
    have hp : 0 < (e3 - mu) * (e4 - mu) * (e5 - mu) := by positivity
    nlinarith
  have h12neg : (e1 - mu) * (e2 - mu) < 0 := by
    have hre : (e0 - mu) * (e1 - mu) * (e2 - mu) * (e3 - mu) * (e4 - mu) * (e5 - mu) =
        ((e0 - mu) * ((e3 - mu) * (e4 - mu) * (e5 - mu))) * ((e1 - mu) * (e2 - mu)) := by ring
    rw [hre] at hprod
    by_contra hge
    have hnn : 0 ≤ (e1 - mu) * (e2 - mu) := not_lt.mp hge
    nlinarith
  by_contra hnot
  by_cases h1 : e1 < mu
  · have h2 : e2 ≤ mu := not_lt.mp (fun h => hnot ⟨h1, h⟩)
    have : 0 ≤ (e1 - mu) * (e2 - mu) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith
  · have h1' : mu ≤ e1 := not_lt.mp h1
    have : 0 ≤ (e1 - mu) * (e2 - mu) := mul_nonneg (by linarith) (by linarith)
    linarith

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  have hband_eq : ∀ k₁ k₂ m : ℝ, ∀ j : Fin 6,
      let radical : ℝ := -13 + 3 * Real.sqrt 33
      let dcr : ℝ := (2 / 3) * (4 - 4 * Real.rpow 2 (2 / 3) / Real.rpow radical (1 / 3) + Real.rpow (2 * radical) (1 / 3))
      let upper : Matrix (Fin 6) (Fin 6) ℂ :=
        let d : ℝ := dcr + m
        let a (j : ℝ) : ℝ := -2 * Real.cos (k₁ - j * Real.pi / 3)
        let z : ℂ := Complex.exp (6 * Complex.I * (k₂ : ℂ))
        !![(((a 0 + d / 2) / 2 : ℝ) : ℂ), -1, 0, 0, 0, -z;
           0, ((a 1 / 2 : ℝ) : ℂ), -1, 0, 0, 0;
           0, 0, (((a 2 - d) / 2 : ℝ) : ℂ), -1, 0, 0;
           0, 0, 0, ((a 3 / 2 : ℝ) : ℂ), -1, 0;
           0, 0, 0, 0, (((a 4 + d / 2) / 2 : ℝ) : ℂ), -1;
           0, 0, 0, 0, 0, ((a 5 / 2 : ℝ) : ℂ)]
      ∀ hH : (upper + upper.conjTranspose).IsHermitian,
        hH.eigenvalues₀ j.rev = (blochMatD_isHermitian k₁ k₂ (dVal + m)).eigenvalues₀ j.rev := by
    intro k₁ k₂ m j
    dsimp only
    intro hH
    exact hermitian_eigenvalues₀_congr (bloch_target_eq_blochMatD k₁ k₂ m) hH (blochMatD_isHermitian k₁ k₂ (dVal + m)) j.rev
  obtain ⟨_, hF1, hF2, _⟩ := fermi_mu_eq (blochMat_isHermitian (-Real.pi / 3) 0)
  have hmu_eq : (blochMatD_isHermitian (-Real.pi / 3) 0 (dVal + 0)).eigenvalues₀ (1 : Fin 6).rev = muVal := by
    have h0 : blochMatD (-Real.pi / 3) 0 (dVal + 0) = blochMat (-Real.pi / 3) 0 := by
      dsimp only [blochMat]; rw [add_zero]
    rw [hermitian_eigenvalues₀_congr h0 (blochMatD_isHermitian _ _ _) (blochMat_isHermitian _ _) _]
    exact hF1
  have hF2' : (blochMatD_isHermitian (-Real.pi / 3) 0 (dVal + 0)).eigenvalues₀ (2 : Fin 6).rev = muVal := by
    have h0 : blochMatD (-Real.pi / 3) 0 (dVal + 0) = blochMat (-Real.pi / 3) 0 := by
      dsimp only [blochMat]; rw [add_zero]
    rw [hermitian_eigenvalues₀_congr h0 (blochMatD_isHermitian _ _ _) (blochMat_isHermitian _ _) _]
    exact hF2
  have hmu_b := muVal_bounds
  refine ⟨?_, ?_, ?_⟩
  · rw [hband_eq (-Real.pi / 3) 0 0 2, hband_eq (-Real.pi / 3) 0 0 1, hF2', hmu_eq]
  · intro k₁ k₂ ⟨hk1_lo, hk1_hi, hk2_lo, hk2_hi⟩
    rw [hband_eq k₁ k₂ 0 1, hband_eq k₁ k₂ 0 2, hband_eq (-Real.pi / 3) 0 0 1, hmu_eq]
    have h0eq : blochMatD k₁ k₂ (dVal + 0) = blochMat k₁ k₂ := by dsimp only [blochMat]; rw [add_zero]
    have h1eq : (blochMatD_isHermitian k₁ k₂ (dVal + 0)).eigenvalues₀ (1 : Fin 6).rev =
        (blochMat_isHermitian k₁ k₂).eigenvalues₀ (1 : Fin 6).rev :=
      hermitian_eigenvalues₀_congr h0eq _ _ _
    have h2eq : (blochMatD_isHermitian k₁ k₂ (dVal + 0)).eigenvalues₀ (2 : Fin 6).rev =
        (blochMat_isHermitian k₁ k₂).eigenvalues₀ (2 : Fin 6).rev :=
      hermitian_eigenvalues₀_congr h0eq _ _ _
    rw [h1eq, h2eq]
    by_cases hkF : k₁ = -Real.pi / 3 ∧ k₂ = 0
    · rcases hkF with ⟨rfl, rfl⟩
      rw [hF1, hF2]
      exact ⟨le_rfl, le_rfl, ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩⟩
    · have hH := blochMat_isHermitian k₁ k₂
      obtain ⟨hb0, hb3⟩ := band0_band3_zero_mass k₁ k₂
      have hdet := det_blochD_real k₁ k₂ (dVal + 0) muVal (blochMatD_isHermitian k₁ k₂ (dVal + 0))
      rw [Qx_mu_decomp] at hdet
      have hx1 : -1 ≤ Real.cos (k₁ + Real.pi / 3) := Real.neg_one_le_cos _
      have hx2 : Real.cos (k₁ + Real.pi / 3) ≤ 1 := Real.cos_le_one _
      have hu2 : Real.cos (6 * k₂) ≤ 1 := Real.cos_le_one _
      have hP0 := P0_ge_half (Real.cos (k₁ + Real.pi / 3)) hx1 hx2
      have hdet_pos : 0 < ∏ i : Fin 6, (hH.eigenvalues₀ i - muVal) := by
        have hprod_eq : ∏ i : Fin 6, (hH.eigenvalues₀ i - muVal) =
            ∏ i : Fin 6, ((blochMatD_isHermitian k₁ k₂ (dVal + 0)).eigenvalues₀ i - muVal) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hermitian_eigenvalues₀_congr h0eq _ _ _]
        rw [hprod_eq, hdet]
        have hterm0 : 2 * (1 - Real.cos (6 * k₂)) + (1 - Real.cos (k₁ + Real.pi / 3)) *
            (P0 (Real.cos (k₁ + Real.pi / 3)) + 0 * P1 (Real.cos (k₁ + Real.pi / 3))
             + 0 ^ 2 * P2 (Real.cos (k₁ + Real.pi / 3)) + 0 ^ 3 * P3 (Real.cos (k₁ + Real.pi / 3)))
            + 0 ^ 2 * (r2Val + 0 * r3Val) =
            2 * (1 - Real.cos (6 * k₂)) + (1 - Real.cos (k₁ + Real.pi / 3)) * P0 (Real.cos (k₁ + Real.pi / 3)) := by ring
        rw [hterm0]
        by_cases h1 : Real.cos (k₁ + Real.pi / 3) = 1
        · have hk1_eq := cos_eq_one_in_zone1 k₁ hk1_lo hk1_hi h1
          have h2 : Real.cos (6 * k₂) ≠ 1 := fun hc => hkF ⟨hk1_eq, cos_eq_one_in_zone2 k₂ hk2_lo hk2_hi hc⟩
          have h2lt : Real.cos (6 * k₂) < 1 := lt_of_le_of_ne hu2 h2
          nlinarith only [h2lt, hx2, hP0]
        · have h1lt : Real.cos (k₁ + Real.pi / 3) < 1 := lt_of_le_of_ne hx2 h1
          nlinarith only [h1lt, hu2, hP0]
      have hprod_rev : ∏ i : Fin 6, (hH.eigenvalues₀ i - muVal) =
          (hH.eigenvalues₀ (0 : Fin 6).rev - muVal) * (hH.eigenvalues₀ (1 : Fin 6).rev - muVal) *
          (hH.eigenvalues₀ (2 : Fin 6).rev - muVal) * (hH.eigenvalues₀ (3 : Fin 6).rev - muVal) *
          (hH.eigenvalues₀ (4 : Fin 6).rev - muVal) * (hH.eigenvalues₀ (5 : Fin 6).rev - muVal) := by
        rw [Fin.prod_univ_six]
        change (hH.eigenvalues₀ 0 - muVal) * (hH.eigenvalues₀ 1 - muVal) * (hH.eigenvalues₀ 2 - muVal) *
          (hH.eigenvalues₀ 3 - muVal) * (hH.eigenvalues₀ 4 - muVal) * (hH.eigenvalues₀ 5 - muVal) =
          (hH.eigenvalues₀ 5 - muVal) * (hH.eigenvalues₀ 4 - muVal) * (hH.eigenvalues₀ 3 - muVal) *
          (hH.eigenvalues₀ 2 - muVal) * (hH.eigenvalues₀ 1 - muVal) * (hH.eigenvalues₀ 0 - muVal)
        ring
      rw [hprod_rev] at hdet_pos
      have hsep := prod_pos_implies_band_sep (by linarith : hH.eigenvalues₀ (0 : Fin 6).rev < muVal)
        (by linarith : muVal < hH.eigenvalues₀ (3 : Fin 6).rev)
        (hH.eigenvalues₀_antitone (by decide)) (hH.eigenvalues₀_antitone (by decide))
        (hH.eigenvalues₀_antitone (by decide)) hdet_pos
      exact ⟨le_of_lt hsep.1, le_of_lt hsep.2,
        ⟨fun h => absurd h (ne_of_lt hsep.1), fun h => absurd h hkF⟩,
        ⟨fun h => absurd h (ne_of_gt hsep.2), fun h => absurd h hkF⟩⟩
  · refine ⟨1 / 1000, by norm_num, fun m hm_lo hm_hi hm_ne => ?_⟩
    refine ⟨2 * m ^ 2 / 55 ^ 5, by positivity, fun k₁ k₂ _ => ?_⟩
    rw [hband_eq k₁ k₂ m 1, hband_eq k₁ k₂ m 2, hband_eq (-Real.pi / 3) 0 0 1, hmu_eq]
    have hm_abs : |m| ≤ 1 / 1000 := abs_le.mpr ⟨hm_lo, hm_hi⟩
    have hH := blochMatD_isHermitian k₁ k₂ (dVal + m)
    obtain ⟨hb0_0, hb3_0⟩ := band0_band3_zero_mass k₁ k₂
    have hw0 := abs_le.mp (weyl_mass_shift k₁ k₂ m (0 : Fin 6).rev)
    have hw3 := abs_le.mp (weyl_mass_shift k₁ k₂ m (3 : Fin 6).rev)
    have hb0 : hH.eigenvalues₀ (0 : Fin 6).rev < muVal := by linarith only [hb0_0, hw0.2, hm_abs, hmu_b.1]
    have hb3 : muVal < hH.eigenvalues₀ (3 : Fin 6).rev := by linarith only [hb3_0, hw3.1, hm_abs, hmu_b.2]
    have hdet := det_blochD_real k₁ k₂ (dVal + m) muVal hH
    rw [Qx_mu_decomp] at hdet
    have hx1 : -1 ≤ Real.cos (k₁ + Real.pi / 3) := Real.neg_one_le_cos _
    have hx2 : Real.cos (k₁ + Real.pi / 3) ≤ 1 := Real.cos_le_one _
    have hu2 : Real.cos (6 * k₂) ≤ 1 := Real.cos_le_one _
    have hP0 := P0_ge_half (Real.cos (k₁ + Real.pi / 3)) hx1 hx2
    have hP123 := P123_bounds (Real.cos (k₁ + Real.pi / 3)) (abs_le.mpr ⟨hx1, hx2⟩)
    have hP1 := abs_le.mp hP123.1; have hP2 := abs_le.mp hP123.2.1; have hP3 := abs_le.mp hP123.2.2
    have hcoeff_nn : 0 ≤ P0 (Real.cos (k₁ + Real.pi / 3)) + m * P1 (Real.cos (k₁ + Real.pi / 3))
        + m ^ 2 * P2 (Real.cos (k₁ + Real.pi / 3)) + m ^ 3 * P3 (Real.cos (k₁ + Real.pi / 3)) := by
      have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
      have hm2_le : m ^ 2 ≤ 1 / 1000000 := by nlinarith only [hm_lo, hm_hi]
      have hm3_abs : |m ^ 3| ≤ 1 / 1000000000 := by
        rw [abs_pow]
        calc |m| ^ 3 ≤ (1 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg m) hm_abs 3
          _ = 1 / 1000000000 := by norm_num
      have hm3 := abs_le.mp hm3_abs
      have t1 : -300 / 1000 ≤ m * P1 (Real.cos (k₁ + Real.pi / 3)) := by
        nlinarith only [hm_lo, hm_hi, hP1.1, hP1.2]
      have t2 : -50 / 1000000 ≤ m ^ 2 * P2 (Real.cos (k₁ + Real.pi / 3)) := by
        nlinarith only [hm2, hm2_le, hP2.1, hP2.2]
      have t3 : -10 / 1000000000 ≤ m ^ 3 * P3 (Real.cos (k₁ + Real.pi / 3)) := by
        nlinarith only [hm3.1, hm3.2, hP3.1, hP3.2]
      linarith only [hP0, t1, t2, t3]
    have hd := dVal_bounds
    have hr_lb : (2 : ℝ) ≤ r2Val + m * r3Val := by
      dsimp only [r2Val, r3Val]
      have hr2_lb : (3 : ℝ) ≤ 3 * dVal ^ 2 / 8 - 21 * dVal / 8 + 6 := by nlinarith only [hd.1, hd.2]
      have hr3_lo : (0 : ℝ) ≤ 3 * dVal ^ 2 / 32 - dVal / 2 + 3 / 2 := by nlinarith only [hd.1, hd.2]
      have hr3_hi : 3 * dVal ^ 2 / 32 - dVal / 2 + 3 / 2 ≤ 2 := by nlinarith only [hd.1, hd.2]
      nlinarith only [hm_lo, hm_hi, hr2_lb, hr3_lo, hr3_hi]
    have hdet_lb : 2 * m ^ 2 ≤ ∏ i : Fin 6, (hH.eigenvalues₀ i - muVal) := by
      rw [hdet]
      have ht1 : 0 ≤ 2 * (1 - Real.cos (6 * k₂)) := by linarith only [hu2]
      have ht2 : 0 ≤ (1 - Real.cos (k₁ + Real.pi / 3)) *
          (P0 (Real.cos (k₁ + Real.pi / 3)) + m * P1 (Real.cos (k₁ + Real.pi / 3))
           + m ^ 2 * P2 (Real.cos (k₁ + Real.pi / 3)) + m ^ 3 * P3 (Real.cos (k₁ + Real.pi / 3))) :=
        mul_nonneg (by linarith only [hx2]) hcoeff_nn
      have ht3 : 2 * m ^ 2 ≤ m ^ 2 * (r2Val + m * r3Val) := by nlinarith only [hr_lb, sq_nonneg m]
      linarith only [ht1, ht2, ht3]
    have hprod_rev : ∏ i : Fin 6, (hH.eigenvalues₀ i - muVal) =
        (hH.eigenvalues₀ (0 : Fin 6).rev - muVal) * (hH.eigenvalues₀ (1 : Fin 6).rev - muVal) *
        (hH.eigenvalues₀ (2 : Fin 6).rev - muVal) * (hH.eigenvalues₀ (3 : Fin 6).rev - muVal) *
        (hH.eigenvalues₀ (4 : Fin 6).rev - muVal) * (hH.eigenvalues₀ (5 : Fin 6).rev - muVal) := by
      rw [Fin.prod_univ_six]
      change (hH.eigenvalues₀ 0 - muVal) * (hH.eigenvalues₀ 1 - muVal) * (hH.eigenvalues₀ 2 - muVal) *
        (hH.eigenvalues₀ 3 - muVal) * (hH.eigenvalues₀ 4 - muVal) * (hH.eigenvalues₀ 5 - muVal) =
        (hH.eigenvalues₀ 5 - muVal) * (hH.eigenvalues₀ 4 - muVal) * (hH.eigenvalues₀ 3 - muVal) *
        (hH.eigenvalues₀ 2 - muVal) * (hH.eigenvalues₀ 1 - muVal) * (hH.eigenvalues₀ 0 - muVal)
      ring
    have hdet_pos : 0 < (hH.eigenvalues₀ (0 : Fin 6).rev - muVal) * (hH.eigenvalues₀ (1 : Fin 6).rev - muVal) *
        (hH.eigenvalues₀ (2 : Fin 6).rev - muVal) * (hH.eigenvalues₀ (3 : Fin 6).rev - muVal) *
        (hH.eigenvalues₀ (4 : Fin 6).rev - muVal) * (hH.eigenvalues₀ (5 : Fin 6).rev - muVal) := by
      rw [← hprod_rev]; exact lt_of_lt_of_le (by positivity) hdet_lb
    have hsep := prod_pos_implies_band_sep hb0 hb3
      (hH.eigenvalues₀_antitone (by decide)) (hH.eigenvalues₀_antitone (by decide))
      (hH.eigenvalues₀_antitone (by decide)) hdet_pos
    have hbd : ∀ j : Fin 6, |hH.eigenvalues₀ j - muVal| ≤ 55 := by
      intro j
      have hj := abs_le.mp (eig_abs_bound k₁ k₂ m hm_abs j)
      rw [abs_le]; constructor <;> linarith only [hj.1, hj.2, hmu_b.1, hmu_b.2]
    have habs_prod : 2 * m ^ 2 ≤
        |hH.eigenvalues₀ (0 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (1 : Fin 6).rev - muVal| *
        |hH.eigenvalues₀ (2 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (3 : Fin 6).rev - muVal| *
        |hH.eigenvalues₀ (4 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (5 : Fin 6).rev - muVal| := by
      calc 2 * m ^ 2 ≤ ∏ i : Fin 6, (hH.eigenvalues₀ i - muVal) := hdet_lb
        _ ≤ |∏ i : Fin 6, (hH.eigenvalues₀ i - muVal)| := le_abs_self _
        _ = _ := by rw [hprod_rev]; simp only [abs_mul]
    have h0b := hbd (0 : Fin 6).rev; have h1b := hbd (1 : Fin 6).rev
    have h2b := hbd (2 : Fin 6).rev; have h3b := hbd (3 : Fin 6).rev
    have h4b := hbd (4 : Fin 6).rev; have h5b := hbd (5 : Fin 6).rev
    have h1_lb : 2 * m ^ 2 / 55 ^ 5 ≤ |hH.eigenvalues₀ (1 : Fin 6).rev - muVal| := by
      have hmul : |hH.eigenvalues₀ (0 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (1 : Fin 6).rev - muVal| *
          |hH.eigenvalues₀ (2 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (3 : Fin 6).rev - muVal| *
          |hH.eigenvalues₀ (4 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (5 : Fin 6).rev - muVal| ≤
          55 ^ 5 * |hH.eigenvalues₀ (1 : Fin 6).rev - muVal| := by
        have hb : 0 ≤ |hH.eigenvalues₀ (1 : Fin 6).rev - muVal| := abs_nonneg _
        have hc : 0 ≤ |hH.eigenvalues₀ (2 : Fin 6).rev - muVal| := abs_nonneg _
        have he : 0 ≤ |hH.eigenvalues₀ (4 : Fin 6).rev - muVal| := abs_nonneg _
        have hf : 0 ≤ |hH.eigenvalues₀ (5 : Fin 6).rev - muVal| := abs_nonneg _
        have h02 : |hH.eigenvalues₀ (0 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (2 : Fin 6).rev - muVal| ≤ 55 * 55 :=
          mul_le_mul h0b h2b hc (by norm_num)
        have h34 : |hH.eigenvalues₀ (3 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (4 : Fin 6).rev - muVal| ≤ 55 * 55 :=
          mul_le_mul h3b h4b he (by norm_num)
        have h0234 : (|hH.eigenvalues₀ (0 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (2 : Fin 6).rev - muVal|) *
            (|hH.eigenvalues₀ (3 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (4 : Fin 6).rev - muVal|) ≤ (55 * 55) * (55 * 55) :=
          mul_le_mul h02 h34 (by positivity) (by norm_num)
        have h5 : (|hH.eigenvalues₀ (0 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (2 : Fin 6).rev - muVal|) *
            (|hH.eigenvalues₀ (3 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (4 : Fin 6).rev - muVal|) *
            |hH.eigenvalues₀ (5 : Fin 6).rev - muVal| ≤ 55 ^ 5 := by
          have := mul_le_mul h0234 h5b hf (by norm_num); linarith only [this]
        have hre : |hH.eigenvalues₀ (0 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (1 : Fin 6).rev - muVal| *
            |hH.eigenvalues₀ (2 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (3 : Fin 6).rev - muVal| *
            |hH.eigenvalues₀ (4 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (5 : Fin 6).rev - muVal| =
            ((|hH.eigenvalues₀ (0 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (2 : Fin 6).rev - muVal|) *
             (|hH.eigenvalues₀ (3 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (4 : Fin 6).rev - muVal|) *
             |hH.eigenvalues₀ (5 : Fin 6).rev - muVal|) * |hH.eigenvalues₀ (1 : Fin 6).rev - muVal| := by ring
        rw [hre]; exact mul_le_mul_of_nonneg_right h5 hb
      have h2m : 2 * m ^ 2 ≤ 55 ^ 5 * |hH.eigenvalues₀ (1 : Fin 6).rev - muVal| := le_trans habs_prod hmul
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 55 ^ 5)]; linarith only [h2m]
    have h2_lb : 2 * m ^ 2 / 55 ^ 5 ≤ |hH.eigenvalues₀ (2 : Fin 6).rev - muVal| := by
      have hmul : |hH.eigenvalues₀ (0 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (1 : Fin 6).rev - muVal| *
          |hH.eigenvalues₀ (2 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (3 : Fin 6).rev - muVal| *
          |hH.eigenvalues₀ (4 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (5 : Fin 6).rev - muVal| ≤
          55 ^ 5 * |hH.eigenvalues₀ (2 : Fin 6).rev - muVal| := by
        have hb : 0 ≤ |hH.eigenvalues₀ (1 : Fin 6).rev - muVal| := abs_nonneg _
        have hc : 0 ≤ |hH.eigenvalues₀ (2 : Fin 6).rev - muVal| := abs_nonneg _
        have he : 0 ≤ |hH.eigenvalues₀ (4 : Fin 6).rev - muVal| := abs_nonneg _
        have hf : 0 ≤ |hH.eigenvalues₀ (5 : Fin 6).rev - muVal| := abs_nonneg _
        have h01 : |hH.eigenvalues₀ (0 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (1 : Fin 6).rev - muVal| ≤ 55 * 55 :=
          mul_le_mul h0b h1b hb (by norm_num)
        have h34 : |hH.eigenvalues₀ (3 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (4 : Fin 6).rev - muVal| ≤ 55 * 55 :=
          mul_le_mul h3b h4b he (by norm_num)
        have h0134 : (|hH.eigenvalues₀ (0 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (1 : Fin 6).rev - muVal|) *
            (|hH.eigenvalues₀ (3 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (4 : Fin 6).rev - muVal|) ≤ (55 * 55) * (55 * 55) :=
          mul_le_mul h01 h34 (by positivity) (by norm_num)
        have h5 : (|hH.eigenvalues₀ (0 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (1 : Fin 6).rev - muVal|) *
            (|hH.eigenvalues₀ (3 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (4 : Fin 6).rev - muVal|) *
            |hH.eigenvalues₀ (5 : Fin 6).rev - muVal| ≤ 55 ^ 5 := by
          have := mul_le_mul h0134 h5b hf (by norm_num); linarith only [this]
        have hre : |hH.eigenvalues₀ (0 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (1 : Fin 6).rev - muVal| *
            |hH.eigenvalues₀ (2 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (3 : Fin 6).rev - muVal| *
            |hH.eigenvalues₀ (4 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (5 : Fin 6).rev - muVal| =
            ((|hH.eigenvalues₀ (0 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (1 : Fin 6).rev - muVal|) *
             (|hH.eigenvalues₀ (3 : Fin 6).rev - muVal| * |hH.eigenvalues₀ (4 : Fin 6).rev - muVal|) *
             |hH.eigenvalues₀ (5 : Fin 6).rev - muVal|) * |hH.eigenvalues₀ (2 : Fin 6).rev - muVal| := by ring
        rw [hre]; exact mul_le_mul_of_nonneg_right h5 hc
      have h2m : 2 * m ^ 2 ≤ 55 ^ 5 * |hH.eigenvalues₀ (2 : Fin 6).rev - muVal| := le_trans habs_prod hmul
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 55 ^ 5)]; linarith only [h2m]
    rw [abs_of_neg (by linarith only [hsep.1] : hH.eigenvalues₀ (1 : Fin 6).rev - muVal < 0)] at h1_lb
    rw [abs_of_pos (by linarith only [hsep.2] : 0 < hH.eigenvalues₀ (2 : Fin 6).rev - muVal)] at h2_lb
    exact ⟨by linarith only [h1_lb], by linarith only [h2_lb]⟩
