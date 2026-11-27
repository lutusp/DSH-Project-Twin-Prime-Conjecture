import Mathlib

open Finset

noncomputable section

/-- The factors of the twin prime constant product: `1 - 1/(p-1)²` for primes `p ≥ 3`,
and `1` otherwise. -/
def f (p : ℕ) : ℝ :=
  if p.Prime ∧ 3 ≤ p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

lemma f_pos (p : ℕ) : 0 < f p := by
  by_cases h : p.Prime ∧ 3 ≤ p
  · rw [f, ite_eq_left h]
    apply sub_pos.mpr
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by
      have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
      nlinarith
    calc (1 : ℝ) / ((p : ℝ) - 1) ^ 2
        = (((p : ℝ) - 1) ^ 2)⁻¹ := by rw [one_div]
      _ ≤ (4 : ℝ)⁻¹ :=
        (inv_le_inv₀ (by nlinarith) (by norm_num)).mpr hsq
      _ < 1 := by norm_num
  · rw [f, ite_eq_right h]
    exact one_pos

lemma f_le_one (p : ℕ) : f p ≤ 1 := by
  by_cases h : p.Prime ∧ 3 ≤ p
  · rw [f, ite_eq_left h]
    apply sub_le_self
    rw [one_div]
    exact inv_nonneg.mpr (by positivity)
  · rw [f, ite_eq_right h]

/-- Finite partial products of `f` form an antitone net (all factors lie in `(0, 1]`). -/
private lemma netP_anti :
    Antitone (fun s : Finset ℕ => ∏ i ∈ s, f i) :=
  Finset.prod_anti_set_of_le_one₀ (fun x => (f_pos x).le) f_le_one

private lemma netP_bddBelow : BddBelow (Set.range (fun s : Finset ℕ => ∏ i ∈ s, f i)) :=
  ⟨0, by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    exact Finset.prod_nonneg fun _ _ => (f_pos _).le⟩

lemma hasProd_f : HasProd f (⨅ s : Finset ℕ, ∏ i ∈ s, f i) :=
  tendsto_atTop_ciInf netP_anti netP_bddBelow

private lemma tprod_f_eq_iInf : ∏' p : ℕ, f p = ⨅ s : Finset ℕ, ∏ i ∈ s, f i :=
  hasProd_f.tprod_eq

private lemma tprod_f_le_34 : ∏' p : ℕ, f p ≤ 3 / 4 := by
  calc ∏' p, f p = ⨅ s : Finset ℕ, ∏ i ∈ s, f i := tprod_f_eq_iInf
    _ ≤ ∏ i ∈ ({3} : Finset ℕ), f i := ciInf_le netP_bddBelow _
    _ = 3 / 4 := by
      rw [Finset.prod_singleton, f, ite_eq_left ⟨by norm_num, by norm_num⟩]
      norm_num

/-! ## Block 2: lower bound `⨅ ∏ = ⨅ ... ≥ 9/16` via Bernoulli + telescoping -/

private def aq (q : ℕ) : ℝ := 1 / ((q : ℝ) - 1) ^ 2

/-- Bernoulli's inequality for finite products. -/
private lemma bernoulli_prod (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi hs =>
    obtain ⟨hai, hai'⟩ := ha i (Finset.mem_insert_self i s)
    have hss := hs (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    have hP : ∏ j ∈ s, (1 - a j) ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj => sub_nonneg.mpr (ha j (Finset.mem_insert_of_mem hj)).2)
        (fun j hj => by
          have h0 : (0 : ℝ) ≤ a j := (ha j (Finset.mem_insert_of_mem hj)).1
          linarith)
    calc 1 - ∑ j ∈ insert i s, a j
        = (1 - ∑ j ∈ s, a j) - a i := by rw [Finset.sum_insert hi]; ring
      _ ≤ (∏ j ∈ s, (1 - a j)) - a i := sub_le_sub_right hss _
      _ ≤ (1 - a i) * ∏ j ∈ s, (1 - a j) := by
        nlinarith [mul_le_mul_of_nonneg_left hP hai]
      _ = ∏ j ∈ insert i s, (1 - a j) := (Finset.prod_insert hi).symm

/-- The telescoping sum `∑_{j=2}^{n} (1/(j-1) - 1/j) = 1 - 1/n`. -/
private lemma telescoping_Icc (n : ℕ) (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc (2 : ℕ) n, (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) = 1 - 1 / (n : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
  induction m with
  | zero =>
      rw [Nat.add_zero]
      rw [show Finset.Icc (2 : ℕ) 2 = {(2 : ℕ)} from by decide]
      rw [Finset.sum_singleton]
      norm_num
  | succ m ih =>
      rw [show (2 : ℕ) + m.succ = (2 + m) + 1 by omega]
      rw [Finset.sum_Icc_succ_top (by omega : (2 : ℕ) ≤ (2 + m) + 1)
        (fun j => 1 / ((j : ℝ) - 1) - 1 / (j : ℝ))]
      rw [ih (by omega)]
      push_cast
      simp only [add_sub_cancel_right]
      abel

private lemma telescoping_bound (J : Finset ℕ) (hJ : ∀ j ∈ J, 2 ≤ j) :
    ∑ j ∈ J, (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) ≤ 1 := by
  obtain hempty | hne := J.eq_empty_or_nonempty
  · rw [hempty]
    simp
  · have hsub : J ⊆ Finset.Icc 2 (J.max' hne) := by
      intro j hj
      exact Finset.mem_Icc.mpr ⟨hJ j hj,
        (Finset.isGreatest_max' (s := J) (H := hne)).2 hj⟩
    calc ∑ j ∈ J, (1 / ((j : ℝ) - 1) - 1 / (j : ℝ))
        ≤ ∑ j ∈ Finset.Icc 2 (J.max' hne), (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj1 _ => by
            obtain ⟨h2, _⟩ := Finset.mem_Icc.mp hj1
            have hjr : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast h2
            have hgoal : (1 : ℝ) / (j : ℝ) ≤ 1 / ((j : ℝ) - 1) := by
              exact (div_le_div_iff_of_pos_left zero_lt_one (by linarith)
                (by linarith)).mpr (by linarith)
            exact sub_nonneg.mpr hgoal
      _ = 1 - 1 / (J.max' hne : ℝ) :=
          telescoping_Icc _ (hJ _ (Finset.max'_mem J hne))
      _ ≤ 1 := by
        have h0 : (0 : ℝ) ≤ 1 / (J.max' hne : ℝ) := by positivity
        linarith

/-- For a finite set of primes `≥ 5`, the sum `∑ 1/(p-1)² ≤ 1/4`. -/
private lemma tail_bound (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) :
    ∑ p ∈ T, aq p ≤ 1 / 4 := by
  have hdbl : ∀ p ∈ T, 2 * ((p - 1) / 2) = p - 1 := by
    intro p hp
    obtain ⟨hpri, hge⟩ := hT p hp
    obtain (rfl : p = 2) | ⟨k, hk⟩ := hpri.eq_two_or_odd'
    · omega
    · subst hk
      omega
  have hinj : Set.InjOn (fun p : ℕ => (p - 1) / 2) (↑T) := by
    intro p hp q hq heq
    obtain ⟨_, hgep⟩ := hT p hp
    obtain ⟨_, hgeq⟩ := hT q hq
    have h1 := hdbl p hp
    have h2 := hdbl q hq
    have heq' : (p - 1) / 2 = (q - 1) / 2 := heq
    have hsub : p - 1 = q - 1 :=
      calc p - 1 = 2 * ((p - 1) / 2) := (h1).symm
        _ = 2 * ((q - 1) / 2) := by rw [heq']
        _ = q - 1 := h2
    omega
  have hge2 : ∀ j ∈ T.image (fun p : ℕ => (p - 1) / 2), 2 ≤ j := by
    intro j hj
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hj
    have ⟨_, hge⟩ := hT p hp
    have hpe' : (p - 1) / 2 = j := hpe
    omega
  have hterm : ∀ p ∈ T, aq p = (1 / 4 : ℝ) * (1 / (((p - 1) / 2 : ℕ) : ℝ) ^ 2) := by
    intro p hp
    obtain ⟨_, hge⟩ := hT p hp
    have h1le : (1 : ℕ) ≤ p := by omega
    have h2 : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      have hc := congr_arg (fun x : ℕ => (x : ℝ)) (hdbl p hp)
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1le] at hc
      simpa using hc
    have hsq : ((p : ℝ) - 1) ^ 2 = 4 * (((p - 1) / 2 : ℕ) : ℝ) ^ 2 := by
      nlinarith
    show 1 / ((p : ℝ) - 1) ^ 2 = _
    rw [hsq]
    field_simp
  calc ∑ p ∈ T, aq p
      = ∑ p ∈ T, (1 / 4 : ℝ) * (1 / (((p - 1) / 2 : ℕ) : ℝ) ^ 2) :=
        Finset.sum_congr rfl hterm
    _ = ∑ j ∈ T.image (fun p : ℕ => (p - 1) / 2), (1 / 4 : ℝ) * (1 / (j : ℝ) ^ 2) :=
        (Finset.sum_image (f := fun j : ℕ => (1 / 4 : ℝ) * (1 / (j : ℝ) ^ 2)) hinj).symm
    _ = (1 / 4) * ∑ j ∈ T.image (fun p : ℕ => (p - 1) / 2), 1 / (j : ℝ) ^ 2 := by
      rw [← Finset.mul_sum]
    _ ≤ (1 / 4) * ∑ j ∈ T.image (fun p : ℕ => (p - 1) / 2),
        (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 4)
      refine Finset.sum_le_sum fun j hj => ?_
      -- j ≥ 2: 1/j² ≤ 1/(j(j-1)) = 1/(j-1) - 1/j
      obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hj
      have ⟨_, hge⟩ := hT p hp
      have hpe' : (p - 1) / 2 = j := hpe
      have hjr : (2 : ℝ) ≤ (j : ℝ) := by
        have : (2 : ℕ) ≤ j := by omega
        exact_mod_cast this
      have h1 : 1 / ((j : ℝ)) ^ 2 ≤ 1 / ((j : ℝ) * ((j : ℝ) - 1)) := by
        exact (div_le_div_iff_of_pos_left zero_lt_one (by positivity)
          (mul_pos (by linarith : (0 : ℝ) < (j : ℝ))
            (by linarith : (0 : ℝ) < (j : ℝ) - 1))).mpr (by nlinarith)
      have hdif : 1 / ((j : ℝ) * ((j : ℝ) - 1)) = 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) := by
        rw [div_sub_div (1 : ℝ) (1 : ℝ) (by linarith : ((j : ℝ) - 1) ≠ 0)
          (by linarith : (j : ℝ) ≠ 0)]
        field_simp
        ring
      calc 1 / (j : ℝ) ^ 2 ≤ 1 / ((j : ℝ) * ((j : ℝ) - 1)) := h1
        _ = 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) := hdif
    _ ≤ (1 / 4) * 1 := by
      refine mul_le_mul_of_nonneg_left (telescoping_bound _ hge2) (by norm_num)
    _ = 1 / 4 := by norm_num

/-- Every finite partial product of `f` is at least `9/16`. -/
private lemma netP_ge_916 (s : Finset ℕ) : 9 / 16 ≤ ∏ i ∈ s, f i := by
  classical
  let P : ℕ → Prop := fun p => p.Prime ∧ 3 ≤ p
  have hred : ∏ i ∈ s, f i = ∏ p ∈ s.filter P, f p := by
    obtain h2 : ∏ i ∈ s, f i = ∏ i ∈ s, (if P i then f i else 1) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : P i
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, f, ite_eq_right h]
    rw [h2, ← Finset.prod_filter P f]
  rw [hred]
  obtain hfeq : ∏ p ∈ s.filter P, f p = ∏ p ∈ s.filter P, (1 - aq p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨_, hcond⟩ := Finset.mem_filter.mp hp
    rw [f, ite_eq_left hcond]
    rfl
  rw [hfeq]
  by_cases h3 : (3 : ℕ) ∈ s.filter P
  · obtain herase : ∏ p ∈ s.filter P, (1 - aq p) =
      (1 - aq 3) * ∏ p ∈ (s.filter P).erase 3, (1 - aq p) :=
      (Finset.mul_prod_erase (s.filter P) (fun p => 1 - aq p) h3).symm
    rw [herase]
    have ha3 : (1 : ℝ) - aq 3 = 3 / 4 := by
      show 1 - 1 / ((3 : ℝ) - 1) ^ 2 = 3 / 4
      norm_num
    have hTail : ∑ p ∈ (s.filter P).erase 3, aq p ≤ 1 / 4 := by
      refine tail_bound _ fun p hp => ?_
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
      obtain ⟨_, hcond⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hpr, hge⟩ := hcond
      have hne4 : p ≠ 4 := by
        intro this
        subst this
        exact absurd hpr (by decide)
      exact ⟨hpr, by omega⟩
    have hha : ∀ p ∈ (s.filter P).erase 3, 0 ≤ aq p ∧ aq p ≤ 1 := by
      intro p hp
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
      obtain ⟨_, hcond⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hpr, hge⟩ := hcond
      have hne4 : p ≠ 4 := by
        intro this
        subst this
        exact absurd hpr (by decide)
      have h5 : (5 : ℕ) ≤ p := by omega
      have hjr : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h5
      exact ⟨by
        show 0 ≤ 1 / ((p : ℝ) - 1) ^ 2
        exact div_nonneg zero_le_one (sq_nonneg _), by
        exact (div_le_one (by nlinarith : (0 : ℝ) < ((p : ℝ) - 1) ^ 2)).mpr
          (by nlinarith)⟩
    have hprod : (3 / 4 : ℝ) ≤ ∏ p ∈ (s.filter P).erase 3, (1 - aq p) :=
      calc (3 / 4 : ℝ) = 1 - 1 / 4 := by norm_num
        _ ≤ 1 - ∑ p ∈ (s.filter P).erase 3, aq p := sub_le_sub_left hTail 1
        _ ≤ ∏ p ∈ (s.filter P).erase 3, (1 - aq p) := bernoulli_prod _ _ hha
    rw [ha3]
    calc 9 / 16 = (3 / 4 : ℝ) * (3 / 4) := by norm_num
      _ ≤ (3 / 4) * ∏ p ∈ (s.filter P).erase 3, (1 - aq p) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ (3 / 4 : ℝ))
  · have hT5 : ∀ p ∈ s.filter P, p.Prime ∧ 5 ≤ p := by
      intro p hp
      obtain ⟨_, hcond⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, hge⟩ := hcond
      refine ⟨hpr, ?_⟩
      have hne3 : p ≠ 3 := by
        intro this
        subst this
        exact h3 hp
      have hne4 : p ≠ 4 := by
        intro this
        subst this
        exact absurd hpr (by decide)
      omega
    have hTail : ∑ p ∈ s.filter P, aq p ≤ 1 / 4 := tail_bound _ hT5
    have hha : ∀ p ∈ s.filter P, 0 ≤ aq p ∧ aq p ≤ 1 := by
      intro p hp
      obtain ⟨_, hge⟩ := hT5 p hp
      have hjr : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge
      exact ⟨by
        show 0 ≤ 1 / ((p : ℝ) - 1) ^ 2
        exact div_nonneg zero_le_one (sq_nonneg _), by
        exact (div_le_one (by nlinarith : (0 : ℝ) < ((p : ℝ) - 1) ^ 2)).mpr
          (by nlinarith)⟩
    calc 9 / 16 ≤ 1 - 1 / 4 := by norm_num
      _ ≤ 1 - ∑ p ∈ s.filter P, aq p := sub_le_sub_left hTail 1
      _ ≤ ∏ p ∈ s.filter P, (1 - aq p) := bernoulli_prod _ _ hha

/-- The twin prime Euler product is positive and at least `9/16`. -/
lemma tprod_f_ge_916 : 9 / 16 ≤ ∏' p : ℕ, f p := by
  rw [tprod_f_eq_iInf]
  exact le_ciInf netP_ge_916

/-- Positivity of the Euler product. -/
lemma tprod_f_pos : 0 < ∏' p : ℕ, f p :=
  lt_of_lt_of_le (by norm_num) tprod_f_ge_916
/-! ## Block 3: the log-power integral diverges to infinity -/

/-- For `k ≥ 1` and `t ≥ 2`: `(log t)^k ≤ k^k * t`. -/
private lemma log_pow_le (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : (2 : ℝ) ≤ t) :
    (Real.log t) ^ k ≤ (k : ℝ) ^ k * t := by
  have ht0 : (0 : ℝ) < t := by linarith
  have h1k : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hr : Real.log (t ^ (1 / (k : ℝ))) = (1 / (k : ℝ)) * Real.log t :=
    Real.log_rpow ht0 (1 / (k : ℝ))
  have hpos : (0 : ℝ) < t ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos ht0 _
  have hsub : (1 / (k : ℝ)) * Real.log t ≤ t ^ (1 / (k : ℝ)) - 1 := by
    rw [← hr]
    exact Real.log_le_sub_one_of_pos hpos
  have hle : Real.log t ≤ (k : ℝ) * t ^ (1 / (k : ℝ)) := by
    calc Real.log t = (k : ℝ) * ((1 / (k : ℝ)) * Real.log t) := by field_simp
      _ ≤ (k : ℝ) * (t ^ (1 / (k : ℝ)) - 1) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ (k : ℝ) * t ^ (1 / (k : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
  have hlog0 : (0 : ℝ) ≤ Real.log t := Real.log_nonneg (by linarith)
  calc (Real.log t) ^ k ≤ ((k : ℝ) * t ^ (1 / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ hlog0 hle k
    _ = (k : ℝ) ^ k * (t ^ (1 / (k : ℝ))) ^ k := by rw [mul_pow]
    _ = (k : ℝ) ^ k * t := by
      have hy : (t ^ (1 / (k : ℝ))) ^ (k : ℕ) = t := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ t),
          show (1 / (k : ℝ)) * (k : ℝ) = (1 : ℝ) by field_simp, Real.rpow_one]
      rw [hy]

/-- Lower bound for the truncated log-power integral. -/
private lemma integral_log_pow_ge (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : (2 : ℝ) ≤ x) :
    (1 / ((k : ℝ) ^ k)) * Real.log (x / 2) ≤
      ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ k := by
  have hmin : min (2 : ℝ) x = (2 : ℝ) := min_eq_left hx
  have hI1 : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t) MeasureTheory.volume (2 : ℝ) x := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div continuousOn_id fun t ht =>
      (show (0 : ℝ) < t from by
        obtain ⟨h1, h2⟩ := ht
        rw [hmin] at h1
        linarith).ne'
  have hI2 : IntervalIntegrable
      (fun t : ℝ => (1 / ((k : ℝ) ^ k)) * (1 / t)) MeasureTheory.volume (2 : ℝ) x :=
    hI1.const_mul _
  have hI3 : IntervalIntegrable
      (fun t : ℝ => 1 / (Real.log t) ^ k) MeasureTheory.volume (2 : ℝ) x := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div continuousOn_const ?_ fun t ht => ?_
    · exact (ContinuousOn.pow Real.continuousOn_log k).mono fun y hy => by
        obtain ⟨h1, h2⟩ := hy
        rw [hmin] at h1
        exact ne_of_gt (by linarith)
    · have ht2 : (2 : ℝ) ≤ t := by
        obtain ⟨h1, h2⟩ := ht
        rw [hmin] at h1
        linarith
      exact pow_ne_zero k (ne_of_gt (Real.log_pos (by linarith)))
  have hpw : ∀ t ∈ Set.Icc (2 : ℝ) x,
      (1 / ((k : ℝ) ^ k)) * (1 / t) ≤ 1 / (Real.log t) ^ k := by
    intro t ht
    obtain ⟨h1, h2⟩ := ht
    have hle := log_pow_le k hk t h1
    have hkt : (0 : ℝ) < (k : ℝ) ^ k * t := by
      refine mul_pos (pow_pos (by exact_mod_cast hk) k) ?_
      linarith
    have hL : (0 : ℝ) < Real.log t ^ k := pow_pos (Real.log_pos (by linarith)) k
    rw [show ((1 : ℝ) / ((k : ℝ) ^ k)) * (1 / t) = 1 / ((k : ℝ) ^ k * t) by field_simp]
    exact (div_le_div_iff_of_pos_left zero_lt_one hkt hL).mpr hle
  have hint : ∫ t in (2 : ℝ)..x, (1 : ℝ) / t = Real.log (x / 2) := by
    have hF : ∀ t ∈ Set.uIcc (2 : ℝ) x, HasDerivAt Real.log ((1 : ℝ) / t) t := by
      intro t ht
      obtain ⟨h1, h2⟩ := ht
      rw [hmin] at h1
      have htne : (t : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < t).ne'
      exact ((hasDerivAt_id t).log (by simpa using htne)).congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hI1,
      ← Real.log_div (by linarith : (x : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  calc (1 / ((k : ℝ) ^ k)) * Real.log (x / 2)
      = (1 / ((k : ℝ) ^ k)) * ∫ t in (2 : ℝ)..x, (1 : ℝ) / t := by rw [← hint]
    _ = ∫ t in (2 : ℝ)..x, (1 / ((k : ℝ) ^ k)) * (1 / t) :=
        (intervalIntegral.integral_const_mul (1 / (k : ℝ) ^ k)
          (fun t : ℝ => (1 : ℝ) / t)).symm
    _ ≤ ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ k :=
        intervalIntegral.integral_mono_on hx hI2 hI3 hpw

/-- The truncated log-power integral diverges to infinity. -/
lemma log_integral_tendsto (k : ℕ) :
    Filter.Tendsto (fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ k)
      Filter.atTop Filter.atTop := by
  cases k with
  | zero =>
    refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 2, fun x hx => ?_⟩
    have hcalc : ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ (0 : ℕ) = x - 2 := by
      simp only [pow_zero, div_one]
      rw [intervalIntegral.integral_const]
      ring
    rw [hcalc]
    linarith
  | succ m =>
    refine Filter.tendsto_atTop_atTop.mpr fun b => ?_
    have hdiv : Filter.Tendsto (fun x : ℝ => x / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun c => ⟨2 * c, fun x hx => by linarith⟩
    obtain ⟨i, hi⟩ := (Filter.tendsto_atTop_atTop.1
      (Real.tendsto_log_atTop.comp hdiv)) (b * ((m + 1 : ℝ)) ^ (m + 1))
    refine ⟨max i (2 : ℝ), fun a ha => ?_⟩
    obtain ⟨hilea, h2a⟩ := max_le_iff.mp ha
    calc b = (1 / ((m + 1 : ℝ)) ^ (m + 1)) * (b * ((m + 1 : ℝ)) ^ (m + 1)) := by field_simp
      _ ≤ (1 / ((m + 1 : ℝ)) ^ (m + 1)) * Real.log (a / 2) :=
        mul_le_mul_of_nonneg_left (hi a hilea) (by positivity)
      _ ≤ ∫ t in (2 : ℝ)..a, 1 / (Real.log t) ^ (m + 1) := by
        convert integral_log_pow_ge (m + 1) (by omega) a h2a using 1
        simp only [Nat.cast_add, Nat.cast_one]
