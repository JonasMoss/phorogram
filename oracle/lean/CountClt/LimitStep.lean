module

public import CountClt.LimitFit
public import SharpCount.InnerStep
import Mathlib.Tactic

/-! # One step from a partition to the mesh

Sections 4.2 to 4.4 of `oracle/notes/variance-limit-lean.md`. Both ends of the window are knots of
the partition B. A step goes from a knot s to a knot t. All knots between them lie within ρ of s or
of t. The statements are for one sample. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot SharpRisk SharpCount OracleCount.AlmostSure

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}

theorem pt_strict {u D : ℝ} (hD : 0 < D) {i j : ℕ} (h : i < j) : pt u D i < pt u D j := by
  have : (i:ℝ) < j := by exact_mod_cast h
  unfold pt; gcongr

theorem pt_mono {u D : ℝ} (hD : 0 < D) {i j : ℕ} (h : i ≤ j) : pt u D i ≤ pt u D j := by
  have : (i:ℝ) ≤ j := by exact_mod_cast h
  unfold pt; gcongr

theorem lt_of_pt {u D : ℝ} (hD : 0 < D) {i j : ℕ} (h : pt u D i < pt u D j) : i < j := by
  by_contra! hc
  exact (pt_mono hD hc).not_gt h

/-- Rounding down to the mesh. -/
theorem exists_mesh_cell {u D s : ℝ} (hD : 0 < D) (h : u ≤ s) :
    ∃ i, s ∈ Ico (pt u D i) (pt u D (i+1)) := by
  have h0 : 0 ≤ (s-u)/D := div_nonneg (by linarith) hD.le
  have e1 := (le_div_iff₀ hD).mp (Nat.floor_le h0)
  have e2 := (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one ((s-u)/D))
  exact ⟨⌊(s-u)/D⌋₊, by unfold pt; linarith, by unfold pt; push_cast; linarith⟩

/-- **Induction over the steps.** The cost of a step is bounded by the increments of a function of
the knot and a function of the mesh point. -/
theorem knot_chain {c : ℕ → ℕ → ℝ} {Ψ : ℝ → ℝ} {Γ : ℕ → ℝ} {u v D ρ : ℝ} {k : ℕ} (hD : 0 < D)
    (hv : v = pt u D k) (hρ : D < ρ) (hw : u + ρ ≤ v) (ku : SharpRisk.IsKnot B u)
    (kv : SharpRisk.IsKnot B v)
    (hstep : ∀ s t i j, SharpRisk.IsKnot B s → SharpRisk.IsKnot B t → u ≤ s → s + ρ ≤ t → t ≤ v →
      (∀ y ∈ Ioo (s+ρ) (t-ρ), ¬ SharpRisk.IsKnot B y) → i < j → j ≤ k →
      s ∈ Ico (pt u D i) (pt u D (i+1)) → t ∈ Ico (pt u D j) (pt u D (j+1)) →
      c i j ≤ Ψ t - Ψ s + (Γ j - Γ i)) :
    opt c k ≤ Ψ v - Ψ u + (Γ k - Γ 0) := by
  classical
  let K := (finite_knots B).toFinset
  have hK (x : ℝ) : x ∈ K ↔ SharpRisk.IsKnot B x := by simp [K]
  have hvk : v ∈ Ico (pt u D k) (pt u D (k+1)) := ⟨hv.ge, hv.trans_lt (pt_strict hD k.lt_succ_self)⟩
  have main (N : ℕ) : ∀ s i, SharpRisk.IsKnot B s → u ≤ s → s + ρ ≤ v →
      s ∈ Ico (pt u D i) (pt u D (i+1)) → (K.filter (s < ·)).card = N →
      opt c k ≤ opt c i + (Ψ v - Ψ s + (Γ k - Γ i)) := by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro s i ks hus hsv hsi hN
      have hρ0 := hD.trans hρ
      obtain ⟨t, htm, hmin⟩ := Finset.exists_min_image (K.filter (s+ρ ≤ ·)) id
        ⟨v, Finset.mem_filter.mpr ⟨(hK v).mpr kv, hsv⟩⟩
      obtain ⟨htK, hst⟩ := Finset.mem_filter.mp htm
      have kt := (hK t).mp htK
      have htv : t ≤ v := hmin v (Finset.mem_filter.mpr ⟨(hK v).mpr kv, hsv⟩)
      have hno (y : ℝ) (h1 : s+ρ < y) (h2 : y < t) : ¬ SharpRisk.IsKnot B y := fun ky =>
        (hmin y (Finset.mem_filter.mpr ⟨(hK y).mpr ky, h1.le⟩)).not_gt h2
      have hsi2 := hsi.2
      rw [pt_succ] at hsi2
      rcases le_or_gt (t+ρ) v with h | h
      · obtain ⟨j, hj⟩ := exists_mesh_cell hD (show u ≤ t by linarith)
        have hij : i < j := lt_of_pt hD (by
          have := hj.2
          rw [pt_succ] at this
          linarith [hsi.1])
        have hjk : j < k := lt_of_pt hD (by rw [← hv]; linarith [hj.1])
        have h1 := hstep s t i j ks kt hus hst htv
          (fun y hy => hno y hy.1 (by linarith [hy.2])) hij hjk.le hsi hj
        have h2 := ih _ (by
          rw [← hN]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
            ⟨t, Finset.mem_filter.mpr ⟨htK, by linarith⟩, by simp⟩)
          intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hx1, by linarith⟩) t j kt (by linarith) h hj rfl
        linarith [opt_le c hij]
      · have hik : i < k := lt_of_pt hD (by rw [← hv]; linarith [hsi.1])
        have h1 := hstep s v i k ks kv hus hsv le_rfl
          (fun y hy => hno y hy.1 (by linarith [hy.2])) hik le_rfl hsi hvk
        linarith [opt_le c hik]
  have h0 : u ∈ Ico (pt u D 0) (pt u D (0+1)) := by
    rw [pt_succ]; simp [pt, hD]
  have := main _ u 0 ku le_rfl hw h0 rfl
  rwa [opt_zero, zero_add] at this

/-- Cutting pieces from both ends changes the bias little. -/
theorem bias_shrink (hD : Dens f g) {l p q r : ℝ} (hlp : l ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) :
    bias f l r ≤ bias f p q + ((p-l) + (r-q)) * ((r-l) * ∫ x in l..r, g x ^ 2) := by
  have hf := hD.cont
  have hlr := hlp.trans (hpq.trans hqr)
  obtain ⟨y, hy, he⟩ := mean_value hf hpq
  have hi (a b : ℝ) : IntervalIntegrable (fun x => (f y - f x)^2) volume a b :=
    ((continuous_const.sub hf).pow 2).intervalIntegrable _ _
  have h1 := bias_le hf hlr (f y)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi l p) (hi p r),
    ← intervalIntegral.integral_add_adjacent_intervals (hi p q) (hi q r)] at h1
  have key (a b : ℝ) (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
      (∫ x in a..b, (f y - f x)^2) ≤ (b-a) * ((r-l) * ∫ x in l..r, g x ^ 2) := by
    have h2 : (∫ x in a..b, (f y - f x)^2) ≤ ∫ _ in a..b, (r-l) * ∫ x in l..r, g x ^ 2 :=
      intervalIntegral.integral_mono_on hab (hi a b) intervalIntegrable_const fun x hx =>
        incr_sq hD ⟨hlp.trans hy.1, hy.2.trans hqr⟩ ⟨ha.trans hx.1, hx.2.trans hb⟩
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h2
  simp_rw [fun x => sub_sq_comm (f x) (f y)] at he
  have k1 := key l p le_rfl hlp (hpq.trans hqr)
  have k2 := key q r (hlp.trans hpq) hqr le_rfl
  rw [he]
  linarith

/-- **Cost of a step.** -/
theorem step_cost (hF : Dens f g) (hn : 0 < n) (hX : ∀ i, 0 ≤ X i) (hB : FreePartition B)
    {u v D ρ θ μ G s t : ℝ} {i j : ℕ} (hD : 0 < D) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1/3) (hDρ : D ≤ θ*ρ) (hρ : 0 < ρ)
    (hg : ∀ p q, u ≤ p → p ≤ q → q ≤ v → (∫ x in p..q, g x ^ 2) ≤ G^2*(q-p))
    (ks : SharpRisk.IsKnot B s) (kt : SharpRisk.IsKnot B t) (hst : s + ρ ≤ t)
    (htv : t ≤ v) (hno : ∀ y ∈ Ioo (s+ρ) (t-ρ), ¬ SharpRisk.IsKnot B y) (hij : i < j)
    (hsi : s ∈ Ico (pt u D i) (pt u D (i+1))) (htj : t ∈ Ico (pt u D j) (pt u D (j+1)))
    (m1 : |n*massErr f X (pt u D i) s| ≤ μ) (m2 : |n*massErr f X (pt u D j) t| ≤ μ) :
    cellCost f X u D i j ≤ (1+3*θ)*(n*sqErr f X B s t) + 8*μ^2/(θ*n*ρ^2)*(t-s) +
      3*n*ρ*G^2*(v-u)*(pt u D j - pt u D i) := by
  have hf := hF.cont
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsi2 := hsi.2
  have htj2 := htj.2
  have hsi1 := hsi.1
  have htj1 := htj.1
  rw [pt_succ] at hsi2 htj2
  have hDρ' : D < ρ := by nlinarith
  have hpp := pt_strict (u := u) hD hij
  have hup : u ≤ pt u D i := by
    have := pt_mono (u := u) hD (Nat.zero_le i)
    simpa [pt] using this
  set a := pt u D i
  set b := pt u D j
  have ms := ks.mem hB
  have mt := kt.mem hB
  have hst' : s < t := by linarith
  -- the middle piece
  let p := min (s+ρ) b
  let q := max p (t-ρ)
  have hsb : s ≤ b := by linarith
  have hsp : s ≤ p := le_min (by linarith) hsb
  have hpq : p ≤ q := le_max_left _ _
  have hqb : q ≤ b := max_le (min_le_right _ _) (by linarith)
  have hnop : ∀ x ∈ Ioo p q, ¬ SharpRisk.IsKnot B x := fun x hx => by
    have h1 : x < t-ρ := by
      rcases lt_max_iff.mp hx.2 with h | h
      · exact absurd hx.1 h.not_gt
      · exact h
    refine hno x ⟨?_, h1⟩
    rcases min_lt_iff.mp hx.1 with h | h
    · exact h
    · linarith
  obtain ⟨c, hc⟩ := const_of_no_knot X hB (ms.1.trans hsp) (hqb.trans (htj1.trans mt.2)) hnop
  have h1 := split_square hf hst' hsp hpq (hqb.trans htj1) (hist_int X hB ms.1 hst'.le mt.2)
    (hist_sq_int X hB ms.1 hst'.le mt.2) hc
  rw [knot_integral hF hn hX hB hst'.le ks kt] at h1
  change _ ≤ sqErr f X B s t at h1
  have h2 := bias_shrink hF (hsi1.trans hsp) hpq hqb
  have h3 := hg a b hup hpp.le (htj1.trans htv)
  have hw := sub_pos.mpr hpp
  have h4 : bias f a b ≤ bias f p q + 3*ρ*(G^2*(v-u)*(b-a)) := by
    refine h2.trans (add_le_add_right ?_ _)
    have e1 : (p-a) + (b-q) ≤ 3*ρ := by
      have := min_le_left (s+ρ) b
      have := le_max_right p (t-ρ)
      simp only [p, q] at *
      linarith
    have e2 : (b-a) * ∫ x in a..b, g x ^ 2 ≤ G^2*(v-u)*(b-a) := by
      have e3 : b - a ≤ v - u := by linarith
      calc _ ≤ (b-a)*(G^2*(b-a)) := by gcongr
        _ ≤ (b-a)*(G^2*(v-u)) := by gcongr
        _ = _ := by ring
    have e4 : 0 ≤ (b-a) * ∫ x in a..b, g x ^ 2 := mul_nonneg hw.le
      (intervalIntegral.integral_nonneg_of_forall hpp.le fun _ => sq_nonneg _)
    exact mul_le_mul e1 e2 e4 (by positivity)
  -- the noise
  have hvv : 0 < t-s := by linarith
  have a3 : (n:ℝ)*massErr f X a b = n*massErr f X s t + n*massErr f X a s - n*massErr f X b t := by
    rw [← mul_add, ← mul_sub]
    have e1 := massErr_join (f := f) (X := X) hsi1 hst'.le
    have e2 := massErr_join (f := f) (X := X) hpp.le htj1
    congr 1; linarith
  have a4 : (1-θ)*(t-s) ≤ b - a := by nlinarith
  have hs (x : ℝ) (h : |x| ≤ μ) : x^2 ≤ μ^2/n*(n*1) := by
    rw [mul_one, div_mul_cancel₀ _ hn'.ne', ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have a5 := charge_round (A := n*massErr f X s t) hn' hvv hθ hθ1 a4 (hs _ m1) (hs _ m2)
  rw [← a3] at a5
  have a6 (x y : ℝ) : (n*x)^2/(n*y) = n*(x^2/y) := by
    rw [mul_pow, pow_two (n:ℝ), mul_assoc, mul_div_mul_left _ _ hn'.ne', mul_div_assoc]
  rw [a6, a6] at a5
  have a7 : 8*(μ^2/n)/θ*(1/(t-s)) ≤ 8*μ^2/(θ*n*ρ^2)*(t-s) := by
    have : 1/(t-s) ≤ (t-s)/ρ^2 := by
      rw [div_le_div_iff₀ hvv (by positivity), one_mul]
      calc ρ^2 = ρ*ρ := by ring
        _ ≤ (t-s)*(t-s) := by gcongr <;> linarith
    calc _ ≤ 8*(μ^2/n)/θ*((t-s)/ρ^2) := by gcongr
      _ = _ := by field_simp
  rw [cellCost, binLossOf_bias hf X hpp, mul_add]
  have hb := bias_nonneg (f := f) hpq
  have b1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith : 0 ≤ 1+3*θ) hn'.le)
  have b2 : (n:ℝ)*bias f p q ≤ (1+3*θ)*n*bias f p q :=
    mul_le_mul_of_nonneg_right (by nlinarith) hb
  have b3 := mul_le_mul_of_nonneg_left h4 hn'.le
  linarith

/-- An integral is bounded by the energy. -/
theorem count_move {h : ℝ → ℝ} {x y r E : ℝ} (hxy : x ≤ y)
    (h1 : IntervalIntegrable h volume x y) (h2 : IntervalIntegrable (fun z => h z ^ 2) volume x y)
    (hE : n * (∫ z in x..y, h z ^ 2) ≤ E) (hr : n*(y-x) ≤ r) :
    n * |∫ z in x..y, h z| ≤ √(r*E) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h0 : 0 ≤ ∫ z in x..y, h z ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hxy fun _ => sq_nonneg _
  have hc : (∫ z in x..y, h z)^2 ≤ (y-x) * ∫ z in x..y, h z ^ 2 := by
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    · exact integral_cauchy hlt h1 h2
  refine Real.le_sqrt_of_sq_le ?_
  have hyx := sub_nonneg.mpr hxy
  calc (n * |∫ z in x..y, h z|)^2 = n^2 * (∫ z in x..y, h z)^2 := by rw [mul_pow, sq_abs]
    _ ≤ n^2 * ((y-x) * ∫ z in x..y, h z ^ 2) := by gcongr
    _ = (n*(y-x)) * (n * ∫ z in x..y, h z ^ 2) := by ring
    _ ≤ r*E := mul_le_mul hr hE (by positivity) (le_trans (by positivity) hr)

/-- **One point of a step.** The distances of the empirical counts to the bin [p₀,p₁) and to the
histogram are close. Here s and e are the knots that are rounded to p₀ and p₁. -/
theorem step_point (hD : Dens f g) (hX : ∀ i, 0 ≤ X i) (hB : FreePartition B)
    {p₀ p₁ q x s e D ρ r E μ : ℝ} (h0 : 0 ≤ p₀) (hq : p₀ ≤ q) (hqx : q ≤ x) (hx : x ≤ p₁)
    (hxq : x-q ≤ D) (hp : p₀ < p₁) (hs0 : p₀ ≤ s) (hsD : s-p₀ ≤ D) (hs1 : s ≤ p₁) (he : p₁ ≤ e)
    (heD : e-p₁ ≤ D) (hDρ : D ≤ ρ) (ks : SharpRisk.IsKnot B s) (ke : SharpRisk.IsKnot B e)
    (hno : ∀ y ∈ Ioo (s+ρ) (e-ρ), ¬ SharpRisk.IsKnot B y) (hE1 : n*sqErr f X B p₀ e ≤ E)
    (hE2 : n*binLossOf f X p₀ p₁ ≤ E) (hr : n*(ρ+D) ≤ r) (m1 : |n*massErr f X p₀ s| ≤ μ)
    (m2 : |n*massErr f X p₁ e| ≤ μ) (m3 : |n*massErr f X q x| ≤ μ) :
    |n*(sampleMass X p₀ q - (q-p₀)*sampleHeight X p₀ p₁) - gap X B x| ≤ 2*μ + 3*√(r*E) := by
  have hf := hD.cont
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hD0 : 0 ≤ D := (sub_nonneg.mpr hs0).trans hsD
  have he1 : e ≤ 1 := (ke.mem hB).2
  rw [abs_mul, abs_of_nonneg hn0] at m1 m2 m3
  let c := sampleHeight X p₀ p₁
  let u (y : ℝ) : ℝ := (∫ z in (0:ℝ)..y, histogram X B z) - prim f y
  let w (y : ℝ) : ℝ := leftCDF X p₀ + (y-p₀)*c - prim f y
  have hw : 0 < p₁-p₀ := sub_pos.mpr hp
  have hu (y z : ℝ) (h1 : p₀ ≤ y) (h2 : y ≤ z) (h3 : z ≤ e) (h4 : z-y ≤ ρ+D) :
      n*|u z - u y| ≤ √(r*E) := by
    have h5 := hist_int X hB (h0.trans h1) h2 (h3.trans he1)
    have h6 : u z - u y = ∫ v in y..z, (histogram X B v - f v) := by
      rw [intervalIntegral.integral_sub h5 (hf.intervalIntegrable _ _), ← prim_sub hf,
        ← intervalIntegral.integral_interval_sub_left
          (hist_int X hB le_rfl (h0.trans (h1.trans h2)) (h3.trans he1))
          (hist_int X hB le_rfl (h0.trans h1) (h2.trans (h3.trans he1)))]
      unfold u; ring
    rw [h6]
    refine count_move h2 (h5.sub (hf.intervalIntegrable _ _))
      (hist_err_int hf X hB (h0.trans h1) h2 (h3.trans he1)) ?_
      ((mul_le_mul_of_nonneg_left h4 hn0).trans hr)
    exact (mul_le_mul_of_nonneg_left (sqErr_mono hf hB h0 h1 h2 h3 he1) hn0).trans hE1
  have hwm (y z : ℝ) (h1 : p₀ ≤ y) (h2 : y ≤ z) (h3 : z ≤ p₁) (h4 : z-y ≤ ρ+D) :
      n*|w z - w y| ≤ √(r*E) := by
    have h6 : w z - w y = ∫ v in y..z, (c - f v) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
        ← prim_sub hf, intervalIntegral.integral_const, smul_eq_mul]
      unfold w; ring
    have h7 (a b : ℝ) : IntervalIntegrable (fun v => (c - f v)^2) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [h6]
    refine count_move h2 (Continuous.intervalIntegrable (by fun_prop) _ _) (h7 _ _) ?_
      ((mul_le_mul_of_nonneg_left h4 hn0).trans hr)
    refine (mul_le_mul_of_nonneg_left ?_ hn0).trans hE2
    unfold binLossOf
    simp only [fun v => sub_sq_comm c (f v)] at h7 ⊢
    exact intervalIntegral.integral_mono_interval h1 h2 h3
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (h7 _ _)
  have hm (y z : ℝ) (h : y ≤ z) : massErr f X y z =
      (leftCDF X z - prim f z) - (leftCDF X y - prim f y) := by
    rw [massErr, sampleMass_eq X h]; ring
  have us : u s = leftCDF X s - prim f s := by
    have := hB.at_knot hX (ks.mem hB) (ks.sep hB)
    simp only [u, this]
  have ue : u e = leftCDF X e - prim f e := by
    have := hB.at_knot hX (ke.mem hB) (ke.sep hB)
    simp only [u, this]
  have w0 : w p₀ = leftCDF X p₀ - prim f p₀ := by unfold w; ring
  have hc : (p₁-p₀)*c = leftCDF X p₁ - leftCDF X p₀ := by
    unfold c sampleHeight
    rw [sampleMass_eq X hp.le]; field_simp
  have w1 : w p₁ = leftCDF X p₁ - prim f p₁ := by unfold w; rw [hc]; ring
  have tri3 (α β γ : ℝ) : n*|α+β+γ| ≤ n*|α| + n*|β| + n*|γ| := by
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_three _ _ _) hn0
  -- near the first knot
  have near (y : ℝ) (h1 : p₀ ≤ y) (h2 : y ≤ s+ρ) (h3 : y ≤ p₁) :
      n*|u y - w y| ≤ μ + 2*√(r*E) := by
    have e1 : u y - w y = (u y - u s) + massErr f X p₀ s + (w p₀ - w y) := by
      rw [hm _ _ hs0, us, w0]; ring
    have e2 : n*|u y - u s| ≤ √(r*E) := by
      rcases le_total s y with h | h
      · exact hu s y hs0 h (h3.trans he) (by linarith)
      · rw [abs_sub_comm]; exact hu y s h1 h (hs1.trans he) (by linarith)
    have e3 : n*|w p₀ - w y| ≤ √(r*E) := by
      rw [abs_sub_comm]; exact hwm p₀ y le_rfl h1 h3 (by linarith)
    rw [e1]
    linarith [tri3 (u y - u s) (massErr f X p₀ s) (w p₀ - w y)]
  -- near the last knot
  have near' (y : ℝ) (h1 : p₀ ≤ y) (h2 : e-ρ ≤ y) (h3 : y ≤ p₁) :
      n*|u y - w y| ≤ μ + 2*√(r*E) := by
    have e1 : u y - w y = (u y - u e) + massErr f X p₁ e + (w p₁ - w y) := by
      rw [hm _ _ he, ue, w1]; ring
    have e2 : n*|u y - u e| ≤ √(r*E) := by
      rw [abs_sub_comm]; exact hu y e h1 (h3.trans he) le_rfl (by linarith)
    have e3 : n*|w p₁ - w y| ≤ √(r*E) := hwm y p₁ h1 h3 le_rfl (by linarith)
    rw [e1]
    linarith [tri3 (u y - u e) (massErr f X p₁ e) (w p₁ - w y)]
  have hmain : n*|u x - w x| ≤ μ + 2*√(r*E) := by
    rcases le_total x (s+ρ) with h | h
    · exact near x (hq.trans hqx) h hx
    rcases le_total (e-ρ) x with h' | h'
    · exact near' x (hq.trans hqx) h' hx
    obtain ⟨c', hc'⟩ := const_of_no_knot X hB (by linarith : 0 ≤ s+ρ) (by linarith : e-ρ ≤ 1) hno
    have aff (y : ℝ) (h1 : s+ρ ≤ y) (h2 : y ≤ e-ρ) :
        u y - w y = (u (s+ρ) - w (s+ρ)) + (y-(s+ρ))*(c'-c) := by
      have h3 : (∫ z in (s+ρ)..y, histogram X B z) = (y-(s+ρ))*c' := by
        rw [intervalIntegral.integral_of_le h1, ← integral_Ico_eq_integral_Ioc,
          setIntegral_congr_fun (g := fun _ => c') measurableSet_Ico
            fun z hz => hc' z ⟨hz.1, hz.2.trans_le h2⟩,
          integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1,
          intervalIntegral.integral_const, smul_eq_mul]
      rw [← intervalIntegral.integral_interval_sub_left
        (hist_int X hB le_rfl (by linarith) (by linarith))
        (hist_int X hB le_rfl (by linarith) (by linarith))] at h3
      unfold u w
      linear_combination h3
    have b0 := near (s+ρ) (by linarith) le_rfl (h.trans hx)
    have b1 := near' (e-ρ) (by linarith) le_rfl (by linarith)
    rcases hn0.eq_or_lt with hn | hn
    · rw [← hn, zero_mul] at b0 ⊢; exact b0
    rw [mul_comm, ← le_div_iff₀ hn] at b0 b1 ⊢
    rw [aff (e-ρ) (h.trans h') le_rfl] at b1
    rw [aff x h h']
    exact affine_bound h h' b0 b1
  have e0 : n*(sampleMass X p₀ q - (q-p₀)*sampleHeight X p₀ p₁) - gap X B x =
      n*(-massErr f X q x + (w x - w q) + (u x - w x)) := by
    rw [hm _ _ hqx, gap, sampleMass_eq X hq]
    unfold u w c
    ring
  rw [e0, abs_mul, abs_of_nonneg hn0]
  refine (tri3 _ _ _).trans ?_
  rw [abs_neg]
  linarith [hwm q x hq hqx hx (by linarith)]

end OracleCount.CLT
