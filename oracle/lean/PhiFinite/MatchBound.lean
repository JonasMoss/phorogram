module

public import PhiFinite.CellsSpread
import Mathlib.Tactic

/-! # The mean cost of the optimal chain

Stage 6, part D, Step 3 of section 8 in `oracle/notes/phi-law-finite.md`. The mean cost of the
optimal chain is close to `sharpC` times the length, for every set S of forbidden odd points.

* `best_mean_ge`: the lower bound, on every mesh.
* `chain_mean`: the upper bound, on fine meshes. The chain is compared with one on the points 2qk,
  where 2qδ is close to a fixed small w. The least cost there is known by `modelRisk_near`. -/

open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (path cst tot best)

theorem best_integrable {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    Integrable (fun g => best (cst δ (path δ g)) 0 m) gaussLaw :=
  SharpCount.Mesh.best_cst_integrable hδ 0 m

/-- The least cost on every mesh, by the definition of `sharpC`. -/
theorem best_mean_ge {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    sharpC * (δ*m) ≤ ∫ g, best (cst δ (path δ g)) 0 m ∂gaussLaw := by
  rw [← SharpCount.Mesh.modelRisk_eq hδ]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [modelRisk_zero]
  · rw [mul_comm δ]; exact sharpC_mul_le hδ hm

variable {δ e : ℝ} {b : ℕ → ℝ} {i j m n p : ℕ}

theorem base_model (hδ : 0 < δ) (g : ℕ → ℝ) (h : i ≤ j) :
    baseCost (δ * √δ) g i j = modelCost 1 1 δ g i j := by
  rw [baseCost, modelCost, psum_sub g h, mul_pow δ, Real.sq_sqrt hδ.le]
  ring

/-- Penalty and tax are at most these terms. -/
theorem finCost_model (hδ : 0 < δ) (he : 0 < e) (g : ℕ → ℝ) (h : i < j) :
    finCost δ e b g i j ≤ modelCost 1 1 δ g i j + e / ((j:ℝ) - i) +
      2 * √e * √δ * (δ * ((j:ℝ) - i)) + b j := by
  have hn := len_pos h
  have h1 : √e * (δ * √δ) * ((j:ℝ) - i) * (flagF g i + flagF g j) ≤
      √e * (δ * √δ) * ((j:ℝ) - i) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [flagF_le_one g i, flagF_le_one g j]) (by positivity)
  have h2 : 2 * √e * √δ * (δ * ((j:ℝ) - i)) = √e * (δ * √δ) * ((j:ℝ) - i) * 2 := by ring
  rw [finCost, base_model hδ g h.le, h2]
  linarith

theorem opt_linear (c : ℕ → ℕ → ℝ) (D : ℝ) (m : ℕ) :
    opt (fun i j => c i j + D * ((j:ℝ) - i)) m ≤ opt c m + D * m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq c hm
      have h1 := opt_le (fun i j => c i j + D * ((j:ℝ) - i)) hi
      have h2 := ih i hi
      rw [he]
      linarith

/-- Chains on the multiples of p. -/
theorem opt_spread (hp : 0 < p) (c : ℕ → ℕ → ℝ) (m : ℕ) :
    opt c (p*m) ≤ opt (fun i j => c (p*i) (p*j)) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq (fun i j => c (p*i) (p*j)) hm
      have h1 := opt_le c ((Nat.mul_lt_mul_left hp).2 hi)
      rw [he]
      linarith [ih i hi]

/-- The penalised cost of the least chain on the multiples of p. -/
theorem opt_coarse (hδ : 0 < δ) (he : 0 < e) (hp : 0 < p) (hb : ∀ k, b (p*k) = 0) (g : ℕ → ℝ)
    (m : ℕ) : opt (finCost δ e b g) (p*m) ≤
      opt (modelCost 1 1 (p*δ) (groupSum p g)) m + (e/p + 2 * √e * √δ * (p*δ)) * m := by
  have hp' : (0:ℝ) < p := Nat.cast_pos.2 hp
  refine (opt_spread hp _ m).trans (le_trans (opt_mono fun i j h _ => ?_) (opt_linear _ _ m))
  have hn := len_pos h
  have h1 : (1:ℝ) ≤ (j:ℝ) - i := by
    have : ((i+1 : ℕ) : ℝ) ≤ j := Nat.cast_le.2 h
    push_cast at this; linarith
  have h2 := finCost_model (b := b) hδ he g ((Nat.mul_lt_mul_left hp).2 h)
  rw [hb, add_zero, modelCost_group _ _ _ hp g _ _ h] at h2
  push_cast at h2
  rw [← mul_sub] at h2
  have h3 : e / (p * ((j:ℝ) - i)) ≤ e/p * ((j:ℝ) - i) := by
    rw [← div_div]
    exact (div_le_self (by positivity) h1).trans (le_mul_of_one_le_right (by positivity) h1)
  linarith

theorem chain_integrable (δ e : ℝ) (hδ : 0 < δ) (he : 0 < e) (S : Set ℕ) (M : ℕ) :
    Integrable (fun g => opt (finCost δ e (wall δ e S M g) g) M) gaussLaw := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [opt_zero]
  have hc (g : ℕ → ℝ) (i j : ℕ) (h : i < j) : 0 ≤ finCost δ e (wall δ e S M g) g i j :=
    finCost_nonneg hδ he (wall_nonneg hδ he g j) g h
  obtain ⟨K, hK⟩ : ∃ K, K = e / ((M:ℝ) - (0:ℕ)) + 2 * √e * √δ * (δ * ((M:ℝ) - (0:ℕ))) := ⟨_, rfl⟩
  refine ((((modelCost_integrable 1 1 δ 0 M).add (integrable_const K)).const_mul 2).add
    (integrable_const 1)).mono' (opt_measurable (finCost_measurable δ e
      (wall_measurable δ e S M)) M).aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (opt_nonneg (hc g) M)]
  refine (opt_le_one _ hM).trans ?_
  have h1 := finCost_model (b := 0) hδ he g hM
  have h2 : 0 ≤ finCost δ e 0 g 0 M := finCost_nonneg hδ he le_rfl g hM
  have h3 : wall δ e S M g M ≤ 1 + finCost δ e 0 g 0 M := by
    unfold wall; split_ifs <;> linarith
  rw [finCost_site]
  simp only [Pi.add_apply, Pi.zero_apply, add_zero] at h1 ⊢
  linarith

/-- The rest at the end is one bin. -/
theorem opt_rest {c : ℕ → ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R) (h : i ≤ j) (hc : i < j → c i j ≤ R) :
    opt c j ≤ opt c i + R := by
  rcases h.eq_or_lt with rfl | h
  · linarith
  · exact (opt_le c h).trans (by linarith [hc h])

/-- The mean cost for a coarse mesh of 2q cells. -/
theorem mean_coarse (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) {q : ℕ} (hq : 0 < q)
    (hd : (2*q : ℕ) * δ ≤ 1) {M : ℕ} (hM : Even M) {S : Set ℕ} (hS : ∀ k ∈ S, Odd k) :
    ∫ g, opt (finCost δ e (wall δ e S M g) g) M ∂gaussLaw ≤
      modelRisk 1 1 ((2*q : ℕ) * δ) (M/(2*q)) +
        (e/(2*q : ℕ) + 2 * √e * √δ * ((2*q : ℕ) * δ)) * (M/(2*q) : ℕ) + 5 := by
  obtain ⟨p, hp⟩ : ∃ p, p = 2*q := ⟨_, rfl⟩
  rw [← hp] at hd ⊢
  have hp0 : 0 < p := by omega
  have hpe : Even p := hp ▸ even_two_mul q
  set T := M/p
  set d := (p:ℝ)*δ
  have hTM : p*T ≤ M := Nat.mul_div_le M p
  have hMT : M < p*T + p := Nat.lt_mul_div_succ M hp0
  have hTe : Even (p*T) := hpe.mul_right T
  have hsite (g : ℕ → ℝ) := wall_site hδ he hS M g
  let R (g : ℕ → ℝ) : ℝ := 4 + (∑ l ∈ Finset.Ico (p*T) M, g l)^2 / ((M:ℝ) - (p*T : ℕ))
  have hn0 : (0:ℝ) ≤ (M:ℝ) - (p*T : ℕ) := sub_nonneg.2 (Nat.cast_le.2 hTM)
  have hR0 (g : ℕ → ℝ) : 0 ≤ R g := by positivity
  have hrest (g : ℕ → ℝ) (h : p*T < M) : finCost δ e (wall δ e S M g) g (p*T) M ≤ R g := by
    have h1 := finCost_model (b := wall δ e S M g) hδ he g h
    rw [(hsite g).2 M hM, add_zero, modelCost, one_pow, one_mul, one_mul] at h1
    have h2 := len_pos h
    have h3 : (1:ℝ) ≤ (M:ℝ) - (p*T : ℕ) := by
      have : ((p*T+1 : ℕ) : ℝ) ≤ M := Nat.cast_le.2 h
      push_cast at this ⊢; linarith
    have h4 : ((M:ℝ) - (p*T : ℕ)) * δ ≤ 1 := by
      have : (M:ℝ) ≤ (p*T + p : ℕ) := Nat.cast_le.2 hMT.le
      push_cast at this ⊢
      exact (mul_le_mul_of_nonneg_right (by linarith) hδ.le).trans hd
    have h5 : (((M:ℝ) - (p*T : ℕ)) * δ)^3 ≤ 1 := pow_le_one₀ (by positivity) h4
    have h6 : e / ((M:ℝ) - (p*T : ℕ)) ≤ 1 := (div_le_one h2).2 (he1.trans h3)
    have h7 : √e ≤ 1 := Real.sqrt_le_one.2 he1
    have h8 : √δ ≤ 1 := Real.sqrt_le_one.2 hδ1
    have h9 : 2 * √e * √δ * (δ * ((M:ℝ) - (p*T : ℕ))) ≤ 2 * 1 * 1 * 1 := by
      rw [mul_comm δ]; gcongr
    simp only [R]
    linarith
  have hU (g : ℕ → ℝ) : opt (finCost δ e (wall δ e S M g) g) M ≤
      opt (modelCost 1 1 d (groupSum p g)) T + ((e/p + 2 * √e * √δ * d) * T + R g) := by
    have h1 := opt_rest (c := finCost δ e (wall δ e S M g) g) (hR0 g) hTM (hrest g)
    have h2 := opt_coarse hδ he hp0 (fun k => (hsite g).2 _ (hpe.mul_right k)) g T
    linarith
  have hm := groupSum_measurable p
  have i1 : Integrable (fun g => opt (modelCost 1 1 d (groupSum p g)) T) gaussLaw := by
    have h := modelOpt_integrable 1 1 d T
    rw [← gaussLaw_group hp0] at h
    exact h.comp_measurable hm
  have e1 : ∫ g, opt (modelCost 1 1 d (groupSum p g)) T ∂gaussLaw = modelRisk 1 1 d T := by
    rw [modelRisk]
    conv_rhs => rw [← gaussLaw_group hp0]
    exact (integral_map hm.aemeasurable
      (modelOpt_measurable 1 1 d T).aestronglyMeasurable).symm
  have i2 : Integrable R gaussLaw :=
    (integrable_const _).add ((gaussLaw_sum_sq_integrable _).div_const _)
  have e2 : ∫ g, R g ∂gaussLaw ≤ 5 := by
    simp only [R]
    rw [integral_add (integrable_const _) ((gaussLaw_sum_sq_integrable _).div_const _),
      integral_div, gaussLaw_sum_sq, Nat.card_Ico, Nat.cast_sub hTM]
    have := div_self_le_one ((M:ℝ) - (p*T : ℕ))
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  refine (integral_mono (chain_integrable δ e hδ he S M)
    (i1.add ((integrable_const _).add i2)) hU).trans ?_
  have e3 := integral_add (integrable_const (μ := gaussLaw) ((e/p + 2 * √e * √δ * d) * T)) i2
  have e4 := integral_add i1 ((integrable_const ((e/p + 2 * √e * √δ * d) * T)).add i2)
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at e3
  simp only [Pi.add_apply] at e3 e4 ⊢
  linarith

/-- **Step 3.** The mean cost of the optimal chain is at most (C + ε)ℓ on fine meshes. -/
theorem chain_mean : ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ →
    δ ≤ δ₀ → ∃ L : ℝ, ∀ (M : ℕ) (S : Set ℕ), Even M → L ≤ δ*M → (∀ k ∈ S, Odd k) →
      ∫ g, opt (finCost δ e (wall δ e S M g) g) M ∂gaussLaw ≤ (sharpC + ε) * (δ*M) := by
  intro e ε he he1 hε
  obtain ⟨w₀, L₀, hw₀, hL₀, H⟩ := modelRisk_near (show 0 < ε/4 by positivity)
  obtain ⟨w, hw⟩ : ∃ w, w = min w₀ 1 := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ lt_min hw₀ one_pos
  have hww : w ≤ w₀ := hw ▸ min_le_left _ _
  have hw1 : w ≤ 1 := hw ▸ min_le_right _ _
  refine ⟨min (w/4) (min (ε*w^2/32) (ε^2/256)), by positivity, fun δ hδ hδ₀ => ?_⟩
  have d1 := hδ₀.trans (min_le_left _ _)
  have d2 := (hδ₀.trans (min_le_right _ _)).trans (min_le_left _ _)
  have d3 := (hδ₀.trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨max (L₀ + 1) (20/ε), fun M S hM hL hS => ?_⟩
  have l1 := (le_max_left _ _).trans hL
  have l2 := (le_max_right _ _).trans hL
  -- the coarse mesh
  obtain ⟨q, hq⟩ : ∃ q, q = ⌊w/(2*δ)⌋₊ := ⟨_, rfl⟩
  have q1 : (q:ℝ) ≤ w/(2*δ) := hq ▸ Nat.floor_le (by positivity)
  have q2 : w/(2*δ) < q + 1 := hq ▸ Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at q1
  rw [div_lt_iff₀ (by positivity)] at q2
  have q0 : 0 < q := by
    by_contra h
    have : q = 0 := by omega
    rw [this] at q2; push_cast at q2; linarith
  have e0 : ((2*q : ℕ) : ℝ) = 2*q := by push_cast; ring
  obtain ⟨d, hd⟩ : ∃ d, d = ((2*q : ℕ) : ℝ) * δ := ⟨_, rfl⟩
  have hd1 : d ≤ w := by rw [hd, e0]; linarith
  have hd2 : w/2 ≤ d := by rw [hd, e0]; linarith
  have hd0 : 0 < d := by linarith
  have h1 := mean_coarse hδ (by linarith) he he1 q0 (hd ▸ hd1.trans hw1) hM hS
  rw [← hd] at h1
  set p := 2*q
  have hp0 : 0 < p := by omega
  have hp' : (0:ℝ) < p := Nat.cast_pos.2 hp0
  set T := M/p
  have hTM : (p:ℝ)*T ≤ M := by exact_mod_cast Nat.mul_div_le M p
  have hMT : (M:ℝ) ≤ p*T + p := by exact_mod_cast (Nat.lt_mul_div_succ M hp0).le
  have t1 : T*d ≤ δ*M := by
    rw [hd]; nlinarith [mul_le_mul_of_nonneg_left hTM hδ.le]
  have t2 : δ*M ≤ T*d + d := by
    rw [hd]; nlinarith [mul_le_mul_of_nonneg_left hMT hδ.le]
  have hl : 0 ≤ δ*M := by positivity
  -- the four terms
  have a1 : modelRisk 1 1 d T ≤ (sharpC + ε/4) * (δ*M) :=
    (H d T hd0 (hd1.trans hww) (by linarith)).trans
      (mul_le_mul_of_nonneg_left t1 (by linarith [sharpC_nonneg]))
  have a2 : e/p * T ≤ ε/8 * (δ*M) := by
    have h2 : (T:ℝ) = T*d/d := by field_simp
    have h3 : e/p * T = e*δ/d^2 * (T*d) := by rw [hd]; field_simp
    have h4 : e*δ/d^2 ≤ ε/8 := by
      rw [div_le_iff₀ (by positivity)]
      have h5 : (w/2)^2 ≤ d^2 := by gcongr
      have h6 : e*δ ≤ δ := mul_le_of_le_one_left hδ.le he1
      have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ ε/8 by positivity)
      linarith
    rw [h3]
    exact mul_le_mul h4 t1 (by positivity) (by positivity)
  have a3 : 2 * √e * √δ * d * T ≤ ε/8 * (δ*M) := by
    have h2 : √δ ≤ ε/16 := by
      rw [Real.sqrt_le_left (by positivity)]
      linarith
    have h3 : √e ≤ 1 := Real.sqrt_le_one.2 he1
    have h4 : 2 * √e * √δ ≤ 2 * 1 * (ε/16) := by gcongr
    calc 2 * √e * √δ * d * T = 2 * √e * √δ * (T*d) := by ring
      _ ≤ (2 * 1 * (ε/16)) * (δ*M) := mul_le_mul h4 t1 (by positivity) (by positivity)
      _ = _ := by ring
  have a4 : 5 ≤ ε/4 * (δ*M) := by
    rw [div_le_iff₀ hε] at l2; linarith
  rw [add_mul (e/p)] at h1
  linarith

end OracleCount.PhiFinite
