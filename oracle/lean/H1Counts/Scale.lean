module

public import H1Counts.Bad
public import H1Counts.Pack
public import Count.BlockFrequency

/-! Tubes of one block on the sample, the size of the groups, and a crude
bound showing that the oracle loss tends to zero. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {T A L d γ η β R p x : ℝ} {D : Set ℝ}

theorem Reg.linear (hX : Reg f X) : ∃ Y : Fin n → ℝ, sampleTimes n Y = times f X := by
  have h (i : Fin n) : ∃ y, cdf y = prim f (X i) := by
    have : prim f (X i) ∈ cdf '' Ioc (0:ℝ) 1 := by
      rw [cdf_image_Ioc]; exact Ioo_subset_Ioc_self (hX.tmem i)
    obtain ⟨y, -, hy⟩ := this; exact ⟨y, hy⟩
  choose Y hY using h
  exact ⟨Y, congrArg (draw n) (funext hY)⟩

theorem Reg.buff (hX : Reg f X) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hd : 0 < d) (hd1 : d ≤ 1)
    (hL : 0 < L) (hA : 0 ≤ A) (hγ : γ ≤ 1) (hl : LocalBlock n T A L d γ η β R p (times f X))
    (hc : CoreOff n T p d η β D (times f X))
    (hg : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      |batchZ n T (times f X) s - batchZ n T (times f X) t| ≤ R) :
    Buff (batchZ n T (times f X)) T (A+130) L d γ p := by
  obtain ⟨Y, hY⟩ := hX.linear
  have hi := hX.inj
  rw [← hY] at hl hc hg hi ⊢
  have h1 := (hl.extend hA hL hd hg).1
  have h2 := blockCenter_bound hT hn hd hd1 hi hc.good
  exact ⟨fun t ht => h1.outer hL ht, fun z hz t ht => h1.envelope hL hd hγ hA h2 hz ht⟩

/-- Group size for a stretch of length σT. -/
theorem pack_scale_sub {W q C δ σ : ℝ} (hW : 0 < W) (hq : 0 < q) (hC : 0 < C) (hδ : 0 < δ)
    (hσ : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, let T := (n:ℝ)^(1/3:ℝ)
      ∃ m : ℕ, 0 < m ∧ W*(m:ℝ)^4 ≤ σ*T ∧ σ*T ≤ 16*W*(m:ℝ)^4 ∧
        2*(√(2*T*(m:ℝ)) + 2*(1/T)*m/3) ≤ W*(m:ℝ)^3/4 ∧
        C*√(n:ℝ)*(2*exp (-(m:ℝ)) + (m:ℝ)^3*exp (-(q/4)*(m:ℝ))) ≤ δ := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  let K := 1 + 32*1024/(σ*W) + 32/W
  have hK : 1 ≤ K := by
    have h1 : 0 < 32*1024/(σ*W) := by positivity
    have h2 : 0 < 32/W := by positivity
    unfold K; linarith
  filter_upwards [pack_scale (div_pos hW hσ) hq hC hδ, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (16*(W/σ)*K^4)] with n hn hT1 hT2
  obtain ⟨m, hm, h1, h2, -, h4⟩ := hn
  set T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by linarith
  have hm0 : (0:ℝ) < m := by positivity
  refine ⟨m, hm, ?_, ?_, ?_, h4⟩
  · have := mul_le_mul_of_nonneg_left h1 hσ.le
    refine le_of_eq_of_le ?_ this; field_simp
  · have := mul_le_mul_of_nonneg_left h2 hσ.le
    refine this.trans_eq ?_; field_simp
  · have hmK : K ≤ m := by
      have : K^4 ≤ (m:ℝ)^4 :=
        le_of_mul_le_mul_left (hT2.trans h2) (by positivity : 0 < 16*(W/σ))
      exact le_of_pow_le_pow_left₀ (by norm_num) hm0.le this
    have hm1 : (1:ℝ) ≤ m := hK.trans hmK
    have e1 : 32*1024/(σ*W) ≤ m := by
      have h2 : 0 < 32/W := by positivity
      unfold K at hmK; linarith
    have e2 : 32/W ≤ m := by
      have h1 : 0 < 32*1024/(σ*W) := by positivity
      unfold K at hmK; linarith
    have s1 : √(2*T*m) ≤ W*(m:ℝ)^3/32 := by
      rw [← sqrt_sq (by positivity : 0 ≤ W*(m:ℝ)^3/32)]
      apply sqrt_le_sqrt
      rw [div_le_iff₀ (by positivity)] at e1
      have e3 : 32*1024*(W/σ) ≤ W^2*m := by
        have := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ W/σ)
        refine le_of_le_of_eq (le_of_eq_of_le (by ring) this) ?_; field_simp
      calc 2*T*m ≤ 2*(16*(W/σ)*(m:ℝ)^4)*m := by gcongr
        _ = 32*1024*(W/σ)*(m:ℝ)^5/1024 := by ring
        _ ≤ W^2*m*(m:ℝ)^5/1024 := by gcongr
        _ = _ := by ring
    have s2 : (m:ℝ) ≤ W*(m:ℝ)^3/32 := by
      rw [div_le_iff₀ hW] at e2
      have e3 : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith
      have e4 : 32*(m:ℝ) ≤ m*W*(m:ℝ)^2 := by
        calc 32*(m:ℝ) ≤ (m*W)*m := by gcongr
          _ ≤ (m*W)*(m:ℝ)^2 := by gcongr
      linarith
    have s3 : 2*(1/T)*(m:ℝ)/3 ≤ m := by
      have : 1/T ≤ 1 := (div_le_one hT).mpr hT1
      nlinarith
    linarith

/-- The two versions of the empirical process are close also where f vanishes. -/
theorem Dens.discr_close' (h : Dens f g) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hX : Reg f X) (x : ℝ) :
    |discr f X T x - batchZ n T (times f X) (T*prim f x)| ≤ 1/T := by
  let S := Finset.univ.filter fun i => x ≤ X i ∧ prim f (X i) ≤ prim f x
  have hS (i) (hi : i ∈ S) : prim f (X i) = prim f x := by
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hi
    exact le_antisymm h2 (h.mono h1)
  have hc : S.card ≤ 1 := Finset.card_le_one.mpr fun i hi' j hj' =>
    hX.inj ((hS i hi').trans (hS j hj').symm)
  have he (i : Fin n) : (if (times f X).2 i ≤ T*prim f x/T then (1:ℝ) else 0) =
      (if X i < x then 1 else 0) + (if x ≤ X i ∧ prim f (X i) ≤ prim f x then 1 else 0) := by
    have h1 : (times f X).2 i ≤ T*prim f x/T ↔ prim f (X i) ≤ prim f x := by
      rw [mul_div_cancel_left₀ _ hT.ne']; rfl
    simp only [h1]
    rcases lt_or_ge (X i) x with h2 | h2
    · simp [h2, h.mono h2.le, h2.not_ge]
    · simp [h2, h2.not_gt]
  have h2 : discr f X T x - batchZ n T (times f X) (T*prim f x) = -((S.card:ℝ)/T) := by
    unfold batchZ
    change _ - ((∑ i : Fin n, if (times f X).2 i ≤ T*prim f x/T then (1:ℝ) else 0) - _)/T = _
    simp_rw [he, Finset.sum_add_distrib]
    rw [Finset.sum_boole (fun i => x ≤ X i ∧ prim f (X i) ≤ prim f x), discr, leftCDF, hn]
    unfold S
    field_simp
    ring
  rw [h2, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (S.card:ℝ)/T)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hT.le

/-- N equal bins on [0,1], with a bound on the process. -/
theorem Dens.crude (h : Dens f g) (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (hX : Reg f X) (N : ℕ)
    (hR : 0 ≤ R) (hg : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      |batchZ n T (times f X) s - batchZ n T (times f X) t| ≤ R) :
    ∃ C, FreePartition C ∧ lossOf f X C ≤
      (1/(N+1:ℕ))^2*(∫ x in (0:ℝ)..1, g x ^ 2) + ((N+1:ℕ):ℝ)^2*(R+2)^2/T^4 := by
  have hT0 : 0 < T := by linarith
  have hN : (0:ℝ) < (N+1:ℕ) := by positivity
  let w : ℝ := 1/(N+1:ℕ)
  have hw : 0 < w := by positivity
  have e : 0+(N+1:ℕ)*w = 1 := by unfold w; field_simp; simp
  obtain ⟨C, hC, -, hl⟩ := h.equal_patch X 0 hw N
  rw [e] at hC hl
  refine ⟨C, ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩, hl.trans (add_le_add le_rfl ?_)⟩
  have hterm : ∀ i ∈ Finset.range (N+1),
      massErr f X (0+i*w) (0+(i+1:ℕ)*w)^2/w ≤ (N+1:ℕ)*((R+2)^2/T^4) := by
    intro i hi
    have hi1 : ((i+1:ℕ):ℝ) ≤ (N+1:ℕ) := by exact_mod_cast Finset.mem_range.mp hi
    have g1 : 0+(i+1:ℕ)*w ≤ 1 := by
      rw [← e]; have := mul_le_mul_of_nonneg_right hi1 hw.le; linarith
    have g3 : 0 ≤ (i:ℝ)*w := by positivity
    have g2 : 0+(i:ℝ)*w ≤ 0+(i+1:ℕ)*w := by push_cast; nlinarith
    have hr (x) (h0 : 0 ≤ x) (h1 : x ≤ 1) : T*prim f x ∈ Icc (0:ℝ) T := by
      have a1 := mul_le_mul_of_nonneg_left (h.mono h0) hT0.le
      have a2 := mul_le_mul_of_nonneg_left (h.mono h1) hT0.le
      rw [prim_zero, mul_zero] at a1
      rw [h.prim_one, mul_one] at a2
      exact ⟨a1, a2⟩
    have b1 := h.discr_close' hT0 hn hX (0+(i:ℝ)*w)
    have b2 := h.discr_close' hT0 hn hX (0+(i+1:ℕ)*w)
    have b3 := hg _ (hr (0+(i+1:ℕ)*w) (by linarith) g1) _ (hr (0+(i:ℝ)*w) (by linarith) (by linarith))
    have b4 : 1/T ≤ 1 := (div_le_one hT0).mpr hT
    have b5 : |T^2*massErr f X (0+i*w) (0+(i+1:ℕ)*w)| ≤ R+2 := by
      rw [discr_mass g2]
      obtain ⟨c1, c2⟩ := abs_le.mp b1
      obtain ⟨c3, c4⟩ := abs_le.mp b2
      obtain ⟨c5, c6⟩ := abs_le.mp b3
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have b6 : (T^2*massErr f X (0+i*w) (0+(i+1:ℕ)*w))^2 ≤ (R+2)^2 := by
      rw [← sq_abs]; gcongr
    have b7 : massErr f X (0+i*w) (0+(i+1:ℕ)*w)^2 ≤ (R+2)^2/T^4 := by
      rw [le_div_iff₀ (by positivity)]; refine le_of_eq_of_le (by ring) b6
    calc _ ≤ (R+2)^2/T^4/w := by gcongr
      _ = _ := by unfold w; field_simp
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- If f' is close to a in the mean, a cheap partition has no bin that leaves
[A,B] and meets its middle half. -/
theorem inside_of_cheap {a A B lo hi : ℝ} (hD : Dens f g) (s : Spot f lo hi A B)
    (ha : (∫ x in A..B, |g x - a|) < |a| * ((B-A)/4)) :
    ∃ c₀ > 0, ∀ (n : ℕ) (X : Fin n → ℝ) (P : Bins), FreePartition P → lossOf f X P < c₀ →
      ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B := by
  have hAB := s.lt
  have key (u v : ℝ) (hu : A ≤ u) (hv : v ≤ B) (huv : v-u = (B-A)/4) :
      ∃ c > 0, ∀ k : ℝ, c ≤ ∫ x in u..v, (f x - k)^2 := by
    have hlt : u < v := by linarith
    have hw := sub_pos.mpr hlt
    let k₀ := (prim f v - prim f u)/(v-u)
    have hmin (k : ℝ) : (∫ x in u..v, (f x - k₀)^2) ≤ ∫ x in u..v, (f x - k)^2 := by
      have h1 := loss_centered (X := (fun _ : Fin 0 => (0:ℝ))) hD.cont hlt k
      have h2 := loss_centered (X := (fun _ : Fin 0 => (0:ℝ))) hD.cont hlt k₀
      have h3 : prim f v - prim f u - k₀*(v-u) = 0 := by unfold k₀; field_simp; ring
      rw [h3] at h2
      have h4 : 0 ≤ (prim f v - prim f u - k*(v-u))^2/(v-u) := by positivity
      rw [zero_pow two_ne_zero, zero_div, sub_zero] at h2
      linarith
    refine ⟨∫ x in u..v, (f x - k₀)^2, ?_, hmin⟩
    refine lt_of_le_of_ne (intervalIntegral.integral_nonneg_of_forall hlt.le fun _ => sq_nonneg _) ?_
    intro hz
    have hall : ∀ x ∈ Icc u v, f x = k₀ := by
      intro x hx
      by_contra hne
      have : 0 < ∫ x in u..v, (f x - k₀)^2 := intervalIntegral.integral_pos hlt
        ((hD.cont.sub continuous_const).pow 2).continuousOn (fun _ _ => sq_nonneg _)
        ⟨x, hx, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
      linarith
    have h1 := hD.ftc u v
    rw [hall u (left_mem_Icc.mpr hlt.le), hall v (right_mem_Icc.mpr hlt.le), sub_self] at h1
    have h2 : (∫ x in u..v, (g x - a)) = -(a*(v-u)) := by
      rw [intervalIntegral.integral_sub (hD.int _ _) intervalIntegrable_const, ← h1,
        intervalIntegral.integral_const, smul_eq_mul]; ring
    have h3 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun x => g x - a) hlt.le
    rw [h2, abs_neg, abs_mul, abs_of_pos hw, huv] at h3
    have h4 : (∫ x in u..v, |g x - a|) ≤ ∫ x in A..B, |g x - a| :=
      intervalIntegral.integral_mono_interval hu hlt.le hv
        (Eventually.of_forall fun _ => abs_nonneg _) (hD.dev_int _ _ _)
    linarith
  obtain ⟨c₁, h1, h1'⟩ := key A (A+(B-A)/4) le_rfl (by linarith) (by ring)
  obtain ⟨c₂, h2, h2'⟩ := key (B-(B-A)/4) B (by linarith) le_rfl (by ring)
  refine ⟨min c₁ c₂, lt_min h1 h2, ?_⟩
  intro n X P hP hl e he x hx hxe
  have hb := (hP.binLossOf_le (f := f) (X := X) he).trans_lt hl
  have hsq (k : ℝ) (a b : ℝ) : IntervalIntegrable (fun x => (f x - k)^2) volume a b :=
    ((hD.cont.sub continuous_const).pow 2).intervalIntegrable _ _
  have hsub (u v : ℝ) (hu : e.1 ≤ u) (huv : u ≤ v) (hv : v ≤ e.2) :
      (∫ x in u..v, (f x - sampleHeight X e.1 e.2)^2) ≤ binLossOf f X e.1 e.2 :=
    intervalIntegral.integral_mono_interval hu huv hv
      (Eventually.of_forall fun _ => sq_nonneg _) (hsq _ _ _)
  constructor
  · by_contra! hlt
    have := (h1' _).trans (hsub A (A+(B-A)/4) hlt.le (by linarith) (hx.1.trans hxe.2.le))
    linarith [min_le_left c₁ c₂]
  · by_contra! hlt
    have := (h2' _).trans (hsub (B-(B-A)/4) B (hxe.1.trans hx.2) (by linarith) hlt.le)
    linarith [min_le_right c₁ c₂]

end OracleCount
