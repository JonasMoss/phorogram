module

public import PhiFinite.ClusterHere
public import PhiFinite.ClusterBad

/-! # The choice of the constants

Stage 4 of `oracle/notes/phi-law-finite.md`, the conclusion of section 7 for one block.

* `here_prob`: a cluster in one block, by the change of the height.
* `block_rare`: the same with all constants chosen. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ Y τ d σ κ R Λ μ θ h : ℝ} {X w n m J N M i p q j : ℕ} {b g : ℕ → ℝ}

/-- One block. -/
theorem here_prob {S : Finset ℝ} {J₁ J₂ : ℝ → ℕ} (F : Frame δ e ρ Y τ d X w n m J)
    (hδ1 : δ ≤ 1/16) (hb : Site b) (hΛ : 2 ≤ Λ) (hR : 0 ≤ R) (hκ : 0 < κ) (hN : 0 < N)
    (hNc : 12*(2/(δ*w)) ≤ ρ^2*κ/16*N)
    (hS : ∀ h ∈ S, Scale δ ρ Y τ d σ κ R Λ m J N (J₁ h) (J₂ h) h) {r s P : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hL : ∀ G : Set ℝ, (∀ h ∈ S, Gap G (1/(N:ℝ)) h) → LinBound G r s)
    (hP : gaussLaw.real {g | ¬ GoodPath δ Y τ R Λ X w n m J M S J₁ J₂ g} ≤ P) :
    gaussLaw.real {g | Here δ ρ d σ Y X n g (pts (finCost δ e b g) M)} ^ 4 ≤
      Real.exp (3*(1/(δ*w))) * (2*(r+s) + 2*P) := by
  set B := {g | ¬ GoodPath δ Y τ R Λ X w n m J M S J₁ J₂ g} with hB
  set T := toMeasurable gaussLaw B with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hTB : B ⊆ T := subset_toMeasurable _ _
  have hTP : gaussLaw.real T ≤ P := by
    rw [measureReal_def, hT, measure_toMeasurable]; exact hP
  have hP0 : 0 ≤ P := measureReal_nonneg.trans hTP
  let T' : Set (ℕ → ℝ) := {g | (fun l => -g l) ∈ T}
  have hm : Measurable fun (g : ℕ → ℝ) l => -g l := by fun_prop
  have hTm' : MeasurableSet T' := hm hTm
  have hTP' : gaussLaw.real T' ≤ P := (SharpCount.Mesh.neg_prob hTm).trans_le hTP
  have h1 := lift_mean (A := X-w) (B := X+3*n) F.hδ F.hw (here_measurable δ e ρ d σ Y b X n M)
  have h2 (g : ℕ → ℝ) : volume {θ | θ ∈ Icc (0:ℝ) 1 ∧ lift δ (X-w) w (X+3*n) θ g ∈
      {f | Here δ ρ d σ Y X n f (pts (finCost δ e b f) M)}} ≤
      ENNReal.ofReal (2*(r+s)) + (T ∪ T').indicator 1 g := by
    by_cases hg : g ∈ T ∪ T'
    · rw [indicator_of_mem hg]
      refine le_add_left ?_
      have h3 : volume (Icc (0:ℝ) 1) = 1 := by rw [Real.volume_Icc]; simp
      rw [Pi.one_apply, ← h3]
      exact measure_mono fun θ hθ => hθ.1
    · rw [indicator_of_notMem hg, add_zero]
      have g1 : GoodPath δ Y τ R Λ X w n m J M S J₁ J₂ g := by
        by_contra hcon; exact hg (.inl (hTB hcon))
      have g2 : GoodPath δ Y τ R Λ X w n m J M S J₁ J₂ (fun l => -g l) := by
        by_contra hcon; exact hg (.inr (hTB hcon))
      exact good_measure F g1 g2 hδ1 hb hΛ hR hκ hN hNc hS hr hs hL
  have h3 : ∫⁻ g, volume {θ | θ ∈ Icc (0:ℝ) 1 ∧ lift δ (X-w) w (X+3*n) θ g ∈
      {f | Here δ ρ d σ Y X n f (pts (finCost δ e b f) M)}} ∂gaussLaw ≤
      ENNReal.ofReal (2*(r+s) + 2*P) := by
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_indicator_one (hTm.union hTm'), ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    rw [← ofReal_measureReal (μ := gaussLaw)]
    refine ENNReal.ofReal_le_ofReal ((measureReal_union_le _ _).trans ?_)
    linarith
  have h4 := h1.trans (mul_le_mul_right h3 _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4

/-! ### The sizes -/

/-- The block, the coarse cells and the number of coarse steps. -/
theorem pick_sizes {ρ₁ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (h1 : 0 < ρ₁) (h2 : ρ₁ ≤ ρ/96)
    (hd : 0 < d) (hd1 : d ≤ ρ₁/16) (hδ : 0 < δ) (hδd : δ ≤ d/2) :
    ∃ m ν J : ℕ, 0 < m ∧ Even m ∧ 0 < ν ∧ d ≤ δ*m ∧ δ*m ≤ 2*d ∧ m*(J+3) ≤ 2*ν ∧ 2 ≤ J ∧
      ρ₁/(2*(δ*m)) ≤ J ∧ δ*m*J ≤ ρ₁ ∧ ρ/48 ≤ δ*ν ∧ δ*(8*ν+2) ≤ ρ := by
  obtain ⟨a, ha⟩ : ∃ a, a = ⌈d/(2*δ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = ⌈ρ/(48*δ)⌉₊ := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; exact Nat.ceil_pos.2 (by positivity)
  have ν0 : 0 < ν := by rw [hν]; exact Nat.ceil_pos.2 (by positivity)
  have a1 : d ≤ δ*(2*a) := by
    have := Nat.le_ceil (d/(2*δ)); rw [← ha, div_le_iff₀ (by positivity)] at this; linarith
  have a2 : δ*(2*a) ≤ 2*d := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ d/(2*δ) by positivity)).le
    rw [← ha] at h
    calc δ*(2*a) ≤ δ*(2*(d/(2*δ)+1)) := by gcongr
      _ = d + 2*δ := by field_simp
      _ ≤ _ := by linarith
  have ν1 : ρ/48 ≤ δ*ν := by
    have := Nat.le_ceil (ρ/(48*δ)); rw [← hν, div_le_iff₀ (by positivity)] at this; linarith
  have ν2 : δ*ν ≤ ρ/48 + δ := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ ρ/(48*δ) by positivity)).le
    rw [← hν] at h
    calc δ*ν ≤ δ*(ρ/(48*δ)+1) := by gcongr
      _ = _ := by field_simp
  have hm0 : (0:ℝ) < δ*(2*a) := hd.trans_le a1
  obtain ⟨J, hJ⟩ : ∃ J, J = ⌊ρ₁/(δ*(2*a))⌋₊ := ⟨_, rfl⟩
  have J1 : (J:ℝ) ≤ ρ₁/(δ*(2*a)) := by rw [hJ]; exact Nat.floor_le (by positivity)
  have J2 : ρ₁/(δ*(2*a)) < J + 1 := by rw [hJ]; exact Nat.lt_floor_add_one _
  have J3 : 8 ≤ ρ₁/(δ*(2*a)) := by rw [le_div_iff₀ hm0]; linarith
  rw [le_div_iff₀ hm0] at J1
  refine ⟨2*a, ν, J, by omega, even_two_mul a, ν0, by push_cast; exact a1, by push_cast; exact a2,
    ?_, ?_, ?_, by push_cast; linarith, ν1, by linarith⟩
  · have h3 : δ*((2*a*(J+3) : ℕ):ℝ) ≤ δ*((2*ν : ℕ):ℝ) := by
      push_cast
      calc _ = J*(δ*(2*a)) + 3*(δ*(2*a)) := by ring
        _ ≤ ρ₁ + 3*(2*d) := by gcongr
        _ ≤ 2*(δ*ν) := by linarith
        _ = _ := by ring
    exact_mod_cast le_of_mul_le_mul_left h3 hδ
  · have : (1:ℝ) < J := by linarith
    exact_mod_cast this
  · push_cast
    have : ρ₁/(2*(δ*(2*a))) = ρ₁/(δ*(2*a))/2 := by field_simp
    rw [this]; linarith

/-- The times J₁ and J₂ of one scale. D is the real length of a coarse cell. -/
theorem pick_times {ρ₁ D : ℝ} {J : ℕ} (hD : 0 < D) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hY : 0 < Y)
    (h0 : 0 < h) (h1 : h ≤ 1) (hJ : ρ₁/(2*D) ≤ J) (hDh : D ≤ κ*h^2) (hh1 : h ≤ κ/(2*Y))
    (hh2 : h ≤ κ*ρ/32) (hh3 : h ≤ κ*ρ₁/8) :
    1 ≤ ⌊κ*(h/√D)^2⌋₊ ∧ (⌊κ*(h/√D)^2⌋₊:ℝ) ≤ κ*(h/√D)^2 ∧ 1 ≤ ⌈(h/√D)^2/κ⌉₊ ∧
      (h/√D)^2/κ ≤ ⌈(h/√D)^2/κ⌉₊ ∧ ⌊κ*(h/√D)^2⌋₊ ≤ ⌈(h/√D)^2/κ⌉₊ ∧ 2*⌈(h/√D)^2/κ⌉₊ ≤ J ∧
      Y*√D*⌈(h/√D)^2/κ⌉₊ ≤ h/√D ∧ κ*h^2 ≤ D*(⌊κ*(h/√D)^2⌋₊+1) ∧
      D*(2*⌈(h/√D)^2/κ⌉₊+4) ≤ ρ/4 ∧ √D ≤ h := by
  have hs : 0 < √D := Real.sqrt_pos.2 hD
  have hsq : √D^2 = D := Real.sq_sqrt hD.le
  have e1 : (h/√D)^2 = h^2/D := by rw [div_pow, hsq]
  rw [e1]
  have k0 : κ*h^2 ≤ h^2 := by nlinarith [sq_nonneg h]
  have k1 : h^2 ≤ h^2/κ := by rw [le_div_iff₀ hκ]; nlinarith [sq_nonneg h]
  have k2 : 1 ≤ κ*(h^2/D) := by rw [← mul_div_assoc, le_div_iff₀ hD]; linarith
  have k3 : κ*(h^2/D) ≤ h^2/D/κ := by
    have : 0 < h^2/D := by positivity
    rw [le_div_iff₀ hκ]; nlinarith
  have c1 := Nat.le_ceil (h^2/D/κ)
  have c2 : D*(⌈h^2/D/κ⌉₊:ℝ) ≤ 2*(h^2/κ) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ h^2/D/κ by positivity)).le
    calc _ ≤ D*(h^2/D/κ+1) := by gcongr
      _ = h^2/κ + D := by field_simp
      _ ≤ _ := by linarith
  have f1 := Nat.floor_le (show 0 ≤ κ*(h^2/D) by positivity)
  have f2 := Nat.lt_floor_add_one (κ*(h^2/D))
  have hh : h^2 ≤ h := by nlinarith
  have u1 : h^2/κ ≤ h/(2*Y) := by
    rw [div_le_iff₀ hκ]
    calc h^2 = h*h := sq h
      _ ≤ h*(κ/(2*Y)) := by gcongr
      _ = _ := by ring
  have u2 : h^2/κ ≤ ρ/32 := by
    rw [div_le_iff₀ hκ]; linarith
  have u3 : h^2/κ ≤ ρ₁/8 := by
    rw [div_le_iff₀ hκ]; linarith
  refine ⟨(Nat.one_le_floor_iff _).2 k2, f1, Nat.one_le_ceil_iff.2 (by positivity), c1, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · have : ((⌊κ*(h^2/D)⌋₊ : ℕ):ℝ) ≤ ((⌈h^2/D/κ⌉₊ : ℕ):ℝ) := by linarith
    exact_mod_cast this
  · have h3 : 2*(⌈h^2/D/κ⌉₊:ℝ) ≤ J := by
      refine le_trans ?_ hJ
      rw [le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast h3
  · rw [le_div_iff₀ hs]
    calc _ = Y*(√D^2*⌈h^2/D/κ⌉₊) := by ring
      _ ≤ Y*(2*(h/(2*Y))) := by
        rw [hsq]; exact mul_le_mul_of_nonneg_left (by linarith) hY.le
      _ = h := by field_simp
  · calc κ*h^2 = D*(κ*(h^2/D)) := by field_simp
      _ ≤ _ := by gcongr
  · linarith
  · rw [← Real.sqrt_sq h0.le]; exact Real.sqrt_le_sqrt (by linarith)

/-! ### The constants -/

theorem small_all (l : List ℝ) (h : ∀ y ∈ l, 0 < y) : ∃ x : ℝ, 0 < x ∧ ∀ y ∈ l, x ≤ y := by
  induction l with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons a l ih =>
    obtain ⟨x, hx, hx2⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨min a x, lt_min (h a List.mem_cons_self) hx, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hx2 y hy)

theorem le_of_sq_le_sq {x y : ℝ} (h : x^2 ≤ y^2) (hy : 0 ≤ y) : x ≤ y :=
  (abs_le.1 (abs_le_of_sq_le_sq h hy)).2

theorem exp_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1/x := by
  rw [Real.exp_neg, ← one_div]
  have := Real.add_one_le_exp x
  gcongr; linarith

theorem pow_inv {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) {n : ℕ} (hy : 0 < y) (h : y ≤ n*x) :
    (1-x)^n ≤ 1/y := by
  have h1 := one_add_mul_le_pow (show -2 ≤ x by linarith) n
  have h2 : (1-x)^n*(1+x)^n ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : 0 ≤ (1-x)^n := pow_nonneg (by linarith) n
  rw [le_div_iff₀ hy]
  calc _ ≤ (1-x)^n*(1+x)^n := by gcongr; linarith
    _ ≤ 1 := h2

set_option maxHeartbeats 1000000 in
/-- **One block, with all constants.** -/
theorem block_rare {ω : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hY : 0 < Y)
    (hω : 0 < ω) : ∃ d σ δ₀ : ℝ, 0 < d ∧ 0 < σ ∧ 0 < δ₀ ∧ δ₀ ≤ 1/8 ∧
      ∀ (δ : ℝ) (M : ℕ) (b : ℕ → ℝ), 0 < δ → δ ≤ δ₀ → Even M → Site b →
        ∃ ν : ℕ, 0 < ν ∧ d ≤ δ*ν ∧ ρ/48 ≤ δ*ν ∧ δ*(8*ν+2) ≤ ρ ∧ ∀ X, 4*ν ≤ X →
          gaussLaw.real {g | Here δ ρ d σ Y X (2*ν) g (pts (finCost δ e b g) M)} ^ 4 ≤
            Real.exp (36/ρ) * (2*ω) := by
  obtain ⟨K, c, hK, hc, hbad⟩ := bad_prob
  -- the length of the coarse walks
  obtain ⟨ρ₁, hρ₁, hρ₁l⟩ := small_all [ρ/96, 1/(2*Y^2)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor <;> positivity)
  have r1 : ρ₁ ≤ ρ/96 := hρ₁l _ (by simp)
  have r2 : ρ₁ ≤ 1/(2*Y^2) := hρ₁l _ (by simp)
  set C₀ := 4/ρ₁ with hC₀
  have hC0 : 0 < C₀ := by positivity
  -- Λ, R, a
  obtain ⟨Λ, hΛd⟩ : ∃ Λ, Λ = max (max K 2) (20*K/(c*ω)) := ⟨_, rfl⟩
  have L1 : K ≤ Λ := hΛd ▸ (le_max_left _ _).trans (le_max_left _ _)
  have L2 : 2 ≤ Λ := hΛd ▸ (le_max_right _ _).trans (le_max_left _ _)
  have L3 : 20*K/(c*ω) ≤ Λ := hΛd ▸ le_max_right _ _
  have T5 : K*Real.exp (-c*Λ^3) ≤ ω/20 := by
    have h1 : Λ ≤ Λ^3 := le_self_pow₀ (by linarith only [L2]) (by norm_num)
    have h2 : 20*K/ω ≤ c*Λ^3 := by
      calc 20*K/ω = c*(20*K/(c*ω)) := by field_simp
        _ ≤ _ := by gcongr; exact L3.trans h1
    have h3 : 0 < 20*K/ω := by positivity
    calc _ ≤ K*Real.exp (-(20*K/ω)) := by gcongr; linarith only [h2]
      _ ≤ K*(1/(20*K/ω)) := by gcongr; exact exp_inv h3
      _ = _ := by field_simp
  obtain ⟨R, hRd⟩ : ∃ R, R = √(3840/ω) := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRd]; positivity
  have T2 : 8*Real.exp (-R^2/24) ≤ ω/20 := by
    have h1 : -R^2/24 = -(160/ω) := by
      rw [hRd, Real.sq_sqrt (by positivity)]; field_simp; norm_num
    rw [h1]
    calc _ ≤ 8*(1/(160/ω)) := by gcongr; exact exp_inv (by positivity)
      _ = _ := by field_simp; norm_num
  obtain ⟨a, had⟩ : ∃ a, a = 20*K*C₀/ω := ⟨_, rfl⟩
  have ha : 0 < a := by rw [had]; positivity
  have T3 : K*(C₀/(1+a)) ≤ ω/20 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith only [ha])]
    have : ω/20*a = K*C₀ := by rw [had]; field_simp
    linarith only [this, hω]
  -- κ
  set C₁ := 32*4609/(ρ^3*ω) + 1 with hC₁
  have hC1 : 0 < C₁ := by positivity
  obtain ⟨t, ht, htl⟩ := small_all [1, ω/(20*K*C₀*C₁)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor <;> positivity)
  have t1 : t ≤ 1 := htl _ (by simp)
  have t2 : t ≤ ω/(20*K*C₀*C₁) := htl _ (by simp)
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = t^2 := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκd]; positivity
  have hκ1 : κ ≤ 1 := by rw [hκd]; exact pow_le_one₀ ht.le t1
  have hκt : √κ = t := by rw [hκd]; exact Real.sqrt_sq ht.le
  -- N and the number of scales
  obtain ⟨N, hNd⟩ : ∃ N, N = ⌈4608/(ρ^3*κ)⌉₊ := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hNd]; exact Nat.ceil_pos.2 (by positivity)
  have N1 : 4608/(ρ^3*κ) ≤ N := hNd ▸ Nat.le_ceil _
  have N2 : (N:ℝ) ≤ 4609/(ρ^3*κ) := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 4608/(ρ^3*κ) by positivity)).le
    have h2 : 1 ≤ 1/(ρ^3*κ) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      calc ρ^3*κ ≤ 1*1 := by gcongr; exact pow_le_one₀ hρ.le hρ1
        _ = 1 := one_mul 1
    rw [← hNd] at h1
    calc (N:ℝ) ≤ 4608/(ρ^3*κ) + 1/(ρ^3*κ) := by linarith only [h1, h2]
      _ = _ := by ring
  have hN0 : (0:ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨mm, hmd⟩ : ∃ mm, mm = ⌈32*N/ω⌉₊ := ⟨_, rfl⟩
  have m1 : 32*N/ω ≤ mm := hmd ▸ Nat.le_ceil _
  have m2 : (mm:ℝ) ≤ C₁/κ := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 32*N/ω by positivity)).le
    rw [← hmd] at h1
    have h2 : 1 ≤ 1/κ := by rwa [le_div_iff₀ hκ, one_mul]
    calc (mm:ℝ) ≤ 32*N/ω + 1 := h1
      _ ≤ 32*(4609/(ρ^3*κ))/ω + 1/κ := by gcongr
      _ = _ := by rw [hC₁]; field_simp
  have hcN : 0 < 1/(N:ℝ) := by positivity
  have hcN1 : 1/(N:ℝ) ≤ 1 := by
    rw [div_le_iff₀ hN0, one_mul]; exact_mod_cast hN
  have mp : (1 - 1/(N:ℝ)/4)^mm ≤ ω/8 := by
    refine (pow_inv (y := 8/ω) (by positivity) (by linarith only [hcN1]) (by positivity)
      ?_).trans_eq (by field_simp)
    calc 8/ω = 32*N/ω*(1/(N:ℝ)/4) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  -- the scales
  obtain ⟨h₀, hh₀, hhl⟩ := small_all [1/3, κ/(2*Y), κ*ρ/32, κ*ρ₁/8] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
  obtain ⟨S, S1, S2, S3⟩ := gap_cover hcN hcN1 mm hh₀ (show 0 < ω/16 by positivity)
  obtain ⟨h₁, hh1, hh1l⟩ := small_all (1 :: S.toList) (by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact one_pos
    · exact (S2 y (Finset.mem_toList.1 hy)).1)
  have h1one : h₁ ≤ 1 := hh1l _ (by simp)
  have h1S (h : ℝ) (hh : h ∈ S) : h₁ ≤ h :=
    hh1l _ (List.mem_cons_of_mem _ (Finset.mem_toList.2 hh))
  set c' := ρ^2*κ/16 with hc'
  have hc0 : 0 < c' := by positivity
  -- the size of a cluster
  set A := 20*K*(C₀+1)*(1+a)^3/ω with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨d, hd, hdl⟩ := small_all [ρ₁/16, κ*h₁^2/2, ρ₁/(4*Real.exp A),
      (ω*h₁/(20*K*C₀*(mm+1)))^2/2] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
  have d1 : d ≤ ρ₁/16 := hdl _ (by simp)
  have d2 : d ≤ κ*h₁^2/2 := hdl _ (by simp)
  have d3 : d ≤ ρ₁/(4*Real.exp A) := hdl _ (by simp)
  have d4 : d ≤ (ω*h₁/(20*K*C₀*(mm+1)))^2/2 := hdl _ (by simp)
  -- the steps
  set β₀ := κ*h₁^2 with hβ₀
  have hβ0 : 0 < β₀ := by positivity
  have hΛ0 : 0 < Λ := by linarith only [L2]
  set Q := (4+4*Λ) + (16*Y + 8*(Y+R)/β₀ + 64/β₀) + (3/β₀ + 2*(2*Λ+1)) with hQ
  have hQ0 : 0 < Q := by positivity
  set ζ := c'*h₁*(min (1/(N:ℝ)) (ρ*c'/16)*h₁)/4 with hζ
  have hζ0 : 0 < ζ := by positivity
  obtain ⟨τ, hτ, hτl⟩ := small_all [1, c'*h₁^2/Q, ζ/(2*(4+4*Λ)), ρ*d/13] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
  have τ1 : τ ≤ 1 := hτl _ (by simp)
  have τ2 : τ*Q ≤ c'*h₁^2 := (le_div_iff₀ hQ0).1 (hτl _ (by simp))
  have τ3 : τ*(2*(4+4*Λ)) ≤ ζ := (le_div_iff₀ (by positivity)).1 (hτl _ (by simp))
  have τ4 : τ ≤ ρ*d/13 := hτl _ (by simp)
  obtain ⟨δ₀, hδ₀, hδl⟩ := small_all [τ^2, τ/Y, ω*τ^4/3840, 1/K, 1/16, d/2, (ρ*d/32)^2] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity)
  refine ⟨d, c'*h₁/16, δ₀, hd, by positivity, hδ₀, (hδl (1/16) (by simp)).trans (by norm_num),
    fun δ M b hδ hδ0 hM hb => ?_⟩
  have e1 : δ ≤ τ^2 := hδ0.trans (hδl _ (by simp))
  have e2 : δ ≤ τ/Y := hδ0.trans (hδl _ (by simp))
  have e3 : δ ≤ ω*τ^4/3840 := hδ0.trans (hδl _ (by simp))
  have e4 : δ ≤ 1/K := hδ0.trans (hδl _ (by simp))
  have e5 : δ ≤ 1/16 := hδ0.trans (hδl _ (by simp))
  have e6 : δ ≤ d/2 := hδ0.trans (hδl _ (by simp))
  have e7 : δ ≤ (ρ*d/32)^2 := hδ0.trans (hδl _ (by simp))
  have s1 : √δ ≤ τ := by rw [← Real.sqrt_sq hτ.le]; exact Real.sqrt_le_sqrt e1
  have s2 : √δ ≤ ρ*d/32 := by
    rw [← Real.sqrt_sq (show 0 ≤ ρ*d/32 by positivity)]; exact Real.sqrt_le_sqrt e7
  have s3 : δ ≤ τ := e1.trans (by nlinarith only [τ1, hτ])
  have s4 : Y*δ ≤ τ := by rw [le_div_iff₀ hY] at e2; linarith only [e2]
  obtain ⟨m, ν, J, hm, hme, hν, n1, n2, n3, n4, n5, n6, n7, n8⟩ :=
    pick_sizes hρ hρ1 hρ₁ r1 hd d1 hδ e6
  have hm0 : (0:ℝ) < m := Nat.cast_pos.2 hm
  have hν0 : (0:ℝ) < ν := Nat.cast_pos.2 hν
  have hJ0 : (0:ℝ) < J := Nat.cast_pos.2 (by omega)
  have hD : 0 < δ*m := by positivity
  have hD0 : 0 < √(δ*m) := Real.sqrt_pos.2 hD
  have hDsq : √(δ*m)^2 = δ*m := Real.sq_sqrt hD.le
  refine ⟨ν, hν, by linarith only [n7, d1, r1, hρ], n7, n8, fun X hX => ?_⟩
  -- the drift
  have g1 : (Y*√(δ*m)*√(2*J))^2 ≤ 1 := by
    rw [mul_pow, mul_pow, hDsq, Real.sq_sqrt (by positivity)]
    have h1 : ρ₁*(2*Y^2) ≤ 1 := (le_div_iff₀ (by positivity)).1 r2
    calc _ = δ*m*J*(2*Y^2) := by ring
      _ ≤ ρ₁*(2*Y^2) := by gcongr
      _ ≤ 1 := h1
  have g2 : Y*√(δ*m)*√(2*J) ≤ 1 := by
    exact le_of_sq_le_sq (by rw [one_pow]; exact g1) one_pos.le
  have g3 : 4*(Y*√(δ*m)) ≤ 1 := by
    have h1 : ρ₁*(2*Y^2) ≤ 1 := (le_div_iff₀ (by positivity)).1 r2
    have h2 : (4*(Y*√(δ*m)))^2 ≤ 1^2 := by
      rw [mul_pow, mul_pow, hDsq]
      calc _ = 8*(δ*m)*(2*Y^2) := by ring
        _ ≤ ρ₁*(2*Y^2) := by gcongr; linarith only [n2, d1]
        _ ≤ _ := by linarith only [h1]
    exact le_of_sq_le_sq h2 one_pos.le
  have F : Frame δ e ρ Y τ d X (4*ν) (2*ν) m J :=
    { hδ := hδ, he := he, he1 := he1, hρ := hρ, hρ1 := hρ1, hY := hY, hτ := hτ
      hw := by omega
      hX := hX
      hnw := by omega
      hm := hm, hme := hme
      hJ := by omega
      room := by push_cast; linarith only [n8]
      fit := n3
      drift := g3
      small := by
        have h1 : ρ*d ≤ ρ*(δ*m) := by gcongr
        have h2 : 0 < ρ*d := by positivity
        linarith only [h1, h2, τ4, s4]
      hd := n1
      one := by
        have h1 : √(e*δ) ≤ √δ := Real.sqrt_le_sqrt (mul_le_of_le_one_left hδ.le he1)
        have h2 : ρ*d ≤ ρ*(δ*m) := by gcongr
        linarith only [h1, h2, s2] }
  -- the scales
  set J₁ : ℝ → ℕ := fun h => ⌊κ*(h/√(δ*m))^2⌋₊
  set J₂ : ℝ → ℕ := fun h => ⌈(h/√(δ*m))^2/κ⌉₊
  have hT (h : ℝ) (hh : h ∈ S) := by
    have a1 := (S2 h hh).2
    have a2 := h1S h hh
    have a3 : δ*m ≤ κ*h^2 := by
      calc δ*m ≤ κ*h₁^2 := by linarith only [n2, d2]
        _ ≤ _ := by gcongr
    have a0 := (S2 h hh).1
    exact pick_times (ρ := ρ) hD hκ hκ1 hY a0
      ((a1.trans (hhl (1/3) (by simp))).trans (by norm_num)) n5 a3
      (a1.trans (hhl _ (by simp))) (a1.trans (hhl _ (by simp))) (a1.trans (hhl _ (by simp)))
  have hτ' : 2*τ + 2*(Y*δ) ≤ 4*τ := by linarith only [s4]
  have hτ0 : 0 ≤ 2*τ + 2*(Y*δ) := by positivity
  have hsd : 0 ≤ √δ := Real.sqrt_nonneg _
  have hSc : ∀ h ∈ S, Scale δ ρ Y τ d (c'*h₁/16) κ R Λ m J N (J₁ h) (J₂ h) h := by
    intro h hh
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hT h hh
    have a0 := (S2 h hh).1
    have a2 := h1S h hh
    have a3 : β₀ ≤ κ*h^2 := by rw [hβ₀]; gcongr
    refine ⟨a0, (S2 h hh).2.trans (hhl _ (by simp)), b10, b5,
      show ⌈(h/√(δ*m))^2/κ⌉₊ ≤ J by omega, b7, ?_, by linarith only [a3, d2, hβ₀, hβ0], ?_, ?_,
      ?_, ?_⟩
    · calc _ ≤ _ := b8
        _ = _ := by ring
    · calc _ = _ := by ring
        _ ≤ _ := b9
    · have k1 : 4*Y*(2*τ + 2*(Y*δ)) ≤ τ*(16*Y) := by
        calc _ ≤ 4*Y*(4*τ) := by gcongr
          _ = _ := by ring
      have k2 : 2*(2*τ + 2*(Y*δ))*(Y+R)/(κ*h^2) ≤ τ*(8*(Y+R)/β₀) := by
        calc _ ≤ 2*(4*τ)*(Y+R)/β₀ := by gcongr
          _ = _ := by ring
      have k3 : 4*(2*τ + 2*(Y*δ))^2/(κ*h^2) ≤ τ*(64/β₀) := by
        calc _ ≤ 4*(4*τ)^2/β₀ := by gcongr
          _ = τ*τ*(64/β₀) := by ring
          _ ≤ τ*1*(64/β₀) := by gcongr
          _ = _ := by ring
      have k4 : 3*δ/(κ*h^2) ≤ τ*(3/β₀) := by
        calc _ ≤ 3*τ/β₀ := by gcongr
          _ = _ := by ring
      have k5 : 2*√δ*(2*Λ+1) ≤ τ*(2*(2*Λ+1)) := by
        calc _ ≤ 2*τ*(2*Λ+1) := by gcongr
          _ = _ := by ring
      have k6 : √δ*(4+4*Λ) ≤ τ*(4+4*Λ) := by gcongr
      calc _ ≤ τ*(4+4*Λ) + (τ*(16*Y) + τ*(8*(Y+R)/β₀) + τ*(64/β₀) +
            (τ*(3/β₀) + τ*(2*(2*Λ+1)))) := by gcongr
        _ = τ*Q := by rw [hQ]; ring
        _ ≤ c'*h₁^2 := τ2
        _ ≤ _ := by gcongr
    · calc 2*(c'*h₁/16) = c'*h₁/8 := by ring
        _ ≤ _ := by gcongr
    · calc √δ*(4+4*Λ) ≤ τ*(4+4*Λ) := by gcongr
        _ < ζ := by
          have h1 : 0 < τ*(4+4*Λ) := by positivity
          linarith only [h1, τ3]
        _ ≤ _ := by rw [hζ]; gcongr
  -- the bad event
  have hbd := hbad δ e ρ Y τ d κ R Λ a X (4*ν) (2*ν) m J M S J₁ J₂ F n4 hM g2 L1 e4 hR ha.le hκ
    (fun h hh => by
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hT h hh
      exact ⟨b10, b1, b2, b3, b4,
        show 2*⌊κ*(h/√(δ*m))^2⌋₊ ≤ J by omega, b6⟩)
  set V := ((2*ν/m+3 : ℕ):ℝ)/J with hV
  have hV0 : 0 ≤ V := by positivity
  have V1 : V ≤ C₀ := by
    rw [hV, div_le_iff₀ hJ0]
    have h1 : ((2*ν/m : ℕ):ℝ) ≤ 2*ν/m := by
      have := @Nat.cast_div_le ℝ _ _ _ (2*ν) m
      push_cast at this; exact this
    have h2 : ((2*ν/m+3 : ℕ):ℝ) ≤ 2/(δ*m) := by
      rw [le_div_iff₀ hD, Nat.cast_add, Nat.cast_ofNat]
      calc _ ≤ (2*ν/m+3)*(δ*m) := by gcongr
        _ = 2*(δ*ν) + 3*(δ*m) := by field_simp
        _ ≤ 2 := by linarith only [n8, n2, d1, r1, hρ1, hδ]
    calc _ ≤ 2/(δ*m) := h2
      _ = C₀*(ρ₁/(2*(δ*m))) := by rw [hC₀]; field_simp; norm_num
      _ ≤ _ := by gcongr
  have B1 : 192*δ/τ^4 ≤ ω/20 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [e3]
  have hlog : A ≤ Real.log J := by
    rw [Real.le_log_iff_exp_le hJ0]
    refine le_trans ?_ n5
    rw [le_div_iff₀ (by positivity)]
    have h1 : d*(4*Real.exp A) ≤ ρ₁ := (le_div_iff₀ (by positivity)).1 d3
    calc _ ≤ Real.exp A*(2*(2*d)) := by gcongr
      _ = d*(4*Real.exp A) := by ring
      _ ≤ _ := h1
  have B3 : K*(V/(1+a) + (V+1)*(1+a)^3/Real.log J) ≤ ω/20 + ω/20 := by
    have h1 : K*(V/(1+a)) ≤ ω/20 := le_trans (by gcongr) T3
    have h2 : K*((V+1)*(1+a)^3/Real.log J) ≤ ω/20 := by
      calc _ ≤ K*((C₀+1)*(1+a)^3/A) := by gcongr
        _ = _ := by rw [hA]; field_simp
    rw [mul_add]; linarith only [h1, h2]
  have B4 : K*V*∑ h ∈ S, (√κ^3 + √(δ*m)/h) ≤ ω/20 + ω/20 := by
    have h0 : (S.card:ℝ) ≤ mm := Nat.cast_le.2 S1
    have hx : √(δ*m) ≤ ω*h₁/(20*K*C₀*(mm+1)) := by
      rw [← Real.sqrt_sq (show 0 ≤ ω*h₁/(20*K*C₀*(mm+1)) by positivity)]
      exact Real.sqrt_le_sqrt (by linarith only [n2, d4])
    have h1 : ∑ h ∈ S, (√κ^3 + √(δ*m)/h) ≤ mm*(√κ^3 + ω*h₁/(20*K*C₀*(mm+1))/h₁) := by
      calc _ ≤ ∑ _h ∈ S, (√κ^3 + ω*h₁/(20*K*C₀*(mm+1))/h₁) := by
            refine Finset.sum_le_sum fun h hh => ?_
            have := h1S h hh
            gcongr
        _ = S.card*(√κ^3 + ω*h₁/(20*K*C₀*(mm+1))/h₁) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by gcongr
    have h2 : mm*√κ^3 ≤ C₁*t := by
      rw [hκt]
      calc _ ≤ C₁/κ*t^3 := by gcongr
        _ = _ := by rw [hκd]; field_simp
    have h3 : K*C₀*(C₁*t) ≤ ω/20 := by
      rw [le_div_iff₀ (by positivity)] at t2; linarith only [t2]
    have h4 : K*C₀*(mm*(ω*h₁/(20*K*C₀*(mm+1))/h₁)) ≤ ω/20 := by
      calc _ = ω/20*(mm/(mm+1)) := by field_simp
        _ ≤ ω/20*1 := by
          gcongr
          rw [div_le_iff₀ (by positivity)]; linarith only []
        _ = _ := mul_one _
    have h5 : 0 ≤ ∑ h ∈ S, (√κ^3 + √(δ*m)/h) := Finset.sum_nonneg fun h hh => by
      have := (S2 h hh).1; positivity
    calc _ ≤ K*C₀*(mm*(√κ^3 + ω*h₁/(20*K*C₀*(mm+1))/h₁)) := by gcongr
      _ = K*C₀*(mm*√κ^3) + K*C₀*(mm*(ω*h₁/(20*K*C₀*(mm+1))/h₁)) := by ring
      _ ≤ K*C₀*(C₁*t) + ω/20 := by gcongr
      _ ≤ _ := by linarith only [h3]
  have hP : gaussLaw.real {g | ¬ GoodPath δ Y τ R Λ X (4*ν) (2*ν) m J M S J₁ J₂ g} ≤ ω*7/20 := by
    linarith only [hbd, B1, T2, B3, B4, T5, hω]
  -- the end
  have hw48 : ρ/12 ≤ δ*((4*ν : ℕ):ℝ) := by push_cast; linarith only [n7]
  have hNc : 12*(2/(δ*((4*ν : ℕ):ℝ))) ≤ ρ^2*κ/16*N := by
    calc _ ≤ 12*(2/(ρ/12)) := by gcongr
      _ = ρ^2*κ/16*(4608/(ρ^3*κ)) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have hr0 : 0 ≤ (1 - 1/(N:ℝ)/4)^mm + ω/16 := by
    have : 0 ≤ 1 - 1/(N:ℝ)/4 := by linarith only [hcN1]
    positivity
  refine (here_prob F e5 hb L2 hR.le hκ hN hNc hSc hr0 (by positivity) S3 hP).trans ?_
  have hex : 3*(1/(δ*((4*ν : ℕ):ℝ))) ≤ 36/ρ := by
    calc _ ≤ 3*(1/(ρ/12)) := by gcongr
      _ = _ := by field_simp; norm_num
  have hlast : 2*((1 - 1/(N:ℝ)/4)^mm + ω/16 + ω/16) + 2*(ω*7/20) ≤ 2*ω := by linarith only [mp, hω]
  gcongr

end OracleCount.PhiFinite
