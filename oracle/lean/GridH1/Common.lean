module

public import GridH1.Energy

/-! A common loss bound for grids with mesh at most 1/(4T²).
Bracket each rounded bin between two fixed intervals before sampling. -/
open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {n : ℕ} {T M : ℝ}

private theorem bracket (hf : Dens f g) (hM : 0 < M) (hb : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1)
    (hl : b-a ≤ 1/(4*T^2)) (hr : d-c ≤ 1/(4*T^2)) (hw : d-a ≤ 2/T) :
    ∃ R : (Fin n → ℝ) → ℝ, Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ 32*M+2*M^2 ∧
      ∀ X l r, a ≤ l → l ≤ b → c ≤ r → r ≤ d → 4*T*(r-l) ≥ 1 →
        n*(massErr f X l r ^ 2/(r-l)) ≤ R X := by
  have := hf.prob
  have ht : 0 < T := by linarith
  have hn' : (0:ℝ) < n := by rw [hn]; positivity
  have hn0 : 0 < n := by exact_mod_cast hn'
  have lip (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      prim f y - prim f x ≤ M*(y-x) := by
    rw [prim_sub hf.cont]
    have h := intervalIntegral.integral_mono_on (μ := volume) hxy
      (hf.cont.intervalIntegrable x y) (intervalIntegrable_const (c := M))
      fun t ht => hb t ⟨hx.trans ht.1, ht.2.trans hy⟩
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (y-x)] at h
  obtain ⟨i₁,e₁⟩ := hf.mass_var hn0 ha (hab.trans (hbc.trans hcd)) hd
  obtain ⟨i₂,e₂⟩ := hf.mass_var hn0 (ha.trans hab) hbc (hcd.trans hd)
  let E := 2*M*(1/(4*T^2))
  let R (X : Fin n → ℝ) := 8*T*n*(massErr f X a d ^ 2 + massErr f X b c ^ 2 + E^2)
  refine ⟨R, ((i₁.add i₂).add (integrable_const _)).const_mul _, ?_, ?_⟩
  · unfold R
    rw [integral_const_mul, integral_add (show Integrable (fun X => massErr f X a d ^ 2 + massErr f X b c ^ 2) _ from i₁.add i₂) (integrable_const _),
      integral_add i₁ i₂, integral_const, probReal_univ, one_smul]
    have hp : prim f d - prim f a ≤ M*(2/T) :=
      (lip a d ha (by linarith) hd).trans (by gcongr)
    have hq : prim f c - prim f b ≤ M*(2/T) := by linarith [hf.mono hab,hf.mono hcd]
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (e₁.trans (div_le_div_of_nonneg_right hp hn'.le))
        (e₂.trans (div_le_div_of_nonneg_right hq hn'.le))) le_rfl) (by positivity)) ?_
    unfold E
    rw [hn]
    field_simp
    linarith
  intro X l r h1 h2 h3 h4 h5
  have hlr := h2.trans (hbc.trans h3)
  have p : prim f b - prim f a ≤ M*(1/(4*T^2)) :=
    (lip a b ha hab (by linarith)).trans (mul_le_mul_of_nonneg_left hl hM.le)
  have q : prim f d - prim f c ≤ M*(1/(4*T^2)) :=
    (lip c d (by linarith) hcd hd).trans (mul_le_mul_of_nonneg_left hr hM.le)
  have up : massErr f X l r ≤ massErr f X a d + E := by
    unfold massErr E
    rw [sampleMass_eq X hlr, sampleMass_eq X (by linarith : a ≤ d)]
    linarith [leftCDF_mono X h1,leftCDF_mono X h4,hf.mono h2,hf.mono h3]
  have dn : -massErr f X l r ≤ -massErr f X b c + E := by
    unfold massErr E
    rw [sampleMass_eq X hlr, sampleMass_eq X hbc]
    linarith [leftCDF_mono X h2,leftCDF_mono X h3,hf.mono h1,hf.mono h4]
  have sq : massErr f X l r ^ 2 ≤ 2*(massErr f X a d ^ 2 + massErr f X b c ^ 2 + E^2) := by
    rcases le_total 0 (massErr f X l r) with h|h
    · nlinarith only [pow_le_pow_left₀ h up 2,sq_nonneg (massErr f X a d - E),
        sq_nonneg (massErr f X b c)]
    · nlinarith only [pow_le_pow_left₀ (neg_nonneg.mpr h) dn 2,sq_nonneg (massErr f X b c + E),
        sq_nonneg (massErr f X a d)]
  have hw' : 0 < r-l := pos_of_mul_pos_right (by linarith : 0 < 4*T*(r-l)) (by positivity)
  rw [← mul_div_assoc, div_le_iff₀ hw']
  unfold R
  have hh := mul_le_mul_of_nonneg_left h5 (mul_nonneg hn'.le (sq_nonneg (massErr f X l r)))
  have h6 := mul_le_mul_of_nonneg_left sq (show 0 ≤ n*(4*T)*(r-l) by positivity)
  linarith only [hh,h6]

/-- A single integrable bound on the scaled loss of competitors on all fine grids. -/
theorem common_loss (hf : Dens f g) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (T : ℝ), 1 ≤ T → (n:ℝ) = T^3 →
      ∃ D : (Fin n → ℝ) → ℝ, Integrable D (iidLaw (densLaw f) n) ∧
        (∫ X, D X ∂iidLaw (densLaw f) n) ≤ A*T ∧
        ∀ X G, 4*T^2 ≤ (G:ℕ) → ∃ C, PartitionOn (OnGrid G) C ∧ (n:ℝ)*lossOf f X C ≤ D X := by
  have := hf.prob
  obtain ⟨m,hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hf.cont.continuousOn
  let M := max 1 m
  have hM : 0 < M := lt_max_of_lt_left one_pos
  have hb (x) (hx : x ∈ Icc (0:ℝ) 1) : f x ≤ M :=
    le_trans (hm (mem_image_of_mem f hx)) (le_max_right _ _)
  let Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  refine ⟨4*Γ + 2*(32*M+2*M^2),by positivity,fun n T hT hn => ?_⟩
  have ht : 0 < T := by linarith
  let N := ⌈T⌉₊
  have hN : T ≤ N := Nat.le_ceil _
  have hN2 : (N:ℝ) ≤ 2*T := by unfold N; linarith [Nat.ceil_lt_add_one ht.le]
  have hp := ht.trans_le hN
  have hN0 : 0 < N := by exact_mod_cast hp
  let y (i : ℕ) := (i:ℝ)/N
  let w := 1/(4*T^2)
  let z (i : ℕ) := max 0 (y i-w)
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ 1/(4*T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hz (i) : z i ≤ y i := max_le (by unfold y; positivity) (by linarith)
  have e (i) : y i - z i ≤ w := by unfold z; linarith [le_max_right (0:ℝ) (y i-w)]
  have gap (i) : 1/(4*T) ≤ z (i+1)-y i ∧ y (i+1)-z i ≤ 2/T := by
    have eq : y (i+1)-y i = 1/N := by simp [y,add_div]
    have h1 := one_div_le_one_div_of_le hp hN2
    have h2 := one_div_le_one_div_of_le ht hN
    rw [show 1/(2*T) = 2*(1/(4*T)) by ring] at h1
    rw [show 1/T = 4*(1/(4*T)) by ring] at h2
    rw [show 2/T = 8*(1/(4*T)) by ring]
    constructor <;> linarith [e i,e (i+1)]
  have sep (i) : y i < z (i+1) := sub_pos.mp (lt_of_lt_of_le (by positivity) (gap i).1)
  choose! R hi he hR using fun i (h : i ∈ Finset.range N) =>
    bracket hf hM hb hT hn (le_max_left (0:ℝ) (y i-w)) (hz i) (sep i).le (hz (i+1))
      ((div_le_one hp).mpr (by exact_mod_cast Finset.mem_range.mp h)) (e i) (e (i+1)) (gap i).2
  refine ⟨fun X => 4*Γ*T + ∑ i ∈ Finset.range N, R i X,
    (integrable_const _).add (integrable_finsetSum _ hi),?_,fun X G hG => ?_⟩
  · rw [integral_add (integrable_const _) (integrable_finsetSum _ hi),integral_const,
      probReal_univ,one_smul,integral_finsetSum _ hi]
    have h := Finset.sum_le_sum he
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
    linarith [mul_le_mul_of_nonneg_right hN2 (by positivity : 0 ≤ 32*M+2*M^2)]
  have hg : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hG
  have hg0 : 0 < G := by exact_mod_cast hg
  let a (i : ℕ) := i*G/N
  let x (i : ℕ) := (a i:ℝ)/G
  have bounds (i) : z i ≤ x i ∧ x i ≤ y i := by
    have h1 : (a i:ℝ) ≤ ((i*G:ℕ):ℝ)/N := Nat.cast_div_le
    have h2 : ((i*G:ℕ):ℝ) < (a i*N+N:ℕ) := by exact_mod_cast Nat.lt_div_mul_add (a := i*G) hN0
    push_cast at h1 h2
    constructor
    · refine max_le (by unfold x; positivity) ?_
      have h3 : y i - 1/G ≤ x i := by
        unfold y x
        field_simp
        linarith
      exact le_trans (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hG) _) h3
    unfold x y
    rw [div_le_div_iff₀ hg hp]
    exact (le_div_iff₀ hp).mp h1
  have mono (i) : x i < x (i+1) := (bounds i).2.trans_lt ((sep i).trans_le (bounds _).1)
  have ha (i) (_ : i < N) : a i < a (i+1) := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hg).mp (mono i)
  have hle (i) (hi : i ≤ N) : a i ≤ G := Nat.div_le_of_le_mul (Nat.mul_le_mul_right G hi)
  have x0 : x 0 = 0 := by simp [x,a]
  have xN : x N = 1 := by unfold x a; rw [Nat.mul_div_cancel_left _ hN0,div_self hg.ne']
  obtain ⟨C,hC,hl⟩ := knots_patch hf X hg0 N ha hle
  change Patch _ (x 0) (x N) C at hC
  rw [x0,xN] at hC
  refine ⟨C,⟨hC.proper,hC.knots,hC.sep,hC.covers⟩,
    le_trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)) ?_⟩
  have eq : Γ = ∑ i ∈ Finset.range N, ∫ t in x i..x (i+1), g t ^ 2 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun i _ => hf.sq _ _,x0,xN]
  dsimp only
  rw [eq,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_add]
  refine add_le_add ?_ (hR i hi X _ _ (bounds i).1 (bounds i).2 (bounds _).1 (bounds _).2
    (by
      change 1 ≤ 4*T*(x (i+1)-x i)
      rw [mul_comm,← div_le_iff₀ (by positivity)]
      linarith [(gap i).1,(bounds i).2,(bounds (i+1)).1]))
  have hu : x (i+1)-x i ≤ 2/T := by linarith [(gap i).2,(bounds i).1,(bounds (i+1)).2]
  have h0 : 0 ≤ ∫ t in x i..x (i+1), g t ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (mono i).le fun _ => sq_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr (mono i).le) hu 2) h0) (Nat.cast_nonneg n)) ?_
  rw [hn]
  field_simp
  linarith

end OracleCount.GridH1
