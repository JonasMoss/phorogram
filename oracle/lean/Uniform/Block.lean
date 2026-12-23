module

public import SharpRisk.Main

/-! # One block of a general density

A block whose two end windows cannot be approximated well by constants costs every histogram at
least a constant times 1/n, with a probability bounded below. No constant depends on the density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Uniform
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- Restricting the loss to a smaller interval. -/
theorem loss_mono (hD : Dens f g) (hB : FreePartition B) {l r p q : ℝ} (hl : 0 ≤ l) (hlp : l ≤ p)
    (hpq : p ≤ q) (hqr : q ≤ r) (hr : r ≤ 1) : (∫ x in p..q, (histogram X B x - f x)^2) ≤
      ∫ x in l..r, (histogram X B x - f x)^2 :=
  intervalIntegral.integral_mono_interval hlp hpq hqr (Eventually.of_forall fun _ => sq_nonneg _)
    (hist_err_int hD.cont X hB hl (hlp.trans (hpq.trans hqr)) hr)

/-- A window without knots costs at least the best approximation by a constant. -/
theorem window_cost (hD : Dens f g) (hB : FreePartition B) {l r p q β : ℝ} (hl : 0 ≤ l)
    (hlp : l ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hr : r ≤ 1)
    (h : ∀ x ∈ Ioo p q, ¬ SharpRisk.IsKnot B x)
    (hb : ∀ c, β ≤ ∫ x in p..q, (c - f x)^2) :
    β ≤ ∫ x in l..r, (histogram X B x - f x)^2 := by
  obtain ⟨c, hc⟩ := const_of_no_knot X hB (hl.trans hlp) (hqr.trans hr) h
  refine le_trans ?_ (loss_mono hD hB hl hlp hpq hqr hr)
  refine (hb c).trans_eq ?_
  rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun x hx => by simp only [hc x hx]

/-- Two knots cost the squared count error between them, divided by the length of the block. -/
theorem two_knots (hD : Dens f g) (hn : 0 < n) (hX : ∀ i, 0 ≤ X i) (hB : FreePartition B)
    {l r s t : ℝ} (hl : 0 ≤ l) (hls : l ≤ s) (hst : s < t) (htr : t ≤ r) (hr : r ≤ 1)
    (hs : SharpRisk.IsKnot B s) (ht : SharpRisk.IsKnot B t) : massErr f X s t ^ 2 ≤
      (r-l) * ∫ x in l..r, (histogram X B x - f x)^2 := by
  have h1 := (hist_int X hB (hl.trans hls) hst.le (htr.trans hr)).sub
    (hD.cont.intervalIntegrable (μ := volume) s t)
  have h2 := hist_err_int hD.cont X hB (hl.trans hls) hst.le (htr.trans hr)
  rw [← knot_integral hD hn hX hB hst.le hs ht]
  refine (integral_cauchy hst h1 h2).trans ?_
  exact mul_le_mul (by linarith) (loss_mono hD hB hl hls hst.le htr hr)
    (intervalIntegral.integral_nonneg_of_forall hst.le fun _ => sq_nonneg _) (by linarith)

/-- The cost of a block whose count error is large, with small errors in the end windows. -/
theorem block_cost (hD : Dens f g) (hn : 0 < n) (hX : ∀ i, 0 ≤ X i) (hB : FreePartition B)
    {z l r e A β : ℝ} (hz : 0 ≤ z) (hzl : z < l) (hlr : l ≤ r) (hre : r < e) (he : e ≤ 1)
    (hA0 : 0 < A) (hA : n*(e-z) ≤ A) (hβ : β ≤ 1/16)
    (hb1 : ∀ c, β ≤ n * ∫ x in z..l, (c - f x)^2) (hb2 : ∀ c, β ≤ n * ∫ x in r..e, (c - f x)^2)
    (h1 : ∀ s, z ≤ s → s ≤ l → (n*massErr f X z s)^4 ≤ A^2/4096)
    (h2 : ∀ t, r ≤ t → t ≤ e → (n*massErr f X t e)^4 ≤ A^2/4096)
    (hY : A/4 ≤ (n*massErr f X z e)^2) :
    β ≤ n * ∫ x in z..e, (histogram X B x - f x)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  by_cases k1 : ∃ s ∈ Ioo z l, SharpRisk.IsKnot B s
  swap
  · have := window_cost (X := X) (β := β/n) hD hB hz le_rfl hzl.le (by linarith) he
      (fun x hx hk => k1 ⟨x, hx, hk⟩) fun c => by rw [div_le_iff₀' hn']; exact hb1 c
    rwa [div_le_iff₀' hn'] at this
  by_cases k2 : ∃ t ∈ Ioo r e, SharpRisk.IsKnot B t
  swap
  · have := window_cost (X := X) (β := β/n) hD hB hz (by linarith) hre.le le_rfl he
      (fun x hx hk => k2 ⟨x, hx, hk⟩) fun c => by rw [div_le_iff₀' hn']; exact hb2 c
    rwa [div_le_iff₀' hn'] at this
  obtain ⟨s, hs, ks⟩ := k1
  obtain ⟨t, ht, kt⟩ := k2
  have hst : s < t := by linarith [hs.2, ht.1]
  have h3 := two_knots hD hn hX hB hz hs.1.le hst ht.2.le he ks kt
  have h4 := h1 s hs.1.le hs.2.le
  have h5 := h2 t ht.1.le ht.2.le
  rw [← massErr_add f X hs.1.le (hst.le.trans ht.2.le), ← massErr_add f X hst.le ht.2.le] at hY
  set I := ∫ x in z..e, (histogram X B x - f x)^2
  set a := n*massErr f X z s with ha
  set b := n*massErr f X t e with hb
  set m := massErr f X s t with hm
  have sq_of {u : ℝ} (hu : u^4 ≤ A^2/4096) : u^2 ≤ A/64 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (u^2)^2 = u^4 := by ring
      _ ≤ A^2/4096 := hu
      _ = (A/64)^2 := by ring
  have h6 := sq_of h4
  have h7 := sq_of h5
  have h8 : A/16 ≤ (n*m)^2 := by
    have e : (n:ℝ)*(massErr f X z s + (m + massErr f X t e)) = a + b + n*m := by
      rw [ha, hb]; ring
    rw [e] at hY
    nlinarith [sq_nonneg (a+b-n*m), sq_nonneg (a-b)]
  have h9 : (n:ℝ)*(e-z)*(1/16) ≤ n*(e-z)*(n*I) := by
    have := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ n^2 by positivity)
    nlinarith
  exact hβ.trans (le_of_mul_le_mul_left h9 (mul_pos hn' (by linarith)))

/-- **One block.** A random lower bound for the loss of all partitions on the block, with mean at
least κβ. The end windows are [z,l] and [r,e]. Their masses are small compared with the mass of the
block, and no constant comes within β/n of f on either of them. -/
theorem block_lower : ∃ κ θ : ℝ, 0 < κ ∧ 0 < θ ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n →
    ∀ z l r e : ℝ, 0 ≤ z → z < l → l ≤ r → r < e → e ≤ 1 →
    prim f e - prim f z ≤ 1/2 → e - z ≤ prim f e - prim f z → 1 ≤ n*(e-z) →
    n*(prim f l - prim f z) + 1 ≤ θ*(n*(e-z)) → n*(prim f e - prim f r) + 1 ≤ θ*(n*(e-z)) →
    ∀ β : ℝ, 0 < β → β ≤ 1/16 → (∀ c, β ≤ n * ∫ x in z..l, (c - f x)^2) →
    (∀ c, β ≤ n * ∫ x in r..e, (c - f x)^2) →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧
      κ*β ≤ ∫ X, Z X ∂iidLaw (densLaw f) n ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        Z X ≤ n * ∫ x in z..e, (histogram X B x - f x)^2 := by
  obtain ⟨M, hM, hw⟩ := window_pairs
  have hM0 : 0 < M := by linarith
  refine ⟨1/(512*M), 1/(2048*M), by positivity, by positivity, ?_⟩
  intro f g hD n hn z l r e hz hzl hlr hre he hp12 hpl hA1' hs1 hs2 β hβ0 hβ hb1 hb2
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have := hD.prob
  set P := iidLaw (densLaw f) n
  have hze : z ≤ e := by linarith
  have hm1 := hD.mono hzl.le
  have hm2 := hD.mono hlr
  have hm3 := hD.mono hre.le
  obtain ⟨K, -, -, hKi, hKe, hKb⟩ := hw f _ hD n hn z e hz hze he hp12
  obtain ⟨K₁, -, hK₁, hK₁i, hK₁e, hK₁b⟩ := hw f _ hD n hn z l hz hzl.le (by linarith) (by linarith)
  obtain ⟨K₂, -, hK₂, hK₂i, hK₂e, hK₂b⟩ := hw f _ hD n hn r e (by linarith) hre.le he (by linarith)
  have hv := mass_var_eq hD (show 0 < n by omega) hz hze he
  have hvi := (hD.mass_var (show 0 < n by omega) hz hze he).1
  set p := prim f e - prim f z
  set p₁ := prim f l - prim f z
  set p₂ := prim f e - prim f r
  set A := (n:ℝ)*p with hAd
  have hA : n*(e-z) ≤ A := mul_le_mul_of_nonneg_left hpl hn'.le
  have hp0 : 0 < p := by linarith
  have hA1 : 1 ≤ A := hA1'.trans hA
  have hA0 : 0 < A := by linarith
  let L := 32*M
  have hL : 0 < L := by positivity
  let W (X : Fin n → ℝ) := (n*massErr f X z e)^2/A
  let br (X : Fin n → ℝ) := (W X - 1/4 - K X/A^2/L)/L - (4096/A^2*K₁ X + 4096/A^2*K₂ X)
  have hWi : Integrable W P := by
    refine (hvi.const_mul ((n:ℝ)^2/A)).congr (Eventually.of_forall fun X => ?_)
    simp only [W]; ring
  have hbi1 := (hWi.sub (integrable_const (1/4))).sub ((hKi.div_const (A^2)).div_const L)
  have hbi2 := (hK₁i.const_mul (4096/A^2)).add (hK₂i.const_mul (4096/A^2))
  have hWe : 1/2 ≤ ∫ X, W X ∂P := by
    have e : ∫ X, W X ∂P = 1 - p := by
      have e1 : W = fun X => (n:ℝ)^2/A * massErr f X z e^2 := by
        ext X; simp only [W]; ring
      rw [e1, integral_const_mul, hv, hAd]
      field_simp
    rw [e]; linarith
  have hKe' : ∫ X, K X ∂P ≤ 4*M*A^2 := by
    refine hKe.trans ?_
    have : (A+1)^2 ≤ 4*A^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left this hM0.le]
  have hsmall {q : ℝ} (h0 : 0 ≤ q) (hq : n*q+1 ≤ 1/(2048*M)*(n*(e-z))) :
      4096/A^2*(M*(n*q+1)^2) ≤ 1/(1024*M) := by
    have h1 : n*q+1 ≤ 1/(2048*M)*A :=
      hq.trans (mul_le_mul_of_nonneg_left hA (by positivity))
    have h2 : (n*q+1)^2 ≤ (1/(2048*M)*A)^2 := pow_le_pow_left₀ (by positivity) h1 2
    calc _ ≤ 4096/A^2*(M*(1/(2048*M)*A)^2) := by gcongr
      _ = 1/(1024*M) := by field_simp; norm_num
  have hc (k : ℝ) (hk : 0 ≤ k) : 0 ≤ 4096/A^2*k := by positivity
  refine ⟨fun X => β * br X, (((hbi1.div_const L).sub hbi2).const_mul _), ?_, ?_⟩
  · rw [integral_const_mul, mul_comm β]
    refine mul_le_mul_of_nonneg_right ?_ hβ0.le
    have e : ∫ X, br X ∂P = ((∫ X, W X ∂P) - 1/4 - (∫ X, K X ∂P)/A^2/L)/L -
        (4096/A^2*(∫ X, K₁ X ∂P) + 4096/A^2*(∫ X, K₂ X ∂P)) := by
      have e1 := integral_sub (hbi1.div_const L) hbi2
      have e2 := integral_sub (hWi.sub (integrable_const (1/4))) ((hKi.div_const (A^2)).div_const L)
      have e3 := integral_sub hWi (integrable_const (μ := P) (1/4:ℝ))
      have e4 := integral_add (hK₁i.const_mul (4096/A^2)) (hK₂i.const_mul (4096/A^2))
      simp only [Pi.sub_apply, Pi.add_apply, integral_div, integral_const_mul, integral_const,
        probReal_univ, one_smul] at e1 e2 e3 e4
      rw [e4, e2, e3] at e1
      exact e1
    rw [e]
    have h1 : (∫ X, K X ∂P)/A^2/L ≤ 1/8 := by
      rw [div_div, div_le_iff₀ (by positivity)]; simp only [L]; linarith
    have h2 : 1/(256*M) ≤ ((∫ X, W X ∂P) - 1/4 - (∫ X, K X ∂P)/A^2/L)/L := by
      rw [le_div_iff₀ hL]
      have : 1/(256*M)*L = 1/8 := by simp only [L]; field_simp; norm_num
      linarith
    have h3 := (mul_le_mul_of_nonneg_left hK₁e (show 0 ≤ 4096/A^2 by positivity)).trans
      (hsmall (by linarith) hs1)
    have h3' := (mul_le_mul_of_nonneg_left hK₂e (show 0 ≤ 4096/A^2 by positivity)).trans
      (hsmall (by linarith) hs2)
    have h4 : 1/(256*M) = 1/(512*M) + (1/(1024*M) + 1/(1024*M)) := by field_simp; norm_num
    linarith
  · filter_upwards [hKb, hK₁b, hK₂b, hD.reg n] with X h h1 h2 hr B hB
    have hI : 0 ≤ (n:ℝ) * ∫ x in z..e, (histogram X B x - f x)^2 :=
      mul_nonneg hn'.le (intervalIntegral.integral_nonneg_of_forall hze fun _ => sq_nonneg _)
    have hb := bracket (W := W X) (K := K X/A^2) (K₁ := 4096/A^2*K₁ X) (K₂ := 4096/A^2*K₂ X) hL
      (by
        have := h z e le_rfl hze le_rfl
        simp only [W]
        rw [div_pow, ← pow_mul]
        exact div_le_div_of_nonneg_right this (by positivity))
      (hc _ (hK₁ X)) (hc _ (hK₂ X))
    change β * br X ≤ _
    rcases le_or_gt (br X) 0 with h0 | h0
    · exact (mul_nonpos_of_nonneg_of_nonpos hβ0.le h0).trans hI
    · obtain ⟨g0, g1, g2⟩ := hb.2 h0
      refine (mul_le_of_le_one_right hβ0.le hb.1).trans ?_
      have hsm {k : ℝ} (hk : 4096/A^2*k ≤ 1) : k ≤ A^2/4096 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity)] at hk; linarith
      refine block_cost hD (show 0 < n by omega) (fun i => (hr.mem i).1.le) hB hz hzl hlr hre he
        hA0 hA hβ hb1 hb2 (fun s hs hs' => (h1 z s le_rfl hs hs').trans (hsm g1))
        (fun t ht ht' => (h2 t e ht ht' le_rfl).trans (hsm g2)) ?_
      simp only [W] at g0
      rw [le_div_iff₀ hA0] at g0
      linarith

end OracleCount.Uniform
