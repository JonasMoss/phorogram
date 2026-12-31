import CountCurve.Good
import CountCurve.Critical

/-! # The gaps settle when n^(1/3) w has a positive limit -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local GeneralPilot SharpRisk BinNumber FrequencyRule

/-- Loss minus score from lower bounds at three weights and one upper bound. -/
theorem pin {m j : ℕ} {a u v p : ℕ → ℝ} {z S D E₁ E₂ η e : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (h0 : ∀ t ≤ m, a t - p t*z - E₁ ≤ S)
    (hu : ∀ t ≤ m, u t - p t*z - E₁ ≤ S + (η+4*η^2)*D)
    (hv : ∀ t ≤ m, v t - p t*z - E₁ ≤ S + (-η+4*η^2)*D)
    (hS : ∃ t ≤ m, S ≤ a t - p t*z + E₂) (ht : ∀ t ≤ m, 2*a t - u t - v t ≤ e*η)
    (hE : E₁ + E₂ ≤ e*η) (hE1 : 0 ≤ E₁) (hE2 : 0 ≤ E₂) (hD : 4*η*D ≤ e)
    (hj : j ≤ m) (hmax : ∀ t ≤ m, a t - p t*z ≤ a j - p j*z) :
    |D - S - ((u j - a j)/η - (a j - p j*z))| ≤ 4*e := by
  obtain ⟨t, htm, hS⟩ := hS
  have s1 := h0 j hj
  have s2 := hS.trans (add_le_add_left (hmax t htm) E₂)
  have s3 := hu j hj
  have s4 := hv j hj
  have s5 := ht j hj
  have he : e*η ≤ e := by
    have : 0 ≤ e := by
      by_contra hneg
      nlinarith [not_le.mp hneg]
    nlinarith
  have h5 : 4*η^2*D ≤ e*η := by
    have := mul_le_mul_of_nonneg_right hD hη.le
    calc _ = 4*η*D*η := by ring
      _ ≤ _ := this
  have d1 : (u j - a j)/η ≤ D + 2*e := by
    rw [div_le_iff₀ hη]; nlinarith
  have d2 : D - 3*e ≤ (u j - a j)/η := by
    rw [le_div_iff₀ hη]; nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- The losses of all fits with many bins are bounded, with high probability. -/
theorem loss_likely {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {w : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) {δ ζ : ℝ} (hδ : 0 < δ)
    (hζ : 0 < ζ) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ d →
      n*w n*τ ≤ 1 → (sampleLaw f n).real {X | ∃ k : Numbers (w n), δ ≤ k*w n ∧
        K < n*w n*histLoss f X (cutBins (d k X))} ≤ ζ := by
  obtain ⟨C, a, w₀, hC, ha, hw₀, hctl⟩ := control h hne
  let Λ := c^3+1
  have hΛ : 0 < Λ := by positivity
  let s := √(C/ζ)
  have hs : 0 < s := by positivity
  have hs2 : s^2 = C/ζ := Real.sq_sqrt (by positivity)
  refine ⟨C*(1 + s + Λ/δ^2), by positivity, ?_⟩
  filter_upwards [width_window hc hw₀ hw, (cube_limit hw).eventually
    (gt_mem_nhds (show c^3 < Λ by simp only [Λ]; linarith))] with n hn hcub τ d hd hτ
  obtain ⟨n2, hpos, hle, hone, -⟩ := hn
  obtain ⟨R, Z, H⟩ := hctl n n2 (w n) hpos hle hone
  have := sampleLaw_prob h.h1 n
  have hs0 : 0 < n*w n := zero_lt_one.trans_le hone
  have hmark := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => sq_nonneg (Z X)) H.int
    ((s/(n*w n))^2)).trans H.mean
  have hb : (sampleLaw f n).real {X | (s/(n*w n))^2 ≤ Z X^2} ≤ ζ := by
    refine le_of_mul_le_mul_left (hmark.trans (le_of_eq ?_))
      (show 0 < (s/(n*w n))^2 by positivity)
    rw [div_pow, hs2]
    have := (pow_pos hs0 2).ne'
    generalize ((n:ℝ)*w n)^2 = y at this ⊢
    field_simp
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hb
  filter_upwards [H.all] with X hX hbad
  obtain ⟨k, hk, hlt⟩ := hbad
  change (s/(n*w n))^2 ≤ Z X^2
  by_contra hno
  have hZ : Z X < s/(n*w n) := lt_of_pow_lt_pow_left₀ 2 (by positivity) (not_le.mp hno)
  rw [lt_div_iff₀ hs0] at hZ
  have h1 := (hX k (d k X) τ k.2.1 k.2.2 (hd.near k X)).2.2
  have hk0 : (0:ℝ) < (k:ℕ) := by exact_mod_cast k.2.1
  have h3 : n*w n*(1/((k:ℕ):ℝ)^2) ≤ Λ/δ^2 := by
    have h4 : 1/((k:ℕ):ℝ)^2 ≤ w n^2/δ^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc δ^2 ≤ (k*w n)^2 := pow_le_pow_left₀ hδ.le hk 2
        _ = _ := by ring
    calc _ ≤ n*w n*(w n^2/δ^2) := by gcongr
      _ = n*(w n)^3/δ^2 := by ring
      _ ≤ _ := by gcongr
  have h5 := mul_le_mul_of_nonneg_left h1 hs0.le
  have h6 : n*w n*(C*(τ + Z X + 1/((k:ℕ):ℝ)^2)) ≤ C*(1 + s + Λ/δ^2) := by
    calc _ = C*(n*w n*τ + Z X*(n*w n) + n*w n*(1/((k:ℕ):ℝ)^2)) := by ring
      _ ≤ _ := by gcongr
  linarith

/-- **The gaps settle.** -/
theorem settle {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {w : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ d → 0 ≤ τ →
      n*w n*τ ≤ κ → Settled f d δ ε := by
  have H := h.h1
  obtain ⟨m₀, M₀, Θ, P⟩ := exists_profile h c
  obtain ⟨K, hK, hloss⟩ := loss_likely h hne hc hw hδ (half_pos hε)
  let e := ε/8
  have he : 0 < e := by positivity
  obtain ⟨A, hA, htop⟩ := P.top_price (half_pos hδ)
  obtain ⟨η, η0, η1, η2, htilt⟩ := P.tilt_all A (show 0 < min (e/2) (e/(4*K)) by positivity)
  have η3 : 4*η*K ≤ e := by
    have := η1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  let σ := min 1 (e*η/40)
  have hσ : 0 < σ := by positivity
  have σ1 : σ ≤ 1 := min_le_left _ _
  have σ2 : 40*σ ≤ e*η := by
    have : σ ≤ e*η/40 := min_le_right _ _
    linarith
  have h00 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have hη' : |η| ≤ 1/2 := by rw [abs_of_pos η0]; linarith
  have hη'' : |-η| ≤ 1/2 := by rwa [abs_neg]
  obtain ⟨P₀, hP0, hpack⟩ := P.curve_packed h00 hσ
  -- the prices A, A - r, ..., -P₀
  obtain ⟨m, hm⟩ := exists_nat_gt ((A+P₀)/σ)
  have hm0 : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hm
  let r := (A+P₀)/m
  have hr : 0 ≤ r := by positivity
  have hrσ : r ≤ σ := by
    rw [div_lt_iff₀ hσ] at hm
    simp only [r]; rw [div_le_iff₀ hm0]; linarith
  have hlast : A - m*r = -P₀ := by simp only [r]; field_simp; ring
  let B := A+P₀+1
  have hB1 : 1 ≤ B := by simp only [B]; linarith
  have hB : ∀ t : ℕ, t ≤ m → |A-t*r| ≤ B := fun t ht => by
    have h1 : (t:ℝ)*r ≤ m*r := by gcongr
    have h2 : 0 ≤ (t:ℝ)*r := by positivity
    simp only [B]
    rw [abs_le]; constructor <;> linarith
  let Q : Finset (ℝ × ℝ) := insert (0,0) ((Finset.range (m+1)).image (fun t : ℕ => (A-t*r,(0:ℝ))) ∪
    (Finset.range (m+1)).image (fun t : ℕ => (A-t*r,η)) ∪
    (Finset.range (m+1)).image (fun t : ℕ => (A-t*r,-η)))
  have hQ : ∀ x ∈ Q, |x.2| ≤ 1/2 := by
    intro x hx
    simp only [Q, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | ⟨t, -, rfl⟩ <;> assumption
  have q0 : ((0:ℝ),(0:ℝ)) ∈ Q := by simp [Q]
  have qa : ∀ t ≤ m, (A-(t:ℝ)*r,(0:ℝ)) ∈ Q := fun t ht => by
    simp only [Q, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr (Or.inl (Or.inl ⟨t, by omega, rfl⟩))
  have qu : ∀ t ≤ m, (A-(t:ℝ)*r,η) ∈ Q := fun t ht => by
    simp only [Q, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr (Or.inl (Or.inr ⟨t, by omega, rfl⟩))
  have qv : ∀ t ≤ m, (A-(t:ℝ)*r,-η) ∈ Q := fun t ht => by
    simp only [Q, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr (Or.inr ⟨t, by omega, rfl⟩)
  -- the length of the blocks
  obtain ⟨J₀, hgood⟩ := good_likely h hc hw hσ (half_pos hε)
  have hlim : ∀ᶠ J : ℕ in atTop, ∀ t ∈ Finset.range (m+1),
      curveAt (sl f c) (ext f) (A-t*r) 0 J ≤ curve (sl f c) (ext f) (A-t*r) 0 + σ :=
    (Finset.eventually_all _).mpr fun t _ => ((P.curveAt_tendsto (A-t*r) h00).eventually
      (gt_mem_nhds (show _ < curve (sl f c) (ext f) (A-t*r) 0 + σ by linarith))).mono
        fun J hJ => hJ.le
  obtain ⟨N, hN⟩ := exists_nat_ge (7*B/σ)
  obtain ⟨J, hJl, hJ0, hJN⟩ := (hlim.and ((eventually_ge_atTop J₀).and
    (eventually_ge_atTop (N+1)))).exists
  have hJp : 0 < J := by omega
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJp
  have hJB : 7*B/J ≤ σ := by
    have : 7*B/σ ≤ J := hN.trans (by exact_mod_cast (show N ≤ J by omega))
    rw [div_le_iff₀ hσ] at this
    rw [div_le_iff₀ hJ']; linarith
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hloss, hgood J hJ0 Q hQ, width_window hc (show 0 <
    min (δ/2) (σ/(2*B*J)) by positivity) hw] with n hK hg hn τ d hd hτ0 hτ
  obtain ⟨hn2, hpos, hwle, hone, -⟩ := hn
  obtain ⟨w1, w2⟩ := le_min_iff.mp hwle
  have hwB : 2*B*(w n*J) ≤ σ := by
    rw [le_div_iff₀ (by positivity)] at w2; linarith
  have hK := hK τ d hd (hτ.trans σ1)
  obtain ⟨Ω, mΩ, μ, hμ, X, W, hX, hbad⟩ := hg
  have := sampleLaw_prob H n
  -- the numbers γ
  let a := fun t : ℕ => curveAt (sl f c) (ext f) (A-t*r) 0 J
  let u := fun t : ℕ => curveAt (sl f c) (ext f) (A-t*r) η J
  let v := fun t : ℕ => curveAt (sl f c) (ext f) (A-t*r) (-η) J
  have hmax : ∀ z : ℝ, ∃ j ≤ m, ∀ t ≤ m, a t - (A-t*r)*z ≤ a j - (A-j*r)*z := fun z => by
    obtain ⟨j, hj, hj'⟩ := Finset.exists_max_image (Finset.range (m+1))
      (fun t : ℕ => a t - (A-t*r)*z) ⟨0, by simp⟩
    exact ⟨j, by have := Finset.mem_range.mp hj; omega,
      fun t ht => hj' t (Finset.mem_range.mpr (by omega))⟩
  choose j hj hjmax using hmax
  let γ : Numbers (w n) → ℝ := fun k => (u (j (k*w n)) - a (j (k*w n)))/η -
    (a (j (k*w n)) - (A-(j (k*w n))*r)*(k*w n))
  refine ⟨γ, ?_⟩
  let S₁ := {X : Fin n → ℝ | ∃ k : Numbers (w n), δ ≤ k*w n ∧
        K < n*w n*histLoss f X (cutBins (d k X))}
  have pull : ∀ S : Set (Fin n → ℝ), μ.real (X ⁻¹' S) ≤ (sampleLaw f n).real S := fun S => by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    change μ (X ⁻¹' S) ≤ (iidLaw (densLaw f) n) S
    rw [← hX.map_eq]; exact Measure.le_map_apply hX.measurable.aemeasurable S
  have hmeas := unsettled_meas H hpos hd γ δ ε
  have hpre : (sampleLaw f n).real (unsettled f d γ δ ε) = μ.real (X ⁻¹' unsettled f d γ δ ε) := by
    change (iidLaw (densLaw f) n).real _ = _
    unfold Measure.real
    rw [hX.measure_preimage hmeas.nullMeasurableSet]
  rw [hpre]
  have hsub : X ⁻¹' unsettled f d γ δ ε ⊆
      X ⁻¹' S₁ ∪ {ω | ¬Good f (X ω) (w n) c J (fun i => W i ω) Q σ} := by
    intro ω hω
    by_contra hno
    obtain ⟨g1, g2⟩ := not_or.mp hno
    have G : Good f (X ω) (w n) c J (fun i => W i ω) Q σ := not_not.mp g2
    have hL : ∀ k : Numbers (w n), δ ≤ k*w n → n*w n*histLoss f (X ω) (cutBins (d k (X ω))) ≤ K :=
      fun k hk => by
        by_contra hlt
        exact g1 ⟨k, hk, not_le.mp hlt⟩
    let ref := refAll f (X ω) (w n) J (blocks (w n) J) fun i => W i ω
    have hd0 : 0 < w n*J := by positivity
    have hroom := G.frame.room
    have hnode : ∀ i : Fin (blocks (w n) J), 0 < f (node (w n) J i) := fun i => by
      refine h.pos _ ⟨by unfold node; positivity, ?_⟩
      have := node_le (J := J) hpos i.2.le
      linarith
    have hgJ : w n*(blocks (w n) J) ≤ 1/J := by
      rw [le_div_iff₀ hJ']; unfold node at hroom; linarith
    suffices main : ∀ k : Numbers (w n), δ ≤ k*w n →
        |n*w n*gapOf f (X ω) (cutBins (d k (X ω))) + n*w n*(∫ x in (0:ℝ)..1, f x^2) - ref - γ k| ≤
          4*e by
      obtain ⟨k, l, hk, hl, hlt⟩ := hω
      have m1 := main k hk
      have m2 := main l hl
      have : |n*w n*(gapOf f (X ω) (cutBins (d k (X ω))) - gapOf f (X ω) (cutBins (d l (X ω)))) -
          (γ k - γ l)| ≤ ε := by
        rw [abs_le] at m1 m2 ⊢
        simp only [e] at m1 m2
        constructor <;> linarith [m1.1, m1.2, m2.1, m2.2]
      linarith
    intro k hk
    set c' := d k (X ω)
    have near := hd.near k (X ω)
    -- the lower bounds
    have low : ∀ (t : ℕ), t ≤ m → ∀ q : ℝ, |q| ≤ 1/4 → (A-(t:ℝ)*r, q) ∈ Q →
        curveAt (sl f c) (ext f) (A-t*r) q J - (A-t*r)*(k*w n) - 6*σ ≤
        n*w n*score (X ω) (cutBins c') + ref + (q+4*q^2)*(n*w n*histLoss f (X ω) (cutBins c')) := by
      intro t ht q hq hmem
      have l1 := G.frame.low H hnode G.insert hq (A-t*r) near.wide
      have l2 := (abs_le.mp (G.values _ hmem)).1
      have l3 : |A-t*r| *(w n*(7*(blocks (w n) J)+2*J)) ≤ 2*σ := by
        calc _ ≤ B*(w n*(7*(blocks (w n) J)+2*J)) := by gcongr; exact hB t ht
          _ = 7*B*(w n*(blocks (w n) J)) + 2*B*(w n*J) := by ring
          _ ≤ 7*B*(1/J) + σ := by gcongr
          _ = 7*B/J + σ := by ring
          _ ≤ 2*σ := by linarith
      simp only at l2
      linarith
    -- the upper bound
    have hk1 : (1:ℕ) ≤ (k:ℕ) := k.2.1
    have high : ∃ t ≤ m, n*w n*score (X ω) (cutBins c') + ref ≤ a t - (A-t*r)*(k*w n) + 11*σ := by
      have v0 := (abs_le.mp (G.values _ q0)).1
      have vA := (abs_le.mp (G.values _ (qa 0 (Nat.zero_le _)))).2
      have vP := (abs_le.mp (G.values _ (qa m le_rfl))).1
      have vO := (abs_le.mp G.ones).2
      simp only [Nat.cast_zero, zero_mul, sub_zero] at v0 vA vP
      rw [hlast] at vP
      have c0 := P.curve_le_at 0 h00 hJp
      have cP := P.curve_le_at (-P₀) h00 hJp
      have cA := hJl 0 (by simp)
      simp only [Nat.cast_zero, zero_mul, sub_zero] at cA
      have hp := hpack P₀ le_rfl
      obtain ⟨t, ht, hhigh⟩ := G.frame.high (A := A) (r := r) (ε' := 5*σ) (B := B) (τ := τ) (k := k)
        (m := m) hnode H hr (by positivity) hA hk1 k.2.2 hB (by
          have : A*(δ/2) ≤ A*(w n*((k:ℕ)-1)) := by
            refine mul_le_mul_of_nonneg_left ?_ hA.le
            linarith
          linarith) (by
          rw [hlast]
          have e1 : w n*(blocks (w n) J*J) = node (w n) J (blocks (w n) J) := by unfold node; ring
          have e2 := G.frame.short
          have e3 : P₀*(1 - node (w n) J (blocks (w n) J)) ≤ σ := by
            calc _ ≤ B*(2*(w n*J)) := by
                  refine mul_le_mul (by simp only [B]; linarith) e2 (by linarith) (by linarith)
              _ ≤ σ := by linarith
          rw [e1]
          linarith) near
      refine ⟨t, ht, ?_⟩
      have l2 := (abs_le.mp (G.values _ (qa t ht))).2
      simp only at l2
      change _ ≤ curveAt (sl f c) (ext f) (A-t*r) 0 J - _ + _
      linarith
    have L0 := histLoss_nonneg f (X ω) (cutBins c')
    have res := pin (m := m) (j := j (k*w n)) (a := a) (u := u) (v := v) (p := fun t => A-t*r)
      (z := k*w n) (S := n*w n*score (X ω) (cutBins c') + ref)
      (D := n*w n*histLoss f (X ω) (cutBins c')) (E₁ := 6*σ) (E₂ := 11*σ) (e := e) η0
      (by linarith)
      (fun t ht => by have := low t ht 0 (by norm_num) (qa t ht); simpa using this)
      (fun t ht => low t ht η (by rw [abs_of_pos η0]; linarith) (qu t ht))
      (fun t ht => by
        have := low t ht (-η) (by rw [abs_neg, abs_of_pos η0]; linarith) (qv t ht)
        rwa [neg_sq] at this)
      high
      (fun t ht => by
        have t1 := htilt (A-t*r) (by have : 0 ≤ (t:ℝ)*r := by positivity
                                     linarith)
        have t2 := hJl t (Finset.mem_range.mpr (by omega))
        have t3 := P.curve_le_at (A-t*r) hη' hJp
        have t4 := P.curve_le_at (A-t*r) hη'' hJp
        have t5 : min (e/2) (e/(4*K))*η ≤ e/2*η := by gcongr; exact min_le_left _ _
        simp only [a, u, v]
        linarith)
      (by linarith) (by positivity) (by positivity)
      (by have := hL k hk
          calc 4*η*(n*w n*histLoss f (X ω) (cutBins c')) ≤ 4*η*K := by gcongr
            _ ≤ e := η3)
      (hj _) (hjmax _)
    have e3 : n*w n*gapOf f (X ω) (cutBins c') + n*w n*(∫ x in (0:ℝ)..1, f x^2) - ref - γ k =
        n*w n*histLoss f (X ω) (cutBins c') - (n*w n*score (X ω) (cutBins c') + ref) -
        ((u (j (k*w n)) - a (j (k*w n)))/η - (a (j (k*w n)) - (A-(j (k*w n))*r)*(k*w n))) := by
      simp only [γ, gapOf]; ring
    rw [e3]; exact res
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [(pull S₁).trans hK]

end OracleCount.CountCurve
