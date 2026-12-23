module

public import H1Counts.Cross

/-! One good block: knots in both buffers, small energy between them, and
crossings of the fitted curve in bins that stay in [A,B]. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {T p d lo hi A B η β a H L ρ γ V κ ε u v : ℝ}
  {P : Bins}

/-- Path conditions around one block. -/
structure Buff (Z : ℝ → ℝ) (T H L d γ p : ℝ) : Prop where
  outer : ∀ t, t ∈ Icc (p-4*L) p ∨ t ∈ Icc (p+2*d) (p+2*d+4*L) → |Z t - Z p| ≤ γ/2
  env : ∀ z ∈ Icc (p-4*L) (p+2*d+4*L), ∀ t ∈ Icc (0:ℝ) T, |Z t - Z p| ≤ H + |t-z|

/-- Scaled loss of the competitor plus the tolerance. -/
def H1Counts.budget (lo hi L d ρ γ V κ : ℝ) : ℝ :=
  (ρ^2+(2*d/lo)^2)*V + 32*(4*L/lo)*γ^2/ρ^2 + 4*γ^2/(2*d/hi) + κ

open H1Counts (Near budget)

structure Par (a lo hi H L d ρ γ V κ η : ℝ) : Prop where
  wide : Wide a hi (H+1) L
  hd : 0 < d
  hd1 : d ≤ 1
  hρ : 0 < ρ
  hρ1 : ρ*hi ≤ 2*L
  hγ : 0 < γ
  hγ1 : γ ≤ 1
  hη : 0 < η
  hκ : κ ≤ 1
  energy : budget lo hi L d ρ γ V κ/lo ≤ η^2
  drift : budget lo hi L d ρ γ V κ/lo*(4*L+1) ≤ (η*√d/2)^2
  level : γ ≤ η*√d/2

theorem H1Counts.Near.block {D : Set ℝ} (h : Near f X P ε) (hD : Dens f g) (s : Spot f lo hi A B)
    (q : Par a lo hi H L d ρ γ V κ η) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hX : Reg f X)
    (hm : 1 ≤ (n:ℝ)*(d/T)) (htol : (n:ℝ)*ε ≤ κ) (hj : 1/T ≤ γ/2)
    (hu : A ≤ u) (huv : u ≤ v) (hv : v ≤ B)
    (hin : ∀ e ∈ P, ∀ x ∈ Icc u v, x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B)
    (hq : T*prim f u ≤ p-4*L) (hq' : p+2*d+4*L ≤ T*prim f v)
    (hs : ∀ l r, A ≤ l → l < r → r ≤ B →
      (T*prim f l ≤ p-4*L ∧ p-2*L ≤ T*prim f r) ∨
        (T*prim f l ≤ p+2*d+2*L ∧ p+2*d+4*L ≤ T*prim f r) → NearSlope g a l r)
    (hV : ∀ l r, A ≤ l → l ≤ r → r ≤ B → p-4*L ≤ T*prim f l → T*prim f r ≤ p+2*d+4*L →
      T*(∫ x in l..r, g x ^ 2) ≤ V)
    (hb : Buff (batchZ n T (times f X)) T H L d γ p)
    (hg : GoodOff η β (1/√((n:ℝ)*(d/T))) D (windowJumps (p/T) (d/T) (times f X))) :
    ∃ S : Finset ℝ, β*T*√d ≤ (S.card:ℝ) ∧
      ∀ x ∈ S, T*prim f x ∈ Ioc p (p+d) ∧ (T*prim f x - p)/d ∉ D ∧
        ∃ e ∈ P, A ≤ e.1 ∧ e.2 ≤ B ∧ (n:ℝ)*binLossOf f X e.1 e.2 ≤ lo*η^2 ∧
          x ∈ Ico e.1 e.2 ∧ RobustCrossing X e.1 e.2 (β/n) x := by
  have hd := q.hd
  have hL := q.wide.one
  have hlo := s.pos
  have hhi := s.hi_pos
  have hγ := q.hγ
  have hη := q.hη
  let c := batchZ n T (times f X) p
  have hmo {x y : ℝ} (hxy : x ≤ y) : T*prim f x ≤ T*prim f y :=
    mul_le_mul_of_nonneg_left (hD.mono hxy) hT.le
  have hclose (x) (hx : x ∈ Icc A B) :
      |discr f X T x - c| ≤ γ/2 + |batchZ n T (times f X) (T*prim f x) - c| := by
    have h1 := (hD.discr_close hT hn hX (s.fpos hx)).trans hj
    have := abs_sub_le (discr f X T x) (batchZ n T (times f X) (T*prim f x)) c
    linarith
  have hrange (x) (hx : x ∈ Icc A B) : T*prim f x ∈ Icc (0:ℝ) T := by
    have h1 := hmo (s.left.trans hx.1)
    have h2 := hmo (hx.2.trans s.right)
    rw [prim_zero, mul_zero] at h1
    rw [hD.prim_one, mul_one] at h2
    exact ⟨h1, h2⟩
  have henv (z) (hz : z ∈ Icc (p-4*L) (p+2*d+4*L)) (x) (hx : x ∈ Icc A B) :
      |discr f X T x - c| ≤ (H+1) + |T*prim f x - z| := by
    have := hclose x hx
    have := hb.env z hz _ (hrange x hx)
    linarith [q.hγ1]
  have h1tol := htol.trans q.hκ
  obtain ⟨k₁, hk₁, kk₁, t₁⟩ := h.force (q := p-4*L) hD s q.wide hT hn h1tol hu huv hv hin
    hq (by linarith) (fun l r h1 h2 h3 h4 h5 => hs l r h1 h2 h3 (.inl ⟨h4, by linarith⟩))
    (henv (p-4*L+L) ⟨by linarith, by linarith⟩)
  obtain ⟨k₂, hk₂, kk₂, t₂⟩ := h.force (q := p+2*d+2*L) hD s q.wide hT hn h1tol hu huv hv hin
    (by linarith) (by linarith)
    (fun l r h1 h2 h3 h4 h5 => hs l r h1 h2 h3 (.inr ⟨h4, by linarith⟩))
    (henv (p+2*d+2*L+L) ⟨by linarith, by linarith⟩)
  obtain ⟨x₁, hx₁, e₁⟩ := time_onto (T := T) (t := p) hD.cont huv ⟨by linarith, by linarith⟩
  obtain ⟨x₂, hx₂, e₂⟩ := time_onto (T := T) (t := p+2*d) hD.cont huv ⟨by linarith, by linarith⟩
  have hlt {x y : ℝ} (hxy : T*prim f x < T*prim f y) : x < y :=
    lt_of_not_ge fun hle => hxy.not_ge (hmo hle)
  have o1 : k₁ < x₁ := hlt (by rw [e₁]; linarith [t₁.2])
  have o2 : x₁ < x₂ := hlt (by rw [e₁, e₂]; linarith)
  have o3 : x₂ < k₂ := hlt (by rw [e₂]; linarith [t₂.1])
  have m1 := s.time hD.cont hT.le hk₁.1.le o1.le (hx₁.2.trans hv)
  have m2 := s.time hD.cont hT.le (hu.trans hx₁.1) o2.le (hx₂.2.trans hv)
  have m3 := s.time hD.cont hT.le (hu.trans hx₂.1) o3.le hk₂.2.le
  rw [e₁] at m1; rw [e₁, e₂] at m2; rw [e₂] at m3
  have hflat (x) (hx : x ∈ Icc k₁ x₁ ∪ Icc x₂ k₂) : |discr f X T x - c| ≤ γ := by
    have hAB : x ∈ Icc A B := hx.elim (fun hx => ⟨hk₁.1.le.trans hx.1, hx.2.trans (hx₁.2.trans hv)⟩)
      (fun hx => ⟨(hu.trans hx₂.1).trans hx.1, hx.2.trans hk₂.2.le⟩)
    have h2 := hb.outer (T*prim f x) (hx.imp
      (fun hx => ⟨by linarith [hmo hx.1, t₁.1], by linarith [hmo hx.2]⟩)
      (fun hx => ⟨by linarith [hmo hx.1], by linarith [hmo hx.2, t₂.2]⟩))
    linarith [hclose x hAB]
  obtain ⟨C, hC, hl⟩ := hD.competitor (X := X) (c := c) (γ := γ) (W := 4*L/lo) (m₀ := 2*d/hi)
    (m₁ := 2*d/lo) hT hn q.hρ (by positivity)
    (le_of_mul_le_mul_right (by linarith [q.hρ1, t₁.2] : ρ*hi ≤ T*(x₁-k₁)*hi) hhi)
    ((le_div_iff₀ hlo).mpr (by linarith [t₁.1]))
    (le_of_mul_le_mul_right (by linarith [q.hρ1, t₂.1] : ρ*hi ≤ T*(k₂-x₂)*hi) hhi)
    ((le_div_iff₀ hlo).mpr (by linarith [t₂.2]))
    ((div_le_iff₀ hhi).mpr (by linarith)) ((le_div_iff₀ hlo).mpr (by linarith)) hflat
  have hk : k₁ < k₂ := by linarith
  have hk0 : 0 ≤ k₁ := s.left.trans hk₁.1.le
  have hk1 : k₂ ≤ 1 := hk₂.2.le.trans s.right
  have hrep := mul_le_mul_of_nonneg_left (h.replace hk0 hk hk1 kk₁ kk₂ hC)
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hbud : (n:ℝ)*lossOf f X (insideBins P k₁ k₂) ≤ budget lo hi L d ρ γ V κ := by
    have h3 := mul_le_mul_of_nonneg_left (hV k₁ k₂ hk₁.1.le hk.le hk₂.2.le t₁.1.le (by linarith [t₂.2]))
      (by positivity : 0 ≤ ρ^2+(2*d/lo)^2)
    unfold budget; linarith
  let E := budget lo hi L d ρ γ V κ/lo
  have hen : HasEnergyOn (curve f X P T A B) (T*prim f k₁) (T*prim f k₂) E := by
    have h3 := s.curve_energy hD hT hn h.valid hk₁.1.le hk.le hk₂.2.le (X := X)
    rw [← h.valid.inside_lossOf hD.cont X hk0 hk hk1 kk₁ kk₂] at h3
    exact h3.mono le_rfl le_rfl (div_le_div_of_nonneg_right hbud hlo.le)
  have hE0 := hen.nonneg
  have hu' : HasEnergyOn (midCurve f X P T A B p d) 0 1 (η^2) :=
    ((hen.mono (p := p) (q := p+d) (by linarith [t₁.2]) (by linarith [t₂.1]) q.energy).rescale hd c)
  have ha' : ∀ t ∈ Icc (0:ℝ) 1, |midCurve f X P T A B p d t| ≤ η := by
    intro t ht
    have g1 : curve f X P T A B (T*prim f k₁) = discr f X T k₁ := by
      rw [s.curve_eq hD hT ⟨hk₁.1.le, hk₁.2.le⟩,
        h.valid.at_knot (fun i => (hX.mem i).1.le) ⟨hk0, hk.le.trans hk1⟩ kk₁]; rfl
    have g2 : T*prim f k₁ < p+d*t := by linarith [t₁.2, mul_nonneg hd.le ht.1]
    have g3 : d*t ≤ d := mul_le_of_le_one_right hd.le ht.2
    have g4 := hen.increment le_rfl g2 (by linarith [t₂.1])
    have g5 : (curve f X P T A B (p+d*t) - curve f X P T A B (T*prim f k₁))^2 ≤ (η*√d/2)^2 := by
      refine g4.trans (le_trans ?_ q.drift)
      exact mul_le_mul_of_nonneg_left (by linarith [t₁.1, q.hd1]) hE0
    have g6 := abs_le_of_sq_le_sq g5 (by positivity)
    have g7 := hflat k₁ (.inl ⟨le_rfl, o1.le⟩)
    rw [g1] at g6
    have g8 := abs_sub_le (curve f X P T A B (p+d*t)) (discr f X T k₁) c
    have g9 := q.level
    have hsd : 0 < √d := sqrt_pos.mpr hd
    rw [midCurve, abs_div, abs_of_pos hsd, div_le_iff₀ hsd]
    exact g8.trans (by linarith)
  obtain ⟨S, hS, hS'⟩ := hg.lift hD s hT hn hd hm hX h.valid (by linarith [hmo hu])
    (by linarith [hmo hv]) hu' ha'
  refine ⟨S, hS, fun x hx => ?_⟩
  obtain ⟨hAB, hw, hxD, e, he, hxe, hr⟩ := hS' x hx
  have hkx : k₁ < x := hlt (by linarith [t₁.2, hw.1])
  have hxk : x < k₂ := hlt (by linarith [t₂.1, hw.2])
  have he1 : k₁ ≤ e.1 := by
    by_contra! hc
    exact hxe.2.not_ge ((kk₁ e he hc).trans hkx.le)
  have he2 : e.2 ≤ k₂ := kk₂ e he (hxe.1.trans_lt hxk)
  refine ⟨hw, hxD, e, he, hk₁.1.le.trans he1, he2.trans hk₂.2.le, ?_, hxe, hr⟩
  have hin : e ∈ insideBins P k₁ k₂ := Finset.mem_filter.mpr ⟨he, he1, he2⟩
  have h5 : binLossOf f X e.1 e.2 ≤ lossOf f X (insideBins P k₁ k₂) :=
    Finset.single_le_sum (f := fun e : ℝ × ℝ => binLossOf f X e.1 e.2) (fun e he =>
      binLossOf_nonneg (h.valid.proper e (Finset.filter_subset _ _ he)).2.1.le) hin
  have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h7 := q.energy
  rw [div_le_iff₀ hlo] at h7
  linarith

/-- Parameters exist, with d, ρ, γ, κ chosen in this order. -/
theorem exists_par {a lo hi H L V η : ℝ} (hw : Wide a hi (H+1) L) (hlo : 0 < lo) (hL : hi ≤ L)
    (hη : 0 < η) (hV : 0 ≤ V) : ∃ d ρ γ κ, Par a lo hi H L d ρ γ V κ η ∧ 0 < κ := by
  have hL1 := hw.one
  have hhi : 0 < hi := zero_lt_one.trans_le hw.hi_one
  let k := lo*η^2/(4*(4*L+1))
  have hk : 0 < k := by positivity
  let e := k/4/((1+(2/lo)^2)*V+1)
  have he : 0 < e := by positivity
  let d := min 1 e
  have hd : 0 < d := lt_min one_pos he
  have hd1 : d ≤ 1 := min_le_left _ _
  let C := 32*(4*L/lo)/d^2 + 4/(2*d/hi)
  have hC : 0 < C := by positivity
  let γ := min (min 1 (η*√d/2)) (k*d/4/C)
  have hγ : 0 < γ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hγ1 : γ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  let κ := min 1 (k*d/4)
  have hκ : 0 < κ := by positivity
  have hb : budget lo hi L d d γ V κ ≤ k*d := by
    have h1 : (d^2+(2*d/lo)^2)*V ≤ k*d/4 := by
      have h2 : d*((1+(2/lo)^2)*V+1) ≤ k/4 := by
        have : d ≤ e := min_le_right _ _
        rwa [le_div_iff₀ (by positivity)] at this
      have h3 := mul_le_mul_of_nonneg_left h2 hd.le
      have h4 : (d^2+(2*d/lo)^2)*V = d*(d*((1+(2/lo)^2)*V)) := by ring
      rw [h4]
      nlinarith
    have h2 : 32*(4*L/lo)*γ^2/d^2 + 4*γ^2/(2*d/hi) ≤ k*d/4 := by
      have h3 : 32*(4*L/lo)*γ^2/d^2 + 4*γ^2/(2*d/hi) = C*γ^2 := by unfold C; ring
      have h4 : γ*C ≤ k*d/4 := by
        have : γ ≤ k*d/4/C := min_le_right _ _
        rwa [le_div_iff₀ hC] at this
      rw [h3]
      nlinarith [mul_le_mul_of_nonneg_left hγ1 (mul_pos hγ hC).le]
    have h3 : κ ≤ k*d/4 := min_le_right _ _
    have : 0 < k*d := by positivity
    unfold budget; linarith
  have hb2 : budget lo hi L d d γ V κ/lo ≤ η^2/(4*(4*L+1))*d := by
    rw [div_le_iff₀ hlo]; refine hb.trans_eq ?_; unfold k; ring
  refine ⟨d, d, γ, κ, ⟨hw, hd, hd1, hd, ?_, hγ, hγ1, hη, min_le_left _ _, ?_, ?_, ?_⟩, hκ⟩
  · nlinarith
  · refine hb2.trans ?_
    have : 1 ≤ 4*(4*L+1) := by linarith
    calc _ ≤ η^2/1*1 := by gcongr
      _ = _ := by ring
  · refine (mul_le_mul_of_nonneg_right hb2 (by linarith)).trans_eq ?_
    have := Real.sq_sqrt hd.le
    rw [div_pow, mul_pow, this]; field_simp; norm_num
  · exact (min_le_left _ _).trans (min_le_right _ _)

end OracleCount
