module

public import GridH1.GridForce
public import GridH1.GridCompete

/-! # The fitted curve of a grid minimizer on one block

On a good block the minimizer has knots in both buffers. Between them its loss is at most the loss
of `grid_compete`, so the fitted curve has small energy and small height on the block. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open H1Counts (budget)
open SharpRisk
variable {f g : ℝ → ℝ} {n G : ℕ} {X : Fin n → ℝ} {P : Bins}
  {T p d lo hi A B η a H L ρ γ V κ u v c : ℝ}

/-- The grid points next to x. -/
theorem round_pair (hG : 0 < G) {x : ℝ} (hx : 0 ≤ x) :
    ((⌊x*G⌋₊:ℕ):ℝ)/G ≤ x ∧ x ≤ ((⌊x*G⌋₊:ℕ):ℝ)/G+1/G ∧
      x ≤ ((⌈x*G⌉₊:ℕ):ℝ)/G ∧ ((⌈x*G⌉₊:ℕ):ℝ)/G ≤ x+1/G := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h0 := mul_nonneg hx hG'.le
  refine ⟨(div_le_iff₀ hG').mpr (Nat.floor_le h0), ?_, (le_div_iff₀ hG').mpr (Nat.le_ceil _), ?_⟩
  · rw [← add_div, le_div_iff₀ hG']; exact (Nat.lt_floor_add_one _).le
  · rw [div_le_iff₀ hG', add_mul, one_div_mul_cancel hG'.ne']
    exact (Nat.ceil_lt_add_one h0).le

/-- The numbers behind the competitor. -/
private theorem budget_grid (q : Par a lo hi H L d ρ γ V κ η) (hlo : 0 < lo) (hhi : 0 < hi)
    (hκ : 0 ≤ κ) (hV : 0 ≤ V) {r I : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ ρ/4) (hI : I ≤ V/2) :
    ((2*(ρ/2))^2+(2*d/lo+2*r)^2)*I + 64*(4*L/lo)*(γ/4)^2/(ρ/2)^2 + 4*(γ/4)^2/(2*d/hi) ≤
      budget lo hi L d ρ γ V κ := by
  have hd := q.hd
  have hρ := q.hρ
  have hL := q.wide.one
  have h1 : (2*(ρ/2))^2+(2*d/lo+2*r)^2 ≤ 2*(ρ^2+(2*d/lo)^2) := by
    have h2 : (2*d/lo+2*r)^2 ≤ (2*d/lo+ρ/2)^2 := by gcongr; linarith
    nlinarith [sq_nonneg (2*d/lo-ρ/2)]
  have h3 : ((2*(ρ/2))^2+(2*d/lo+2*r)^2)*I ≤ (ρ^2+(2*d/lo)^2)*V := by
    calc _ ≤ ((2*(ρ/2))^2+(2*d/lo+2*r)^2)*(V/2) := by gcongr
      _ ≤ 2*(ρ^2+(2*d/lo)^2)*(V/2) := by gcongr
      _ = _ := by ring
  have h4 : 64*(4*L/lo)*(γ/4)^2/(ρ/2)^2 ≤ 32*(4*L/lo)*γ^2/ρ^2 := by
    have e : 64*(4*L/lo)*(γ/4)^2/(ρ/2)^2 = 16*((4*L/lo)*γ^2/ρ^2) := by field_simp; ring
    have e' : 32*(4*L/lo)*γ^2/ρ^2 = 32*((4*L/lo)*γ^2/ρ^2) := by ring
    have : 0 ≤ (4*L/lo)*γ^2/ρ^2 := by positivity
    rw [e, e']; linarith
  have h5 : 4*(γ/4)^2/(2*d/hi) ≤ 4*γ^2/(2*d/hi) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg γ]
  unfold budget
  linarith

theorem grid_block (h : GridFit f X G P) (hD : Dens f g) (s : Spot f lo hi A B)
    (q : Par a lo hi H L d ρ γ V κ η) (w : Wide a hi (H+2) (L/2)) (hL2 : 2 ≤ L)
    (hκ : 0 ≤ κ) (hV0 : 0 ≤ V) (hG : 0 < G) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hX : Reg f X)
    (hj : 1/T ≤ γ/8) (hGT : hi*(T/G) ≤ 1) (hGρ : T/G ≤ ρ/4)
    (hu : A ≤ u) (huv : u ≤ v) (hv : v ≤ B)
    (hin : ∀ e ∈ P, ∀ x ∈ Icc u v, x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B)
    (hq : T*prim f u ≤ p-4*L) (hq' : p+2*d+4*L ≤ T*prim f v)
    (hs : ∀ l r, A ≤ l → l < r → r ≤ B →
      (T*prim f l ≤ p-4*L ∧ p-2*L ≤ T*prim f r) ∨
        (T*prim f l ≤ p+2*d+2*L ∧ p+2*d+4*L ≤ T*prim f r) → NearSlope g a l r)
    (hV : ∀ l r, A ≤ l → l ≤ r → r ≤ B → p-4*L ≤ T*prim f l → T*prim f r ≤ p+2*d+4*L →
      T*(∫ x in l..r, g x ^ 2) ≤ V/2)
    (hb : Buff (batchZ n T (times f X)) T H L d (γ/4) p) :
    (∀ x, T*prim f x ∈ Ioc p (p+d) → ∀ e ∈ P, x ∈ Ico e.1 e.2 →
      A ≤ e.1 ∧ e.2 ≤ B ∧ (n:ℝ)*binLossOf f X e.1 e.2 ≤ lo*η^2) ∧
    HasEnergyOn (midCurve f X P T A B p d) 0 1 (η^2) ∧
      ∀ t ∈ Icc (0:ℝ) 1, |midCurve f X P T A B p d t| ≤ η := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hL := q.wide.one
  have hlo := s.pos
  have hhi := s.hi_pos
  have hd := q.hd
  have hd1 := q.hd1
  have hγ := q.hγ
  have hη := q.hη
  let c := batchZ n T (times f X) p
  have hmo {x y : ℝ} (hxy : x ≤ y) : T*prim f x ≤ T*prim f y :=
    mul_le_mul_of_nonneg_left (hD.mono hxy) hT.le
  have hclose (x) (hx : x ∈ Icc A B) :
      |discr f X T x - c| ≤ γ/8 + |batchZ n T (times f X) (T*prim f x) - c| := by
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
  have hw : Wide a hi (H+1+1) (L/2) := by rwa [show H+1+1 = H+2 by ring]
  obtain ⟨b₁, hb₁, hk₁, kk₁, t₁⟩ := fit_force (q := p-4*L) h hD s hw hL2 hG hT hGT hu huv hv hin
    hq (by linarith) (fun l r h1 h2 h3 h4 h5 => hs l r h1 h2 h3 (.inl ⟨h4, by linarith⟩))
    (henv (p-4*L+L) ⟨by linarith, by linarith⟩)
  obtain ⟨b₂, hb₂, hk₂, kk₂, t₂⟩ := fit_force (q := p+2*d+2*L) h hD s hw hL2 hG hT hGT hu huv hv
    hin (by linarith) (by linarith)
    (fun l r h1 h2 h3 h4 h5 => hs l r h1 h2 h3 (.inr ⟨h4, by linarith⟩))
    (henv (p+2*d+2*L+L) ⟨by linarith, by linarith⟩)
  obtain ⟨x₁, hx₁, e₁⟩ := time_onto (T := T) (t := p) hD.cont huv ⟨by linarith, by linarith⟩
  obtain ⟨x₂, hx₂, e₂⟩ := time_onto (T := T) (t := p+2*d) hD.cont huv ⟨by linarith, by linarith⟩
  have hlt {x y : ℝ} (hxy : T*prim f x < T*prim f y) : x < y :=
    lt_of_not_ge fun hle => hxy.not_ge (hmo hle)
  set k₁ : ℝ := (b₁:ℝ)/G with hk₁d
  set k₂ : ℝ := (b₂:ℝ)/G with hk₂d
  have o1 : k₁ < x₁ := hlt (by rw [e₁]; linarith [t₁.2])
  have o2 : x₁ < x₂ := hlt (by rw [e₁, e₂]; linarith)
  have o3 : x₂ < k₂ := hlt (by rw [e₂]; linarith [t₂.1])
  have hx₁0 : 0 ≤ x₁ := s.left.trans (hu.trans hx₁.1)
  have hx₂0 : 0 ≤ x₂ := hx₁0.trans o2.le
  -- grid points around x₁ and x₂
  obtain ⟨r1, r2, -, -⟩ := round_pair hG hx₁0
  obtain ⟨-, -, r3, r4⟩ := round_pair hG hx₂0
  set y₁ : ℝ := ((⌊x₁*G⌋₊:ℕ):ℝ)/G with hy₁d
  set y₂ : ℝ := ((⌈x₂*G⌉₊:ℕ):ℝ)/G with hy₂d
  have o4 : k₁ ≤ y₁ := by
    refine div_le_div_of_nonneg_right ?_ hG'.le
    exact_mod_cast Nat.le_floor (by rw [hk₁d, div_lt_iff₀ hG'] at o1; exact o1.le)
  have o5 : y₂ ≤ k₂ := by
    refine div_le_div_of_nonneg_right ?_ hG'.le
    exact_mod_cast Nat.ceil_le.mpr (by rw [hk₂d, lt_div_iff₀ hG'] at o3; exact o3.le)
  have hstep {x y : ℝ} (hx : A ≤ x) (hxy : x ≤ y) (hy : y ≤ B) (hyx : y ≤ x+1/G) :
      T*prim f y - T*prim f x ≤ 1 := by
    refine (s.time hD.cont hT.le hx hxy hy).2.trans (le_trans ?_ hGT)
    calc hi*(T*(y-x)) ≤ hi*(T*(1/G)) := by gcongr; linarith
      _ = _ := by ring
  have s1 := hstep (hk₁.1.le.trans o4) r1 (hx₁.2.trans hv) r2
  have s2 := hstep (hu.trans hx₂.1) r3 (o5.trans hk₂.2.le) r4
  rw [e₁] at s1; rw [e₂] at s2
  have g1 := hmo r1; rw [e₁] at g1
  have g2 := hmo r3; rw [e₂] at g2
  have m1 := s.time hD.cont hT.le hk₁.1.le o4 (r1.trans (hx₁.2.trans hv))
  have m2 := s.time hD.cont hT.le (hu.trans hx₁.1) o2.le (hx₂.2.trans hv)
  have m3 := s.time hD.cont hT.le (hu.trans (hx₂.1.trans r3)) o5 hk₂.2.le
  rw [e₁, e₂] at m2
  have hflat (x) (hx : x ∈ Icc k₁ y₁ ∪ Icc y₂ k₂) : |discr f X T x - c| ≤ γ/4 := by
    have hAB : x ∈ Icc A B := hx.elim
      (fun hx => ⟨hk₁.1.le.trans hx.1, hx.2.trans (r1.trans (hx₁.2.trans hv))⟩)
      (fun hx => ⟨(hu.trans (hx₂.1.trans r3)).trans hx.1, hx.2.trans hk₂.2.le⟩)
    have h2 := hb.outer (T*prim f x) (hx.imp
      (fun hx => ⟨by linarith [hmo hx.1, t₁.1], by linarith [hmo hx.2]⟩)
      (fun hx => ⟨by linarith [hmo hx.1], by linarith [hmo hx.2, t₂.2]⟩))
    linarith [hclose x hAB]
  have hρ := q.hρ
  have hwid : 2*d/lo+2*(T/G) ≥ T*(y₂-y₁) := by
    have h1 : T*(x₂-x₁) ≤ 2*d/lo := (le_div_iff₀ hlo).mpr (by linarith)
    have h2 : T*(y₂-y₁) ≤ T*(x₂-x₁+2*(1/G)) := by gcongr; linarith
    have h3 : T*(x₂-x₁+2*(1/G)) = T*(x₂-x₁)+2*(T/G) := by ring
    linarith
  have hk : k₁ < k₂ := by linarith
  obtain ⟨C, hC, hl⟩ := grid_compete (X := X) (c := c) (γ := γ/4) (W := 4*L/lo) (m₀ := 2*d/hi)
    (m₁ := 2*d/lo+2*(T/G)) (ρ := ρ/2) hD hT hn hG (half_pos hρ)
    (by rw [div_le_iff₀ hG'] at hGρ; linarith) (k₁ := b₁) (k₂ := b₂) (x₁ := ⌊x₁*G⌋₊)
    (x₂ := ⌈x₂*G⌉₊) (by positivity) hb₂
    (le_of_mul_le_mul_right (by linarith [q.hρ1, t₁.2] : ρ/2*hi ≤ T*(y₁-k₁)*hi) hhi)
    ((le_div_iff₀ hlo).mpr (by linarith [t₁.1]))
    (le_of_mul_le_mul_right (by linarith [q.hρ1, t₂.1] : ρ/2*hi ≤ T*(k₂-y₂)*hi) hhi)
    ((le_div_iff₀ hlo).mpr (by linarith [t₂.2]))
    ((div_le_iff₀ hhi).mpr (by
      have : hi*(T*(x₂-x₁)) ≤ hi*(T*(y₂-y₁)) := by gcongr
      change 2*d ≤ T*(y₂-y₁)*hi; linarith)) hwid hflat
  have hk0 : 0 ≤ k₁ := s.left.trans hk₁.1.le
  have hk1 : k₂ ≤ 1 := hk₂.2.le.trans s.right
  have hrep := mul_le_mul_of_nonneg_left (fit_replace h hD.cont hk0 hk hk1 kk₁ kk₂ hC)
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hbud : (n:ℝ)*lossOf f X (insideBins P k₁ k₂) ≤ budget lo hi L d ρ γ V κ :=
    (hrep.trans hl).trans (budget_grid q hlo hhi hκ hV0 (by positivity) hGρ
      (hV k₁ k₂ hk₁.1.le hk.le hk₂.2.le t₁.1.le (by linarith [t₂.2])))
  let E := budget lo hi L d ρ γ V κ/lo
  have hen : HasEnergyOn (curve f X P T A B) (T*prim f k₁) (T*prim f k₂) E := by
    have h3 := s.curve_energy hD hT hn h.1 hk₁.1.le hk.le hk₂.2.le (X := X)
    rw [← h.1.inside_lossOf hD.cont X hk0 hk hk1 kk₁ kk₂] at h3
    exact h3.mono le_rfl le_rfl (div_le_div_of_nonneg_right hbud hlo.le)
  have hE0 := hen.nonneg
  refine ⟨?_, ?_⟩
  · intro x hw e he hxe
    have hkx : k₁ < x := hlt (by linarith [t₁.2, hw.1])
    have hxk : x < k₂ := hlt (by linarith [t₂.1, hw.2])
    have he1 : k₁ ≤ e.1 := by
      by_contra! hc
      exact hxe.2.not_ge ((kk₁ e he hc).trans hkx.le)
    have he2 : e.2 ≤ k₂ := kk₂ e he (hxe.1.trans_lt hxk)
    refine ⟨hk₁.1.le.trans he1, he2.trans hk₂.2.le, ?_⟩
    have hin : e ∈ insideBins P k₁ k₂ := Finset.mem_filter.mpr ⟨he, he1, he2⟩
    have h5 : binLossOf f X e.1 e.2 ≤ lossOf f X (insideBins P k₁ k₂) :=
      Finset.single_le_sum (f := fun e : ℝ × ℝ => binLossOf f X e.1 e.2) (fun e he =>
        binLossOf_nonneg (h.1.proper e (Finset.filter_subset _ _ he)).2.1.le) hin
    have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have h7 := q.energy
    rw [div_le_iff₀ hlo] at h7
    linarith
  refine ⟨(hen.mono (p := p) (q := p+d) (by linarith [t₁.2]) (by linarith [t₂.1])
    q.energy).rescale hd c, fun t ht => ?_⟩
  have g1 : curve f X P T A B (T*prim f k₁) = discr f X T k₁ := by
    rw [s.curve_eq hD hT ⟨hk₁.1.le, hk₁.2.le⟩,
      h.1.at_knot (fun i => (hX.mem i).1.le) ⟨hk0, hk.le.trans hk1⟩ kk₁]; rfl
  have g2 : T*prim f k₁ < p+d*t := by linarith [t₁.2, mul_nonneg hd.le ht.1]
  have g3 : d*t ≤ d := mul_le_of_le_one_right hd.le ht.2
  have g4 := hen.increment le_rfl g2 (by linarith [t₂.1])
  have g5 : (curve f X P T A B (p+d*t) - curve f X P T A B (T*prim f k₁))^2 ≤ (η*√d/2)^2 := by
    refine g4.trans (le_trans ?_ q.drift)
    exact mul_le_mul_of_nonneg_left (by linarith [t₁.1, q.hd1]) hE0
  have g6 := abs_le_of_sq_le_sq g5 (by positivity)
  have g7 := hflat k₁ (.inl ⟨le_rfl, o4⟩)
  rw [g1] at g6
  have g8 := abs_sub_le (curve f X P T A B (p+d*t)) (discr f X T k₁) c
  have g9 := q.level
  have hsd : 0 < √d := sqrt_pos.mpr hd
  rw [midCurve, abs_div, abs_of_pos hsd, div_le_iff₀ hsd]
  exact g8.trans (by linarith)

end OracleCount.GridH1
