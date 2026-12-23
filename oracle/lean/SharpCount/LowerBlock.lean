module

public import SharpCount.LowerGain

/-! # One block

Either the block has many up-crossings, or a change between two knots near the block gains more
than κ/n, or a long bin covers one of the two buffers. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open H1Counts (budget)

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {T p d lo hi A B η β a H L ρ γ V κ u v : ℝ}
  {P : Bins}

/-- The crossings of a block. -/
def BlockUps (f : ℝ → ℝ) (X : Fin n → ℝ) (P : Bins) (T β d p : ℝ) : Prop :=
  ∃ S : Finset ℝ, β*T*√d ≤ (S.card:ℝ) ∧ ∀ x ∈ S, T*prim f x ∈ Ioc p (p+d) ∧
    ∃ e ∈ P, x ∈ Ico e.1 e.2 ∧ RobustCrossing X e.1 e.2 (β/n) x

/-- With knots in both buffers a block has many crossings, or a change between these knots gains
more than κ/n. The proof is that of `Near.block`. -/
theorem block_of_knots {D : Set ℝ} (hP : FreePartition P) (hD : Dens f g) (s : Spot f lo hi A B)
    (q : Par a lo hi H L d ρ γ V κ η) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hX : Reg f X)
    (hm : 1 ≤ (n:ℝ)*(d/T)) (hj : 1/T ≤ γ/2)
    (hu : A ≤ u) (huv : u ≤ v) (hv : v ≤ B)
    (hq : T*prim f u ≤ p-4*L) (hq' : p+2*d+4*L ≤ T*prim f v)
    (hV : ∀ l r, A ≤ l → l ≤ r → r ≤ B → p-4*L ≤ T*prim f l → T*prim f r ≤ p+2*d+4*L →
      T*(∫ x in l..r, g x ^ 2) ≤ V)
    (hb : Buff (batchZ n T (times f X)) T H L d γ p)
    (hg : GoodOff η β (1/√((n:ℝ)*(d/T))) D (windowJumps (p/T) (d/T) (times f X)))
    {k₁ k₂ : ℝ} (hk₁ : k₁ ∈ Ioo A B) (hk₂ : k₂ ∈ Ioo A B) (kk₁ : OracleCount.IsKnot P k₁)
    (kk₂ : OracleCount.IsKnot P k₂) (t₁ : T*prim f k₁ ∈ Ioo (p-4*L) (p-4*L+2*L))
    (t₂ : T*prim f k₂ ∈ Ioo (p+2*d+2*L) (p+2*d+2*L+2*L)) :
    BlockUps f X P T β d p ∨ ∃ C, Patch (fun _ => True) k₁ k₂ C ∧
      κ < n*(lossOf f X (insideBins P k₁ k₂) - lossOf f X C) := by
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
  by_cases hrep : (n:ℝ)*(lossOf f X (insideBins P k₁ k₂) - lossOf f X C) ≤ κ
  swap
  · exact Or.inr ⟨C, hC, not_le.mp hrep⟩
  refine Or.inl ?_
  have hbud : (n:ℝ)*lossOf f X (insideBins P k₁ k₂) ≤ budget lo hi L d ρ γ V κ := by
    have h3 := mul_le_mul_of_nonneg_left
      (hV k₁ k₂ hk₁.1.le hk.le hk₂.2.le t₁.1.le (by linarith [t₂.2]))
      (by positivity : 0 ≤ ρ^2+(2*d/lo)^2)
    unfold budget; linarith
  let E := budget lo hi L d ρ γ V κ/lo
  have hen : HasEnergyOn (curve f X P T A B) (T*prim f k₁) (T*prim f k₂) E := by
    have h3 := s.curve_energy hD hT hn hP hk₁.1.le hk.le hk₂.2.le (X := X)
    rw [← hP.inside_lossOf hD.cont X hk0 hk hk1 kk₁ kk₂] at h3
    exact h3.mono le_rfl le_rfl (div_le_div_of_nonneg_right hbud hlo.le)
  have hE0 := hen.nonneg
  have hu' : HasEnergyOn (midCurve f X P T A B p d) 0 1 (η^2) :=
    ((hen.mono (p := p) (q := p+d) (by linarith [t₁.2]) (by linarith [t₂.1]) q.energy).rescale hd c)
  have ha' : ∀ t ∈ Icc (0:ℝ) 1, |midCurve f X P T A B p d t| ≤ η := by
    intro t ht
    have g1 : curve f X P T A B (T*prim f k₁) = discr f X T k₁ := by
      rw [s.curve_eq hD hT ⟨hk₁.1.le, hk₁.2.le⟩,
        hP.at_knot (fun i => (hX.mem i).1.le) ⟨hk0, hk.le.trans hk1⟩ kk₁]; rfl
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
  obtain ⟨S, hS, hS'⟩ := hg.lift hD s hT hn hd hm hX hP (by linarith [hmo hu])
    (by linarith [hmo hv]) hu' ha'
  refine ⟨S, hS, fun x hx => ?_⟩
  obtain ⟨hAB, hw, hxD, e, he, hxe, hr⟩ := hS' x hx
  have hkx : k₁ < x := hlt (by linarith [t₁.2, hw.1])
  have hxk : x < k₂ := hlt (by linarith [t₂.1, hw.2])
  have he1 : k₁ ≤ e.1 := by
    by_contra! hc
    exact hxe.2.not_ge ((kk₁ e he hc).trans hkx.le)
  have he2 : e.2 ≤ k₂ := kk₂ e he (hxe.1.trans_lt hxk)
  exact ⟨hw, e, he, hxe, hr⟩

end OracleCount.SharpCount
