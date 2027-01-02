module
public import Penalised.FastShapeSpacing
public import Penalised.FastShapeInterface
public import Penalised.FastScanObserved
import Mathlib.Tactic

/-! Anchors for a mark straddling either end of a physical tile, or for
an ordinary cut inside it. Coordinates used in the motion scan are
measured from y in units of h. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeAnchor
open Set Real Filter Topology

variable {n : ℕ} {X : Fin n → ℝ} {D : Bins} {f : ℝ → ℝ}
  {A B y h ρ η t u L τ p q P a ε : ℝ}

structure Regular (A B τ ρ η : ℝ) : Prop where
  left : -3*ρ ≤ A
  right : B ≤ 3*ρ
  before : A+ρ/2 ≤ 0
  after : τ+ρ/2 ≤ B
  span : |B-A-2*ρ| ≤ 3*η

theorem Regular.coefficient (hg : Regular A B τ ρ η) (ha : 0 ≤ a) :
    |a*(B-A)-2*a*ρ| ≤ 3*a*η := by
  rw [show a*(B-A)-2*a*ρ = a*(B-A-2*ρ) by ring,abs_mul,abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left hg.span ha).trans_eq (by ring)

theorem Regular.cell {o T d : ℝ} (hg : Regular A B τ ρ η)
    (h₁ : 0 ≤ o) (h₂ : o+T+d ≤ τ) : A+ρ/2 ≤ o ∧ o+T+d+ρ/2 ≤ B :=
  ⟨hg.before.trans h₁,(add_le_add_left h₂ _).trans hg.after⟩

theorem regular (hη : 0 < η) (hη' : 10*η ≤ ρ) (hτ : 10*τ ≤ ρ)
    (ht : t ≤ τ) (hu : 0 ≤ u) (h₁ : t ≤ u) (h₂ : u-t ≤ η)
    (hl : |t-A-ρ| < η) (hr : |B-u-ρ| < η) : Regular A B τ ρ η := by
  obtain ⟨hl₁,hl₂⟩ := abs_lt.mp hl
  obtain ⟨hr₁,hr₂⟩ := abs_lt.mp hr
  constructor
  · linarith
  · linarith
  · linarith
  · linarith
  rw [abs_le]
  constructor <;> linarith

theorem physical (fit : ShapeInterface.Spacing D (h/L^6) h ρ η p q P)
    (hh : 0 < h) (hη : 0 < η) (hη' : 10*η ≤ ρ) (hτ : 10*τ ≤ ρ)
    (hs : h/L^6 ≤ η*h)
    (hp : p ≤ y-(P+η)*h) (hq : y+τ*h+(P+η)*h ≤ q)
    (ht : t ≤ y+τ*h) (hu : y ≤ u) (h₁ : t ≤ u) (h₂ : u-t ≤ h/L^6)
    (hl : (A,t) ∈ D) (hl' : h/L^6 < t-A) (hr : (u,B) ∈ D) (hr' : h/L^6 < B-u) :
    Regular ((A-y)/h) ((B-y)/h) τ ρ η := by
  have h₀ : 0 ≤ h/L^6 := by positivity
  have he := h₂.trans hs
  have hx := fit A t hl hl' t (right_mem_Icc.mpr (by linarith))
    (by linarith) (by linarith [mul_pos hη hh])
  have hy := fit u B hr hr' u (left_mem_Icc.mpr (by linarith))
    (by linarith [mul_pos hη hh]) (by linarith)
  refine regular (t := (t-y)/h) (u := (u-y)/h) hη hη' hτ ((div_le_iff₀ hh).mpr ?_)
    (div_nonneg (sub_nonneg.mpr hu) hh.le) (by gcongr) ?_ ?_ ?_
  · linarith
  · rwa [← sub_div,sub_sub_sub_cancel_right,div_le_iff₀ hh]
  · rwa [← sub_div,sub_sub_sub_cancel_right]
  rwa [← sub_div,sub_sub_sub_cancel_right]

theorem Regular.scaled {o T m : ℝ}
    (hg : Regular ((A-y)/h) ((B-y)/h) τ ρ η)
    (hh : 0 < h) (hm : m ≤ ρ/2) (ho : 0 ≤ o) (ht : o+T+1/L^6 ≤ τ) :
    -3*ρ ≤ (A-y)/h ∧ (B-y)/h ≤ 3*ρ ∧
      y+h*((A-y)/h) = A ∧ y+h*((B-y)/h) = B ∧
      (A-y)/h+m ≤ o ∧ o+T+1/L^6+m ≤ (B-y)/h := by
  obtain ⟨hl,hr⟩ := hg.cell ho ht
  rw [mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hh.ne',add_sub_cancel,add_sub_cancel]
  exact ⟨hg.left,hg.right,rfl,rfl,by linarith,by linarith⟩

theorem tiny {ι : Type*} {a : Filter ι} {V H : ι → ℝ}
    (hl : Tendsto V a atTop) (hh : ∀ᶠ i in a, 0 < H i) (hη : 0 < η) :
    ∀ᶠ i in a, H i/V i^6 ≤ η*H i := by
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 6 ≠ 0)).comp hl
  filter_upwards [hh,ht.inv_tendsto_atTop.eventually (gt_mem_nhds hη)] with i hi h
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right h.le hi.le

end OracleCount.Penalised.Extreme.Fast.ShapeAnchor
