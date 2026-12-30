module
public import Patterns.WindowBridge
import Mathlib.Tactic

/-! # From a pathwise replacement to a probability of strict improvement

See oracle/notes/split-patterns.md, section 7.2. The interval to
modify may depend on the whole path. Round inwards and replace the
bridge there, leaving all exterior values unchanged.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open OracleCount.Penalised.Local
open scoped NNReal Topology

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern} {u : PTree T}
    {l r L c η ε g a s : ℝ} {w v : ℝ → ℝ} {n : ℕ}

local notation "I" => unitInterval
local notation "Bridge" => C(unitInterval, ℝ)

variable {A H δ b : ℝ}

def Patch (u : PTree T) (A H δ c a s : ℝ) (w v : ℝ → ℝ) : Prop :=
  (∀ x, x ≤ a ∨ a+s ≤ x → v x = w x) ∧
  ∀ x, |x-c| ≤ 5 → |v x - w c - tent (u.marks 0 1) A H ((x-a)/s)| ≤ δ

def Forces (S : ι → Pattern) (u : PTree T) (η A H ε δ g : ℝ) : Prop :=
  ∀ (L : ℝ) (n : ℕ), 12*((n:ℝ)+1) ≤ L → ∀ w, Flat ε (center n) w →
    ∃ a s : ℝ, a ≤ center n ∧ center n ≤ a+s ∧ η ≤ s ∧ s ≤ 1 ∧
    ∀ v, Patch u A H δ (center n) a s w v → v ∈ saves S u n L g

private def template (u : PTree T) (A H d x : ℝ) :=
  tent (u.marks 0 1) A H x / √d

private theorem template_pos (u : PTree T) (A H d : ℝ) (he : 0 < ε) :
    0 < bridges.real (closeBridge (template u A H d) ε) := by
  apply bridge_support ((continuous_tent _ _ _).div_const _) _ _ he
  · simp only [tent_zero (show cap 0 1 0 ∈ u.marks 0 1 from
      Or.inl (by simp [cap])),zero_div]
  · simp only [tent_zero (show cap 0 1 1 ∈ u.marks 0 1 from
      Or.inr (Or.inl (by simp [cap]))),zero_div]

private theorem fill_near {i : ℝ × ℝ} {z : Bridge} (he : 0 < ε)
    (hw : Flat ε c w) (hd : 0 < i.2) (hd' : i.2 ≤ 1)
    (hl : -1 ≤ i.1) (hr : i.1+i.2 ≤ 1)
    (hz : z ∈ closeBridge (template u A H i.2) ε)
    {x : ℝ} (hx : |x-c| ≤ 5) :
    |fill (c+i.1) i.2 w z x - w c - shift u A H i (x-c)| ≤ 6*ε := by
  by_cases h : x ≤ c+i.1 ∨ c+i.1+i.2 ≤ x
  · rw [fill_out h,shift_zero hd (by rcases h with h|h; left; linarith; right; linarith),sub_zero]
    exact (hw x).trans (by nlinarith)
  rw [fill,ite_eq_right h]
  push Not at h
  let y := fraction (c+i.1) i.2 x
  have hy : (x-c-i.1)/i.2 = y.val := by
    have e0 : 0 ≤ (x-(c+i.1))/i.2 := div_nonneg (by linarith) hd.le
    have e1 : (x-(c+i.1))/i.2 ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
    simp only [y,fraction,cap,max_eq_right e0,min_eq_right e1]
    ring
  have near (t : ℝ) (ht : |t-c| ≤ 1) : |w t-w c| ≤ 2*ε := (hw t).trans (by nlinarith)
  have l := abs_le.mp (near (c+i.1) (abs_le.mpr ⟨by linarith,by linarith⟩))
  have r := abs_le.mp (near (c+i.1+i.2) (abs_le.mpr ⟨by linarith,by linarith⟩))
  have err := mul_le_mul_of_nonneg_left (hz y) (Real.sqrt_nonneg i.2)
  rw [← abs_of_nonneg (Real.sqrt_nonneg i.2),← abs_mul,abs_of_nonneg (Real.sqrt_nonneg i.2),
    mul_sub,template,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hd).ne'] at err
  have hh : √i.2 ≤ 1 := Real.sqrt_le_one.mpr hd'
  have he' := abs_le.mp (err.trans (mul_le_of_le_one_left he.le hh))
  unfold shift
  rw [hy]
  change |(1-y.val)*w (c+i.1) + y.val*w (c+i.1+i.2) + √i.2*z y - w c -
    tent (u.marks 0 1) A H y.val| ≤ _
  have hy₀ := y.property.1
  have hy₁ := sub_nonneg.mpr y.property.2
  apply abs_le.mpr
  constructor <;> linarith [mul_le_mul_of_nonneg_left l.1 hy₁,
    mul_le_mul_of_nonneg_left l.2 hy₁,mul_le_mul_of_nonneg_left r.1 hy₀,
    mul_le_mul_of_nonneg_left r.2 hy₀]

/-- The cost comparison is entirely deterministic. All Brownian input,
including the path-dependent choice and the uniform constants, is here. -/
theorem trials_of_forces [Finite ι] (hη : 0 < η) (hη' : η ≤ 1) (he : 0 < ε)
    (hd : 0 < δ) (h : Forces S u η A H ε δ g) :
    ∃ q > (0:ℝ), Trials S u g q := by
  let e := min ε (δ/12)
  have he' : 0 < e := by unfold e; positivity
  obtain ⟨F,hf,width,choose⟩ := finite_shifts u A H hη (half_pos hd)
  have hw (i) (hi : i ∈ F) : 0 < i.2 := (half_pos hη).trans_le (width i hi).1
  obtain ⟨i,hi,-⟩ := choose 0 ⟨by norm_num,le_rfl⟩ 1 ⟨hη',le_rfl⟩
  let := hf.fintype
  have : Nonempty F := ⟨⟨i,hi⟩⟩
  have hN : 0 < (F.ncard:ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hf).mpr ⟨i,hi⟩)
  obtain ⟨i₀,hmin⟩ := Finite.exists_min (fun j : F =>
    bridges.real (closeBridge (template u A H j.val.2) e))
  have hq := template_pos u A H i₀.val.2 he'
  obtain ⟨p,hp,good⟩ := envelope he'
  refine ⟨_,div_pos (mul_pos hp hq) hN,?_⟩
  intro L n hL
  let c := center n
  have hc : 1 ≤ c := by unfold c center; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  obtain ⟨E,hm,hp',flat⟩ := good c (zero_le_one.trans hc)
  rw [div_le_iff₀ hN,mul_comm _ (F.ncard:ℝ)]
  refine resample (c := c) hf hq hw saves_measurable hm hp' ?_
  intro W hW
  have hfl := flat W hW
  have heps : Flat ε c (trajectory W) := fun t => (hfl t).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  obtain ⟨a,s,ha,hc',hs,hs',hgood⟩ := h L n hL _ heps
  have h₀ : c-1 ≤ a := by change c ≤ a+s at hc'; linarith
  have h₁ : a+s ≤ c+1 := by change a ≤ c at ha; linarith
  obtain ⟨j,hj,lo,hi',approx⟩ := choose (a-c) ⟨by linarith,sub_nonpos.mpr ha⟩ s ⟨hs,hs'⟩
  refine ⟨j,hj,(hmin ⟨j,hj⟩).trans (measureReal_mono ?_)⟩
  intro z hz
  change z ∈ closeBridge (template u A H j.2) e at hz
  change fill (max 0 (c+j.1)) j.2 (trajectory W) z ∈ saves S u n L g
  rw [max_eq_right (by linarith : 0 ≤ c+j.1)]
  apply hgood
  constructor
  · intro x hx
    exact fill_out (by rcases hx with h|h; left; linarith; right; linarith)
  · intro x hx
    have hnear := fill_near he' hfl (hw j hj) (width j hj).2 (by linarith)
      (by linarith) hz hx
    have ht := approx (x-c)
    have eq : shift u A H (a-c,s) (x-c) = tent (u.marks 0 1) A H ((x-a)/s) := by
      simp only [shift,sub_sub_sub_cancel_right]
    rw [eq] at ht
    have hh := abs_sub_le (fill (c+j.1) j.2 (trajectory W) z x - trajectory W c)
      (shift u A H j (x-c)) (tent (u.marks 0 1) A H ((x-a)/s))
    exact hh.trans ((add_le_add hnear ht.le).trans (by
      linarith [show e ≤ δ/12 from min_le_right _ _]))

#print axioms trials_of_forces

end OracleCount.Patterns.Window
