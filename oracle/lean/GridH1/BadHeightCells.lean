module
public import GridH1.RunHeights
public import GridH1.StopCell
public import GridH1.FitError
public import GridH1.Push

/-! Bad probability cells of a grid fit. We charge local changes in
the height error to target variation and persistent error to squared loss. -/
open Set Real MeasureTheory OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {f g : ℝ → ℝ} {n G N : ℕ} {X : Fin n → ℝ} {P : Bins}
  {lam M T B₀ : ℝ}

/-- Accumulated target variation at the site and twice that at its
bin's mean-value point dominate every change in the height residual.
The terminal budget covers the last bin without evaluating the histogram
at 1, which is outside all the half-open bins. -/
theorem height_error_variation (fit : GridFit f X G P) (hf : Dens f g) (hg : 0 < G) :
    ∃ V : ℝ → ℝ, MonotoneOn V (Icc 0 1) ∧
      V 1 - V 0 ≤ 3*(∫ t in (0:ℝ)..1, |g t|) ∧
      ∀ x ∈ Ico (0:ℝ) 1, ∀ y ∈ Ico (0:ℝ) 1, x ≤ y →
        |(histogram X P y - f y) - (histogram X P x - f x)| ≤ V y - V x := by
  obtain ⟨m,s,seq⟩ := fit.1.gridSeq hg
  obtain ⟨u,p⟩ := run_points fit hf.cont seq
  have ex (x) (hx : x ∈ Ico (0:ℝ) 1) :
      ∃ i < m, x ∈ Ico ((s i:ℝ)/G) ((s (i+1):ℝ)/G) := by
    obtain ⟨e,he,hxe⟩ := fit.1.covers x hx
    obtain ⟨i,hi,rfl⟩ := seq.all e he
    exact ⟨i,hi,hxe⟩
  choose! b hb using ex
  have ord (x) (hx : x ∈ Ico (0:ℝ) 1) (y) (hy : y ∈ Ico (0:ℝ) 1) (h : x ≤ y) :
      b x ≤ b y := by
    by_contra! hlt
    have hle := seq.le_of_le (show b y+1 ≤ b x from hlt) (hb x hx).1.le
    exact (hb y hy).2.2.not_ge
      ((div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg G)).trans
        ((hb x hx).2.1.trans h))
  have pos (x) (hx : x ∈ Ico (0:ℝ) 1) : u (b x) ∈ Icc (0:ℝ) 1 := by
    have h := fit.1.proper _ (seq.mem _ (hb x hx).1)
    have t := (p _ (hb x hx).1).1
    exact ⟨h.1.trans t.1.le,t.2.le.trans h.2.2⟩
  let F (x : ℝ) := ∫ t in (0:ℝ)..x, |g t|
  have diff (x y : ℝ) : F y - F x = ∫ t in x..y, |g t| := by
    unfold F
    rw [sub_eq_iff_eq_add',intervalIntegral.integral_add_adjacent_intervals
      (hf.int 0 x).abs (hf.int x y).abs]
  have mono : Monotone F := by
    intro x y h
    rw [← sub_nonneg,diff]
    exact intervalIntegral.integral_nonneg h (fun _ _ => abs_nonneg _)
  let V (x : ℝ) := if x < 1 then F x + 2*F (u (b x)) else 3*F 1
  have top (x) (hx : x ∈ Icc (0:ℝ) 1) : V x ≤ 3*F 1 := by
    unfold V
    split
    · next h => linarith only [mono hx.2,mono (pos x ⟨hx.1,h⟩).2]
    exact le_rfl
  refine ⟨V,?_,?_,?_⟩
  · intro x hx y hy h
    by_cases h1 : y < 1
    · have ax : x ∈ Ico (0:ℝ) 1 := ⟨hx.1,h.trans_lt h1⟩
      have ay : y ∈ Ico (0:ℝ) 1 := ⟨hy.1,h1⟩
      simp only [V,ite_eq_left ax.2,ite_eq_left h1]
      exact add_le_add (mono h) (mul_le_mul_of_nonneg_left
        (mono (p.ordered seq (ord x ax y ay h) (hb y ay).1)) (by norm_num))
    simpa only [V,ite_eq_right h1] using top x hx
  · have h := mono (pos 0 ⟨le_rfl,zero_lt_one⟩).1
    have z : F 0 = 0 := by simp [F]
    change V 1 - V 0 ≤ 3*F 1
    simp only [V,ite_eq_right (lt_irrefl (1:ℝ)),ite_eq_left zero_lt_one]
    linarith
  · intro x hx y hy h
    have a := p.span seq fit hf (ord x hx y hy h) (hb y hy).1
    rw [← diff] at a
    have d : |f y - f x| ≤ F y - F x := by
      rw [diff,hf.ftc]
      exact intervalIntegral.abs_integral_le_integral_abs h
    have eq (z) (hz : z ∈ Ico (0:ℝ) 1) :
        histogram X P z = seqHeight X G s (b z) :=
      fit.1.histogram_eq X (seq.mem _ (hb z hz).1) (hb z hz).2
    simp only [eq x hx,eq y hy,V,ite_eq_left hx.2,ite_eq_left hy.2]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp d).1,(abs_le.mp d).2]
