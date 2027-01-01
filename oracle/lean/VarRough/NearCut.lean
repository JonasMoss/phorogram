module

public import VarRough.NearLong
import Mathlib.Tactic

/-! # A cut where the density is only nearly linear

`Ready.splits_near`: a block whose path has the shape of the forced knot, and whose guards hold, has
a cut at the mark. f has to be close to a line of slope κ ≠ 0 near the block, up to a distance h.
Away from it f is any density in H¹. This is `CountClt.Ready.splits` without slopes and without a
Lipschitz bound. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open GeneralPilot OracleCount.AlmostSure SharpRisk OracleCount.CLT

variable {f g : ℝ → ℝ} {Λ Λ' B K e T a b c d x z p m h η κ ρ γ : ℝ} {n : ℕ} {w : Batch}
  {σ : ℝ → Bool} {P : Bins}

/-- **A knot near every point of the block.** -/
theorem Ready.exists_knot_near (hR : Ready f Λ B K e g n T c d x w) (hab : Around a b c d)
    (hP : WinMin f n a b w σ P) (hN : NearLine f κ h η T c d) (hη : 0 ≤ η) (hκ : κ ≠ 0)
    (hW : Wide Λ κ (rough Λ B K e) m h η T) (h1 : c < p) (h2 : p + m/T < d) :
    ∃ q ∈ P, T*|q.1-p| ≤ m := by
  have hT := hR.posT
  have hm := hW.one
  have hmT : 0 < m/T := by positivity
  have hpd : p < d := by linarith
  obtain ⟨q, hq, hq1, hq2⟩ := hP.part.covers p ⟨hab.ac.trans h1.le, hpd.trans_le hab.db⟩
  by_cases h3 : T*(p-q.1) ≤ m
  · exact ⟨q, hq, by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq1)]⟩
  have h4 : T*(q.2-p) < m := by
    by_contra! h5
    exact Ready.no_long_near hR hab hP ⟨h1, hpd⟩ hN hη hκ hW hq (not_le.mp h3).le h5
  have h5 : q.2 - p < m/T := by rw [lt_div_iff₀ hT]; linarith
  obtain ⟨u, hu, hu1, hu2⟩ := hP.part.covers q.2 ⟨by linarith [hab.ac], by linarith [hab.db]⟩
  have h6 : u.1 = q.2 := by
    rcases hP.part.sep u hu q hq with rfl | h6 | h6
    · exact absurd hu2 (lt_irrefl _)
    · linarith
    · exact le_antisymm hu1 h6
  exact ⟨u, hu, by rw [h6, abs_of_pos (sub_pos.mpr hq2)]; exact h4.le⟩

/-- **The mark is a cut**, if f is close to a line near the block. -/
theorem Ready.splits_near (hR : Ready f Λ B K e g n T c d x w) (hN : NearLine f κ h η T c d)
    (hη : 0 ≤ η) (hη1 : Λ*(η*(3+2*m)) ≤ 1/8) (hW : Wide Λ κ (rough Λ B K e) m h η T)
    (hmh : (2+2*m)/T ≤ h) (hκ : 2 ≤ Λ*|κ|) (hκ' : Λ*|κ| + 1/4 ≤ Λ')
    (h1 : countIn {x} w = 1) (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hργ : ρ + γ ≤ 1/(11000*Λ'^2))
    (hsh : CountClt.Shape (pathL (lawTime (densLaw f)) Λ n T w x)
      (pathU (lawTime (densLaw f)) Λ n T w x) (61*Λ'^2) (5*Λ'^2) (2+2*m) ρ γ)
    (hc : c < x - (2+2*m)/T) (hd : x + (2+2*m)/T < d) : Splits f n w c d x := by
  have hT := hR.posT
  have hm := hW.one
  have hκ0 : κ ≠ 0 := by rintro rfl; norm_num at hκ
  refine ⟨⟨hR.left, hR.right⟩, fun a b ha hac hdb hb σ P hP => ?_⟩
  have hab : Around a b c d := ⟨ha, hac, hdb, hb⟩
  have e1 : (2+2*m)/T = (2+m)/T + m/T := by rw [← add_div]; congr 1; ring
  have hmT : 0 < m/T := by positivity
  have hmT' : 0 < (2+m)/T := by positivity
  have e2 : T*((2+m)/T) = 2+m := mul_div_cancel₀ _ hT.ne'
  obtain ⟨q, hq, hq1⟩ := Ready.exists_knot_near (p := x - (2+m)/T) hR hab hP hN hη hκ0 hW
    (by linarith) (by linarith [hR.right])
  obtain ⟨r, hr, hr1⟩ := Ready.exists_knot_near (p := x + (2+m)/T) hR hab hP hN hη hκ0 hW
    (by linarith [hR.left]) (by linarith)
  have hq2 : -(2+2*m) ≤ T*(q.1-x) ∧ T*(q.1-x) ≤ -2 := by
    rw [← abs_of_pos hT, ← abs_mul, abs_of_pos hT] at hq1
    have := abs_le.mp hq1
    rw [show T*(q.1-(x-(2+m)/T)) = T*(q.1-x) + T*((2+m)/T) by ring, e2] at this
    constructor <;> linarith
  have hr2 : 2 ≤ T*(r.1-x) ∧ T*(r.1-x) ≤ 2+2*m := by
    rw [← abs_of_pos hT, ← abs_mul, abs_of_pos hT] at hr1
    have := abs_le.mp hr1
    rw [show T*(r.1-(x+(2+m)/T)) = T*(r.1-x) - T*((2+m)/T) by ring, e2] at this
    constructor <;> linarith
  have hqx : q.1 < x := by by_contra! h2; nlinarith
  have hxr : x < r.1 := by by_contra! h2; nlinarith
  have haq : a < q.1 := by
    have : -((2+2*m)/T) ≤ q.1 - x := by rw [← neg_div, div_le_iff₀ hT]; linarith
    linarith
  have hrb : r.1 < b := by
    have : r.1 - x ≤ (2+2*m)/T := by rw [le_div_iff₀ hT]; linarith
    linarith
  obtain ⟨k, t, t1, t2, t3, hch, hmin⟩ := hR.cheapest hab hP
    (φ := fun t => (f (x + 1/T*t) - 0)/(1/(Λ*T)))
    (fun l r _ hlr _ => unit_bias hR.cont hR.posΛ hT x hlr) ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩ haq
    (hqx.trans hxr) hrb
  -- the line in local units
  have hnear (t : ℝ) (h1 : -(2+2*m) ≤ t) (h2 : t ≤ 2+2*m) :
      |(f (x + 1/T*t) - 0)/(1/(Λ*T)) - (Λ*κ*t + Λ*T*f x)| ≤ Λ*(η*(3+2*m)) := by
    have h3 : 1/T*t ≤ (2+2*m)/T := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right h2 hT.le
    have h4 : -((2+2*m)/T) ≤ 1/T*t := by
      rw [one_div_mul_eq_div, ← neg_div]; exact div_le_div_of_nonneg_right h1 hT.le
    have h5 : |x + 1/T*t - x| ≤ (2+2*m)/T := by
      rw [add_sub_cancel_left]; exact abs_le.mpr ⟨h4, h3⟩
    have h6 := hN x ⟨hR.left.le, hR.right.le⟩ (x+1/T*t)
      ⟨by linarith [hR.lo], by linarith [hR.hi]⟩ (h5.trans hmh)
    have h7 : (f (x + 1/T*t) - 0)/(1/(Λ*T)) - (Λ*κ*t + Λ*T*f x) =
        Λ*T*(f (x+1/T*t) - f x - κ*(x+1/T*t-x)) := by
      have := hR.posΛ.ne'
      field_simp; ring
    rw [h7, abs_mul, abs_of_pos (mul_pos hR.posΛ hT)]
    calc _ ≤ Λ*T*(η*((2+2*m)/T + 1/T)) := by
          have := hR.posΛ
          refine mul_le_mul_of_nonneg_left (h6.trans ?_) (by positivity)
          gcongr
      _ = _ := by field_simp; ring
  have hcφ : Continuous fun t => (f (x + 1/T*t) - 0)/(1/(Λ*T)) := by
    have := hR.cont
    fun_prop
  have hk : |Λ*κ| = Λ*|κ| := by rw [abs_mul, abs_of_pos hR.posΛ]
  obtain ⟨i, hi, i1, i2⟩ : ∃ i ≤ k, T*(t i - x) = 0 ∧
      height (lawTime (densLaw f)) Λ n T w x σ (t i) = 0 :=
    forced_knot_near hcφ hnear hη1 (by rwa [hk]) (by rwa [hk]) hρ hγ hργ hsh hch
        (by simp only [t1]; exact hq2.1) (by simp only [t1]; exact hq2.2)
        (by simp only [t2]; exact hr2.1) (by simp only [t2]; exact hr2.2) hmin
  have hix : t i = x := by
    rcases mul_eq_zero.mp i1 with h2 | h2
    · exact absurd h2 hT.ne'
    · linarith
  have hik : i < k := hi.lt_of_ne fun h2 => by rw [h2, t2] at hix; exact hxr.ne' hix
  refine ⟨?_, _, t3 i hik, hix⟩
  by_contra hσ
  rw [Bool.not_eq_false] at hσ
  simp only [hix, height, hσ, ite_true, sub_self, mul_zero, pathU_zero h1] at i2
  exact (div_pos hR.posΛ hT).ne' i2

end OracleCount.VarRough
