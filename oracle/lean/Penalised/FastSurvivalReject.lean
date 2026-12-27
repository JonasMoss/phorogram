module
public import Penalised.FastSurvivalFeasible
import Mathlib.Tactic

/-! A failed test excludes every endpoint from the open parent interval. The decision is blind to all changes supported strictly inside the parent. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalReject
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalFeasible SurvivalGrid SurvivalMenu SurvivalConfidence PressureGrid PressureGaussian RefreshTies
open scoped Classical

variable {m : ℕ} {G : Grid m} {D : Bins} {c : ℝ}

theorem incident (hd : legal G D) (hc : c ∈ Ioo 0 (m*G.step))
    (he : ∃ e ∈ D, e.1 = c ∨ e.2 = c) :
    ∃ l r, (l,c) ∈ D ∧ (c,r) ∈ D := by
  let F := fun y : ℝ => if y = c then (1:ℝ) else 0
  have h := ShapePatch.sum_sub hd.1 (hc.1.trans hc.2) F
  rw [Finset.sum_sub_distrib,show F (m*G.step) = 0 from ite_eq_right hc.2.ne',
    show F 0 = 0 from ite_eq_right hc.1.ne,sub_zero,sub_eq_zero] at h
  have hf (g : ℝ × ℝ → ℝ) : 0 < (∑ e ∈ D, F (g e)) ↔ ∃ e ∈ D, g e = c := by
    constructor
    · intro hh
      by_contra! hn
      exact hh.ne' (Finset.sum_eq_zero fun e he => ite_eq_right (hn e he))
    rintro ⟨e,he,he'⟩
    exact Finset.sum_pos' (fun _ _ => by unfold F; split <;> norm_num)
      ⟨e,he,by simp [F,he']⟩
  have eq : (∃ e ∈ D, e.2 = c) ↔ ∃ e ∈ D, e.1 = c := by
    rw [← hf Prod.snd,← hf Prod.fst,h]
  obtain ⟨e,he,hc'⟩ := he
  have hl : ∃ e ∈ D, e.2 = c := hc'.elim (fun h => eq.mpr ⟨e,he,h⟩) (fun h => ⟨e,he,h⟩)
  obtain ⟨⟨a,b⟩,h₁,hb⟩ := hl
  obtain ⟨⟨d,f⟩,h₂,hd'⟩ := eq.mp ⟨(a,b),h₁,hb⟩
  change b = c at hb
  change d = c at hd'
  subst b d
  exact ⟨a,f,h₁,h₂⟩

structure Rule (G : Grid m) (t M : ℝ) where
  x : ℝ
  h : ℝ
  n : ℕ
  a : ℝ
  start : aligned G x
  mesh : aligned G h
  radius : aligned G a
  pos : 0 < h
  steps : 0 < n
  scale : 0 ≤ M
  span : n*h ≤ a
  small : a ≤ 1/8
  endpt : x+h ≤ m*G.step
  noise : 0 < t
  curvature : √6/2*a^2 ≤ t*(M*√a)
  chord : t*(M*√(3/2)) ≤ 1/8

variable {t M : ℝ} (R : Rule G t M) {z w : Vec m}

def Rule.P := SurvivalPrune.barrier R.pos R.steps R.scale R.span
def Rule.region := Ioo R.x (R.x+R.h)
def Rule.keep := {z : Vec m | inside G R.P R.x ∧ z ∈ pass G R.P R.x}

theorem Rule.meas : MeasurableSet R.keep :=
  (MeasurableSet.const _).inter (pass_meas ..)

theorem Rule.avoid (hg : Full G) (hd : regular (select G (t • z)))
    (hz : z ∉ failure G M) (hr : z ∉ R.keep) : Avoids R.region (select G (t • z)) := by
  obtain ⟨i,hi⟩ := R.start
  have h₀ : 0 ≤ R.x := hi.symm ▸ mul_nonneg (Nat.cast_nonneg _) G.pos.le
  have h₁ := ((hg _).mp ((winner G).mem (t • z)))
  intro e he
  have hn (c : ℝ) (hc : e.1 = c ∨ e.2 = c) (hf : c ∈ R.region) : False := by
    obtain ⟨l,r,hl,hr'⟩ := incident h₁ (c := c)
      ⟨h₀.trans_lt hf.1,hf.2.trans_le R.endpt⟩ ⟨e,he,hc⟩
    have hnear := abs_le.mpr (show -R.h ≤ R.x-c ∧ R.x-c ≤ R.h by
      constructor <;> linarith [hf.1,hf.2,R.pos])
    exact hr (SurvivalFeasible.keep hg hd hl hr' R.start R.mesh R.radius hnear R.pos
      R.steps R.span R.small R.noise R.scale R.curvature R.chord hz)
  exact ⟨hn _ (Or.inl rfl),hn _ (Or.inr rfl)⟩

theorem Rule.blind (h : ∀ y ∉ R.region,
    RefreshPrune.noise G z y = RefreshPrune.noise G w y) :
    z ∈ R.keep ↔ w ∈ R.keep := by
  refine and_congr_right fun _ => ?_
  unfold pass
  simp only [mem_ofPred_eq]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  have hx : R.x ∉ R.region := fun hx => lt_irrefl _ hx.1
  have hl : R.x-j*R.h ∉ R.region :=
    fun hu => hu.1.not_ge (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) R.pos.le))
  have hr : R.x+j*R.h ∉ R.region := by
    by_cases hj : j = 0
    · simpa [hj] using hx
    exact fun hu => hu.2.not_ge (add_le_add le_rfl
      (le_mul_of_one_le_left R.pos.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj)))
  rw [show R.P.h = R.h from rfl,h _ hx,h _ hl,h _ hr]

theorem Rule.unchanged (hg : Full G) (hd : regular (select G (t • z)))
    (he : regular (select G (t • w))) (hz : z ∉ failure G M) (hw : w ∉ failure G M)
    (hr : z ∉ R.keep) (h : ∀ y ∉ R.region,
      RefreshPrune.noise G z y = RefreshPrune.noise G w y) :
    PressureGrid.rate G (t • z) = PressureGrid.rate G (t • w) := by
  refine RefreshTies.unchanged G ?_ (R.avoid hg hd hz hr)
    (R.avoid hg he hw (mt (R.blind h).mpr hr))
  intro y hy
  rw [RefreshPrune.path_eq,RefreshPrune.path_eq,h y hy]

end OracleCount.Penalised.Extreme.Fast.SurvivalReject
