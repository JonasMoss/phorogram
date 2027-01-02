module
public import Penalised.FastRigidityLocal
import Mathlib.Tactic

/-! Extend short subfamilies to a controlled window using only the horizon and the legal width bounds. No separation from the boundary is needed. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityExtend
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalWindow SurvivalMenu RigidityMass RigidityBalance RigidityLocal
open scoped Classical

variable {m k d : ℕ} {G : Grid m} {z : Vec m} {M t x y : ℝ} {B D : Bins}

theorem mono (h : Controlled k M D) (hs : B ⊆ D) : Controlled k M B := by
  refine ⟨le_trans ?_ h.1,le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h.2⟩
  · exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)

theorem window (hd : legal G D) (hk : (5:ℝ) ≤ k) (hh : 2*(k:ℝ) ≤ m*G.step)
    {u v : ℝ × ℝ} (hu : u ∈ D) (hv : v ∈ D)
    (h₁ : u.1 ≤ v.2) (h₂ : v.2-u.1 ≤ 2*k) :
    ∃ a ∈ D, ∃ b ∈ D, a.1 ≤ u.1 ∧ v.2 ≤ b.2 ∧ b.2-a.1 ∈ Icc ((k:ℝ)/2) (2*k) := by
  by_cases hs : (k:ℝ)/2 ≤ v.2-u.1
  · exact ⟨u,hu,v,hv,le_rfl,le_rfl,hs,h₂⟩
  by_cases hx : u.1+k < m*G.step
  · obtain ⟨b,hb,he⟩ := hd.1.covers _ ⟨by linarith [(hd.1.proper _ hu).1],hx⟩
    exact ⟨u,hu,b,hb,le_rfl,by linarith [he.2],by linarith [he.2],
      by linarith [he.1,(hd.2 _ hb).2]⟩
  obtain ⟨a,ha,he⟩ := hd.1.covers (v.2-k)
    ⟨by linarith,by linarith [(hd.1.proper _ hv).2.2]⟩
  exact ⟨a,ha,v,hv,by linarith [he.1],le_rfl,by linarith [he.1],
    by linarith [he.2,(hd.2 _ ha).2]⟩

/-- Any subset in a window of width at most 2k, even with gaps. -/
theorem subset (hg : Full G) (P : Params G z k d M t) (hh : 2*(k:ℝ) ≤ m*G.step)
    (hs : B ⊆ select G (t • z)) (hx : ∀ e ∈ B, x ≤ e.1 ∧ e.2 ≤ y)
    (hy : y-x ≤ 2*k) : Controlled k M B := by
  have hd := (hg _).mp ((winner G).mem (t • z))
  rcases B.eq_empty_or_nonempty with h|hn
  · subst B
    simp only [Controlled,deviation,squares,Finset.sum_empty,mul_zero]
    constructor <;> positivity
  obtain ⟨u,hu,hl⟩ := Finset.exists_min_image B Prod.fst hn
  obtain ⟨v,hv,hr⟩ := Finset.exists_max_image B Prod.snd hn
  have he : u.1 ≤ v.2 := (hl v hv).trans (hd.1.proper _ (hs hv)).2.1.le
  obtain ⟨a,ha,b,hb,h₁,h₂,h₃⟩ := window hd P.large hh (hs hu) (hs hv) he
    (by linarith [(hx u hu).1,(hx v hv).2])
  apply mono (restriction hg P ha hb h₃)
  exact fun e he => Finset.mem_filter.mpr ⟨hs he,h₁.trans (hl e he),(hr e he).trans h₂⟩

theorem all_runs (hg : Full G) (P : Params G z k d M t) (hh : 2*(k:ℝ) ≤ m*G.step)
    (hw : Wins G z t x y D) (hs : y-x ≤ 2*k) : Controlled k M D :=
  subset hg P hh hw.2 (fun e he =>
    ⟨(hw.1.1.proper e he).1,(hw.1.1.proper e he).2.2⟩) hs

theorem all_lengths (hg : Full G) (P : Params G z k d M t) (hh : 2*(k:ℝ) ≤ m*G.step)
    {e : ℝ × ℝ} (he : e ∈ select G (t • z)) :
    k * (e.2-e.1-1)^2 ≤ 303000*M^4 := by
  have hr := (((hg _).mp ((winner G).mem (t • z))).2 _ he).2
  have hi : ∀ f ∈ ({e} : Bins), e.1 ≤ f.1 ∧ f.2 ≤ e.2 := by simp
  exact (subset hg P hh (Finset.singleton_subset_iff.mpr he) hi
    (by linarith [P.large])).bin (Finset.mem_singleton_self _)

end OracleCount.Penalised.Extreme.Fast.RigidityExtend
