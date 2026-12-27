module
public import Penalised.FastFlankGain
import Mathlib.Tactic

/-! At a shared horizon endpoint one exchange alone excludes strict nesting. See oracle/notes/response-tubes.md, Total count comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankSwap
open Real Set PressureGrid PressureGaussian SurvivalMenu SurvivalWindow SurvivalConfidence LongResponse.Interlace RigidityHeight RigidityWinner FlankLocal
open scoped Classical

variable {m : ℕ} {G : Grid m} {z w : Vec m} {a b c d x p : ℝ}

theorem head (hg : Full G) (he : (a,b) ∈ select G z) :
    ∃ D, piece G 0 a D ∧ Optimal G (path G z) 0 b (D ∪ {(a,b)}) := by
  have hv := FlankLocal.valid hg z
  obtain ⟨ha,hab,hb⟩ := hv.1.proper _ he
  have h := RigidityPhase.cut_piece hv le_rfl (hab.le.trans hb) (start hv)
    (RigidityShift.endpoints hv he).1
  have hi := hv.1.knots _ he
  exact ⟨_,h,part hg le_rfl hb (FlankLocal.append h (FlankLocal.single hi.1 hi.2 (hv.2 _ he)) ha hab.le)
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.singleton_subset_iff.mpr he))⟩

theorem tail (hg : Full G) (he : (a,b) ∈ select G z) :
    ∃ D, piece G b (m*G.step) D ∧ Optimal G (path G z) a (m*G.step) ({(a,b)} ∪ D) := by
  have hv := FlankLocal.valid hg z
  obtain ⟨ha,hab,hb⟩ := hv.1.proper _ he
  have h := RigidityPhase.cut_piece hv (ha.trans hab.le) le_rfl
    (RigidityShift.endpoints hv he).2 (finish hv)
  have hi := hv.1.knots _ he
  exact ⟨_,h,part hg ha le_rfl (FlankLocal.append (FlankLocal.single hi.1 hi.2 (hv.2 _ he)) h hab.le hb)
    (Finset.union_subset (Finset.singleton_subset_iff.mpr he) (Finset.filter_subset _ _))⟩

structure Crossing (G : Grid m) (Y : ℝ → ℝ) (a b c d : ℝ) : Prop where
  pos : 0 ≤ a
  upper : b ≤ m*G.step
  ac : a < c
  cd : c < d
  db : d < b
  outer : piece G a b {(a,b)}
  inner : piece G c d {(c,d)}
  first : piece G a d {(a,d)}
  last : piece G c b {(c,b)}
  strict : edge Y a b + edge Y c d < edge Y a d + edge Y c b

theorem crossing (hg : Full G) (ha : narrow (select G z)) (hb : Qualified G w p)
    (he : (a,b) ∈ select G z) (hf : (c,d) ∈ select G w)
    (hac : a < c) (hdb : d < b) : Crossing G (path G w) a b c d := by
  have h := FlankLocal.valid hg z
  have h' := FlankLocal.valid hg w
  obtain ⟨h₀,_,hH⟩ := h.1.proper _ he
  obtain ⟨hu,hv⟩ := h.1.knots _ he
  obtain ⟨hs,ht⟩ := h'.1.knots _ hf
  have hout : b-a ∈ Icc (1/2:ℝ) 2 := h.2 _ he
  have hin : d-c ∈ Icc (1/2:ℝ) 2 := h'.2 _ hf
  refine ⟨h₀,hH,hac,by linarith [hin.1],hdb,FlankLocal.single hu hv hout,FlankLocal.single hs ht hin,
    FlankLocal.single hu ht ?_,FlankLocal.single hs hv ?_,FlankGain.strict hg hb hf hu hv h₀ hH hac hdb (ha _ he).2⟩
  all_goals constructor <;> linarith [hin.1,hout.2]

theorem no_left (hg : Full G) (ha : narrow (select G z)) (hb : Qualified G w p)
    (hs : Same (path G z) (path G w) 0 x)
    (he : (a,b) ∈ select G z) (hf : (c,d) ∈ select G w)
    (hx : b ≤ x) (hac : a < c) (hdb : d < b) : False := by
  have h := crossing hg ha hb he hf hac hdb
  obtain ⟨D,hd,hd'⟩ := head hg he
  obtain ⟨E,he,he'⟩ := head hg hf
  have h₁ := (hd'.transfer (hs.restrict le_rfl hx)).best _
    (FlankLocal.append he h.last (h.pos.trans hac.le) (h.cd.trans hdb).le)
  have h₂ := he'.best _ (FlankLocal.append hd h.first h.pos (hac.trans h.cd).le)
  rw [FlankLocal.add he h.last,FlankLocal.add hd h.outer] at h₁
  rw [FlankLocal.add hd h.first,FlankLocal.add he h.inner] at h₂
  simp only [value,Finset.sum_singleton] at h₁ h₂
  linarith only [h₁,h₂,h.strict]

theorem no_right (hg : Full G) (ha : narrow (select G z)) (hb : Qualified G w p)
    (hs : Same (path G z) (path G w) x (m*G.step))
    (he : (a,b) ∈ select G z) (hf : (c,d) ∈ select G w)
    (hx : x ≤ a) (hac : a < c) (hdb : d < b) : False := by
  have h := crossing hg ha hb he hf hac hdb
  obtain ⟨D,hd,hd'⟩ := tail hg he
  obtain ⟨E,he,he'⟩ := tail hg hf
  have h₁ := (hd'.transfer (hs.restrict hx le_rfl)).best _
    (FlankLocal.append h.first he (hac.trans h.cd).le (hdb.le.trans h.upper))
  have h₂ := he'.best _ (FlankLocal.append h.last hd (h.cd.trans hdb).le h.upper)
  rw [FlankLocal.add h.first he,FlankLocal.add h.outer hd] at h₁
  rw [FlankLocal.add h.last hd,FlankLocal.add h.inner he] at h₂
  simp only [value,Finset.sum_singleton] at h₁ h₂
  linarith only [h₁,h₂,h.strict]

end OracleCount.Penalised.Extreme.Fast.FlankSwap
