module
public import Penalised.FastRefreshSum
public import Penalised.FastRefreshPilot
import Mathlib.Tactic

/-! Route every original score coordinate to one batch. Predictability is only tested inside the possible redraw region for that batch. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshPlan
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory RefreshNormal RefreshBlind RefreshMask RefreshSwap LongResponse RefreshBound RefreshBatch PressureGaussian RefreshFrame RefreshPilot RefreshSum
open scoped Classical

variable {m : ℕ} {κ : Type}

structure Plan (m : ℕ) (κ : Type) where
  pilot : κ → Pilot m
  tag : Draw m → Fin m → κ
  meas : ∀ k i, MeasurableSet {x | tag x i = k}
  covers : ∀ k i x, tag x i = k → i ∈ (pilot k).chosen x
  before : ∀ k, ∀ i ∈ (pilot k).allowed, ∀ j ∈ (pilot k).allowed, i ≤ j →
    Ignores (j,0) {x | tag x i = k}

variable (P : Plan m κ)

def event (k : κ) (r : Axis m) : Set (Draw m) := {x | r.2 = 0 ∧ P.tag x r.1 = k}

theorem allowed {k : κ} {r : Axis m} {x : Draw m} (hx : x ∈ event P k r) :
    r.2 = 0 ∧ r.1 ∈ (P.pilot k).allowed :=
  ⟨hx.1,(P.pilot k).sub _ (P.covers _ _ _ hx.2)⟩

theorem predictable (k : κ) (r s : Axis m) (hr : r.1 ≤ s.1) :
    Ignores s (event P k r) ∨ Ignores r (event P k s) := by
  by_cases hx : (event P k r).Nonempty
  · obtain ⟨x,hx⟩ := hx
    obtain ⟨_,ha⟩ := allowed P hx
    by_cases hy : (event P k s).Nonempty
    · obtain ⟨y,hy⟩ := hy
      obtain ⟨hs,hb⟩ := allowed P hy
      have he : (s.1,0) = s := Prod.ext rfl hs.symm
      have h := P.before k _ ha _ hb hr
      rw [he] at h
      exact Or.inl fun u v huv => and_congr_right' (h u v huv)
    rw [not_nonempty_iff_eq_empty.mp hy]
    exact Or.inr fun _ _ _ => Iff.rfl
  rw [not_nonempty_iff_eq_empty.mp hx]
  exact Or.inl fun _ _ _ => Iff.rfl

def mask (k : κ) : Mask (Axis m) where
  keep := event P k
  meas r := (MeasurableSet.const _).inter (P.meas k r.1)
  own i := (predictable P k i i le_rfl).elim id id
  pair i j _ := by
    rcases le_total i.1 j.1 with h|h
    · exact (predictable P k i j h).symm
    exact predictable P k j i h

structure Limits (m : ℕ) where
  cap : ℝ
  bad : Set (Draw m)
  miss : Set (Draw m)

variable (L : κ → Limits m)

def batch (k : κ) : RefreshBatch.Batch (Axis m) :=
  ⟨mask P k,shuffle (P.pilot k),(L k).cap,(L k).bad,(L k).miss⟩

theorem erased (R : Rotation m) (k : κ) :
    Deletes (batch P L k).shuffle (batch P L k).mask (frame (original m) R).live := by
  apply deletes (P.pilot k)
  exact fun _ _ hx => ⟨hx.1,P.covers _ _ _ hx.2⟩

theorem split [Fintype κ] (R : Rotation m) :
    Splits (batch P L) (frame (original m) R).live := by
  intro x r
  rcases r with ⟨i,a⟩
  have h : (i,a) ∈ (frame (original m) R).live ↔ a = 0 := by
    change (i,a) ∈ Finset.univ.map (original m) ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j,_,e⟩
      exact (congrArg Prod.snd e).symm
    rintro rfl
    exact ⟨i,Finset.mem_univ _,rfl⟩
  simp only [h]
  by_cases ha : a = 0
  · simp [batch,mask,event,Set.indicator,ha]
  simp [batch,mask,event,Set.indicator,ha]


def assigned (k : κ) (x : Draw m) := Finset.univ.filter (fun i => P.tag x i = k)

theorem weight_eq (k : κ) :
    RefreshSum.weight (batch P L k) =
      ∫ x, ((assigned P k x).card : ℝ) ∂joint (Axis m) := by
  have he (x : Draw m) : ((assigned P k x).card : ℝ) =
      ∑ r : Axis m, (event P k r).indicator (1 : Draw m → ℝ) x := by
    rw [Fintype.sum_prod_type]
    have hh (i : Fin m) : (∑ a : Fin 3, (event P k (i,a)).indicator (1 : Draw m → ℝ) x) =
        if P.tag x i = k then 1 else 0 := by
      rw [Fin.sum_univ_three]
      simp [event,Set.indicator]
    simp_rw [hh]
    simp [assigned]
  have hm (r) : MeasurableSet (event P k r) := (mask P k).meas r
  have hi (r) : Integrable ((event P k r).indicator (1 : Draw m → ℝ)) (joint (Axis m)) :=
    (integrable_const _).indicator (hm r)
  simp_rw [he]
  rw [integral_finsetSum _ fun r _ => hi r]
  simp_rw [integral_indicator_one (hm _)]
  rfl

end OracleCount.Penalised.Extreme.Fast.RefreshPlan
