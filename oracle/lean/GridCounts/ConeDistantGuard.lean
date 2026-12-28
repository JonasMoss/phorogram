module
public import GridCounts.ConePoissonGuard
import Mathlib.Tactic

/-! # Distant guards for centered histogram counts

For oracle/notes/ratio-one-general.md, §3, Lemma 1, rate. Two observed
sites in the outer parts of the buffers are enough. On the local shape
event a failed guard implies a crossing measured from one of these sites.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {P : Measure ℝ} [IsProbabilityMeasure P] {N : ℕ}
  {c t C R : ℝ} {S U : Set ℝ} {x : ℝ → ℝ}

structure GuardSites (S : Set ℝ) : Prop where
  left : ∃ l ∈ S, l ∈ Icc (-256:ℝ) (-129)
  right : ∃ r ∈ S, r ∈ Icc (130:ℝ) 257

/-- The variance bound is in normalized spatial units. -/
def GuardVariance (P : Measure ℝ) (N : ℕ) (c C : ℝ) (S : Set ℝ) (x : ℝ → ℝ) :=
  ∀ a ∈ S, ∀ b ∈ S, a ≤ b → (N:ℝ)*P.real (Ioc (x a) (x b))*c^2 ≤ C*(b-a)

def distantFailure (S U : Set ℝ) (Y : Batch → ℝ → ℝ) : Set Batch :=
  {b | (∃ z, SpikeShape S (Y b) z) ∧ ¬ trialGuards S Uᶜ (Y b)}

theorem poisson_guard_failure (hs : S.Finite) (hanchors : GuardSites S)
    (hR : 0 ≤ R) (hU : Icc (-256-R) (257+R) ⊆ U) (hx : Monotone x) (hn : ∀ s ∈ S, 0 ≤ x s)
    (hv : GuardVariance P N c C S x)
    (ht : 0 < t) (hc : C*t ≤ 1/2) (hj : t*|c| ≤ 1) :
    (poissonSample P N).real (distantFailure S U (relativeCounts P N c x)) ≤
      4*exp (-t*(31+R/2)) := by
  obtain ⟨l,hl,hl₀,hl₁⟩ := hanchors.left
  obtain ⟨r,hr,hr₀,hr₁⟩ := hanchors.right
  let L := (fun z : ℝ => l-z) '' (S ∩ Iic l)
  let H := (fun z : ℝ => z-r) '' (S ∩ Ici r)
  have hL (s) (h : s ∈ L) : l-s ∈ S ∧ 0 ≤ s := by
    obtain ⟨z,⟨hz,hle⟩,rfl⟩ := h
    exact ⟨by simpa using hz,sub_nonneg.mpr hle⟩
  have hH (s) (h : s ∈ H) : r+s ∈ S ∧ 0 ≤ s := by
    obtain ⟨z,⟨hz,hle⟩,rfl⟩ := h
    exact ⟨by simpa using hz,sub_nonneg.mpr hle⟩
  let Y := relativeCounts P N c x
  let E := fun (T : Set ℝ) (z : ℝ → ℝ) =>
    {b | ∃ s ∈ T, R ≤ s ∧ 31+s ≤ |Y b (z s)-Y b (z 0)|}
  have left : (poissonSample P N).real (E L (fun s => l-s)) ≤ 2*exp (-t*(31+R/2)) := by
    simp only [E,Y,relativeCounts,sub_sub_sub_cancel_right]
    refine poisson_outward (S := L) (x := fun s => x (l-s)) ((hs.inter_of_left (Iic l)).image _)
      ⟨l,⟨hl,le_rfl⟩,sub_self _⟩ (fun s h => (hL s h).2)
      (.inr fun _ _ h => hx (sub_le_sub_left h _)) (fun s h => hn _ (hL s h).1)
      ?_ ht hc hj R
    intro a ha b hb hab
    have hle := sub_le_sub_left hab l
    rw [min_eq_right (hx hle),max_eq_left (hx hle)]
    simpa only [sub_sub_sub_cancel_left] using hv _ (hL b hb).1 _ (hL a ha).1 hle
  have right : (poissonSample P N).real (E H (fun s => r+s)) ≤ 2*exp (-t*(31+R/2)) := by
    simp only [E,Y,relativeCounts,sub_sub_sub_cancel_right]
    refine poisson_outward (S := H) (x := fun s => x (r+s)) ((hs.inter_of_left (Ici r)).image _)
      ⟨r,⟨hr,le_rfl⟩,sub_self _⟩ (fun s h => (hH s h).2)
      (.inl fun _ _ h => hx (add_le_add_right h _)) (fun s h => hn _ (hH s h).1)
      ?_ ht hc hj R
    intro a ha b hb hab
    have hle := add_le_add_right hab r
    rw [min_eq_left (hx hle),max_eq_right (hx hle)]
    simpa only [add_sub_add_left_eq_sub] using hv _ (hH a ha).1 _ (hH b hb).1 hle
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add left right).trans (by linarith)))
  rintro b ⟨⟨k,shape⟩,hbad⟩
  by_contra hno
  apply hbad
  intro a ha hmid z hz hout
  have ha' : -129 ≤ a ∧ a ≤ 130 := by
    rcases hmid with h|h <;> constructor <;> linarith [abs_le.mp h]
  have small (d) (hd : d ∈ S) (hbuf : d ∈ buffers) : |Y b d-Y b a| ≤ 1 := by
    have hm : a ∈ buffers := by
      rcases hmid with h|h
      · left; constructor <;> linarith [abs_le.mp h]
      · right; constructor <;> linarith [abs_le.mp h]
    exact (abs_sub _ _).trans (by linarith [shape.buffer d hd hbuf,shape.buffer a ha hm])
  have ho : z < -256-R ∨ 257+R < z := by
    by_contra! h
    exact hout (hU h)
  rcases ho with ho|ho
  · have hz' : z ≤ l := by linarith
    have he : |Y b z-Y b l| < 31+(l-z) := by
      apply lt_of_not_ge
      intro h
      apply hno
      left
      exact ⟨l-z,⟨z,⟨hz,hz'⟩,rfl⟩,by linarith,by simpa using h⟩
    refine (abs_sub_le _ (Y b l) _).trans ?_
    linarith only [he,small l hl (.inl ⟨hl₀,by linarith⟩),hl₁,ha'.1,neg_le_abs (z-a)]
  · have hz' : r ≤ z := by linarith
    have he : |Y b z-Y b r| < 31+(z-r) := by
      apply lt_of_not_ge
      intro h
      apply hno
      right
      exact ⟨z-r,⟨z,⟨hz,hz'⟩,rfl⟩,by linarith,by simpa using h⟩
    refine (abs_sub_le _ (Y b r) _).trans ?_
    linarith only [he,small r hr (.inr ⟨by linarith,hr₁⟩),hr₀,ha'.2,le_abs_self (z-a)]

end OracleCount.GridCone
