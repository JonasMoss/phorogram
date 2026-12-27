module
public import GridCounts.ConeLoss
public import GridCounts.ConeSample

/-! # From a cone with an omitted radius to a common knot

In oracle/notes/ratio-one-general.md, §3, Lemma 1 the minimum is chosen
before testing the small-scale cone. The excluded event is unconditional.
Guards beyond the local trial are checked separately.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- g lists all sites of the central interval. The walk X is in step
units, while Y is in the normalized coordinates of the spike. -/
structure CentralGrid {Ω : Type*} (S : Set ℝ) (g : ℕ → ℝ) (N : ℕ)
    (u scale : ℝ) (Y : Ω → ℝ → ℝ) (X : ℕ → Ω → ℝ) : Prop where
  pos : 0 < scale
  mesh : 0 < u
  cover : ∀ z ∈ S, |z-1/2| ≤ 1/10^11 → ∃ j ≤ N, g j = z
  width : ∀ i ≤ N, ∀ j ≤ N, |g j-g i| ≤ u * (Nat.dist i j : ℝ)
  inc : ∀ ω i, i ≤ N → ∀ j ≤ N, Y ω (g j)-Y ω (g i) = scale * (X j ω-X i ω)

/-- Check the guards on the sites in U. The anchors are in the buffers. -/
def trialGuards (S U : Set ℝ) (Y : ℝ → ℝ) : Prop :=
  ∀ r ∈ S, (|r+128| ≤ 1 ∨ |r-129| ≤ 1) → ∀ z ∈ S, z ∈ U →
    |Y z-Y r| ≤ 32 + |z-r|

/-- The cone test is omitted at the nearest M sites on either side.
The shape and the guards use no information about the target. -/
def coarseTrial (S U : Set ℝ) (g : ℕ → ℝ) (N M : ℕ) (Y : ℝ → ℝ) : Prop :=
  trialGuards S U Y ∧ ∃ i : ℕ, N ≤ 4*i ∧ 4*i ≤ 3*N ∧ SpikeShape S Y (g i) ∧
    (∀ k ≤ N, Y (g i) ≤ Y (g k)) ∧
    ∀ j ≤ N, M < Nat.dist i j → Y (g i) + 300001 * |g j-g i| ≤ Y (g j)

variable {Ω : Type*} {S U : Set ℝ} {g : ℕ → ℝ} {N M : ℕ} {u scale : ℝ}
  {Y : Ω → ℝ → ℝ} {X : ℕ → Ω → ℝ} {ω : Ω}

/-- The same site works after adding the missing tests, including those
at distance one. The conversion of the cone slope uses the actual grid. -/
theorem CentralGrid.finish (h : CentralGrid S g N u scale Y X)
    (hc : coarseTrial S U g N M (Y ω))
    (hn : ω ∉ badTip X N M (300001*u/scale)) (hd : trialGuards S Uᶜ (Y ω)) :
    ∃ t, ReferenceSpike S (Y ω) t := by
  obtain ⟨hg,i,hl,hr,hs,hm,hfar⟩ := hc
  have hi : i ≤ N := by omega
  refine ⟨g i,hs,?_,?_⟩
  · intro z hz hcen
    obtain ⟨j,hj,rfl⟩ := h.cover z hz hcen
    rcases lt_or_ge M (Nat.dist i j) with hlt|hle
    · exact hfar j hj hlt
    by_cases he : i = j
    · simp [he]
    have hmin (k : ℕ) (hk : k ≤ N) : X i ω ≤ X k ω := by
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ h.pos
      rw [← h.inc ω i hi k hk]
      exact sub_nonneg.mpr (hm k hk)
    have hu : X i ω + 300001*u/scale * (Nat.dist i j : ℝ) < X j ω :=
      lt_of_not_ge (fun hbad => hn ⟨i,j,hl,hr,hj,he,hle,hmin,hbad⟩)
    have ha := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr hu.le) h.pos.le
    rw [← h.inc ω i hi j hj, ← mul_assoc, mul_div_cancel₀ _ h.pos.ne'] at ha
    linarith only [ha, h.width i hi j hj]
  · intro r hr hmid z hz
    by_cases he : z ∈ U
    · exact hg r hr hmid z hz he
    · exact hd r hr hmid z hz he

end OracleCount.GridCone
