module
public import Penalised.FastSlopeSumOffer
import Mathlib.Tactic

/-! Both cap conventions have identical suprema on the controlled event, even for unattained optima. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumCap
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumEnvelope ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumBounds SlopeSumFit SlopeSumMarked SlopeSumClip SlopeSumFree SlopeSumTrial SlopeSumTileSplit SlopeSumTileBound SlopeSumInsertion PressureValue OuterCode SlopeSumOffer
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {H : (ℝ × ℝ) → ℝ} {δ : ℝ}

def best (f : ℝ → ℝ) (α γ w h L K p v x : ℝ) (Y : Fin n → ℝ) :=
  SlopeSumOffer.value f α γ w h L K p v 0 x Y

theorem test (J : Site n k f α γ w h L p v x)
    (hD : Feasible w x (x+tileWidth h L) D)
    (hf : ∀ C, Feasible w x (x+tileWidth h L) C →
      h*(∑ e ∈ C, marked α p Y H e) ≤ h*(∑ e ∈ D, marked α p Y H e) + h) :
    Trial w x (x+tileWidth h L) 1 (marked α p Y H) D := by
  refine ⟨hD,fun C hC => ?_⟩
  apply le_of_mul_le_mul_left _ J.safe.small.1
  rw [mul_add,mul_one]
  exact hf C hC

theorem same (J : Site n k f α γ w h L p v x)
    (hc : Controlled f Y α γ w h L x (x+tileWidth h L) R M) (hM : M ≤ K) (hk : K ≤ L)
    (hm : ∀ e : ℝ × ℝ, x ≤ e.1 → e.2 ≤ x+tileWidth h L → h/L^6 < e.2-e.1 → |H e| ≤ L)
    (hD : Trial w x (x+tileWidth h L) 1 (marked α p Y H) D) :
    offer f α γ h L K p v 0 Y D = capped γ f h L p v α Y D := by
  have hp : p ∈ Icc 0 (2*L) := ⟨by linarith [J.price.1,J.safe.level],J.price.2⟩
  rw [offer,SlopeSumClip.expression]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hl,ht,hr⟩ := hD.feasible.1.proper e he
  have hq := (hc p hp H hm D hD e he).2.2
  rw [marked,marked,agrees J.safe J.tilt hk
    (show Bias.Inside e from ⟨J.left.trans hl,ht,hr.trans J.right⟩)
    (hq.trans (mul_le_mul_of_nonneg_left hM J.safe.small.1.le))]

theorem equal (J : Site n k f α γ w h L p v x)
    (hc : Controlled f Y α γ w h L x (x+tileWidth h L) R M) (hM : M ≤ K)
    (hk : K ∈ Icc (0:ℝ) L) :
    free f α γ w h L p v x Y = best f α γ w h L K p v x Y := by
  have hh := J.safe.small.1
  have hL := hk.1.trans hk.2
  unfold best
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨D,hD,hhit⟩ := SlopeSumFree.approx J Y (lt_min he hh)
    have ht : Trial w x (x+tileWidth h L) 1 (marked α p Y (mark γ f h L v Y)) D := by
      refine test J hD fun C hC => ?_
      rw [← SlopeSumClip.expression,← SlopeSumClip.expression]
      exact (SlopeSumFree.above J Y hC).trans (hhit.trans (add_le_add le_rfl (min_le_right ..)))
    rw [← same J hc hM hk.2 (fun _ _ _ _ => SlopeSumClip.bounded hL _ _ _ _ _ _) ht] at hhit
    exact hhit.trans (add_le_add (SlopeSumOffer.above J hk.1 0 Y hD) (min_le_left ..))
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨D,hD,hhit⟩ := SlopeSumOffer.approx J hk.1 0 Y (lt_min he hh)
  have ht : Trial w x (x+tileWidth h L) 1 (marked α p Y (reward γ f h L K v 0 Y)) D :=
    test J hD fun C hC => (SlopeSumOffer.above J hk.1 0 Y hC).trans
      (hhit.trans (add_le_add le_rfl (min_le_right ..)))
  rw [same J hc hM hk.2 (fun _ _ _ hz =>
    (SlopeSumOffer.long hk.1 J.tilt γ f 0 Y hz).trans hk.2) ht] at hhit
  exact hhit.trans (add_le_add (SlopeSumFree.above J Y hD) (min_le_left ..))

theorem zero (hL : 0 ≤ L) (f : ℝ → ℝ) (α γ w h K p x : ℝ) (Y : Fin n → ℝ) :
    free f α γ w h L p 0 x Y = best f α γ w h L K p 0 x Y := by
  have he (D) : capped γ f h L p 0 α Y D = offer f α γ h L K p 0 0 Y D := by
    simp [SlopeSumClip.expression,offer,marked,mark,reward,fee,min_eq_right hL,
      max_eq_right (neg_nonpos.mpr hL)]
  simp only [free,best,SlopeSumOffer.value,he]


/-- Both tilts vanish on short bins. Their total difference on any patch
therefore costs only a polynomial in L per unit tile length. -/
theorem patch (J : Site n k f α γ w h L p v x)
    (hk : K ∈ Icc (0:ℝ) L) (Y : Fin n → ℝ) (hD : Feasible w x (x+tileWidth h L) D) :
    |capped γ f h L p v α Y D - offer f α γ h L K p v 0 Y D| ≤ tileWidth h L * (2*L^7) := by
  let H := mark γ f h L v Y
  let F := reward γ f h L K v 0 Y
  have hh := J.safe.small.1
  have hl : 0 < L := by linarith [J.safe.level]
  have hs (e) (he : e ∈ D) :
      |h * marked α p Y H e - h * marked α p Y F e| ≤ (e.2-e.1)*(2*L^7) := by
    rw [← mul_sub,marked,marked,add_sub_add_left_eq_sub,abs_mul,abs_of_pos hh]
    rcases le_or_gt (e.2-e.1) (h/L^6) with he'|he'
    · obtain ⟨h₁,h₂⟩ := SlopeSumOffer.short hk.1 hl.le γ f v 0 Y he'
      unfold H F
      rw [h₁,h₂,neg_zero,sub_zero,abs_zero,mul_zero]
      exact mul_nonneg (sub_nonneg.mpr (hD.1.proper _ he).2.1.le) (by positivity)
    have h₁ : |H e| ≤ L := SlopeSumClip.bounded hl.le _ _ _ _ _ _
    have h₂ : |F e| ≤ L := (SlopeSumOffer.long hk.1 J.tilt _ _ _ _ he').trans hk.2
    have ht := (div_lt_iff₀ (by positivity : 0 < L^6)).mp he'
    exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add h₁ h₂)) hh.le).trans
      (by linarith only [mul_lt_mul_of_pos_right ht hl])
  rw [SlopeSumClip.expression,offer,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum hs).trans_eq ?_)
  rw [← Finset.sum_mul,SlopeSumOffer.length hh hl hD]

theorem gap (J : Site n k f α γ w h L p v x) (hk : K ∈ Icc (0:ℝ) L) (Y : Fin n → ℝ) :
    |free f α γ w h L p v x Y - best f α γ w h L K p v x Y| ≤ tileWidth h L * (2*L^7) := by
  apply abs_sub_le_iff.mpr
  constructor
  · rw [sub_le_iff_le_add]
    apply SlopeSumFree.below J
    intro D hD
    unfold best
    linarith only [(abs_le.mp (patch J hk Y hD)).2,SlopeSumOffer.above J hk.1 0 Y hD]
  rw [sub_le_iff_le_add]
  apply SlopeSumOffer.below J
  intro D hD
  linarith only [(abs_le.mp (patch J hk Y hD)).1,SlopeSumFree.above J Y hD]

end OracleCount.Penalised.Extreme.Fast.SlopeSumCap
