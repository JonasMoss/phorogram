module
public import Penalised.FastRawSmooth
public import Penalised.FastRawClip
import Mathlib.Tactic

/-! Bins touching a successful unit tile are short or lie
strictly inside the slope with approximately the target width. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EndpointWindow
open Set Filter Topology MeasureTheory Real ScanSampleRate RawSmooth RawLattice
open GeneralPilot HaarRisk ScanPooled

def Regular (r : ℝ → ℝ) (p q h L η : ℝ) (e : ℝ × ℝ) : Prop :=
  h/L^6 < e.2-e.1 →
    p < e.1 ∧ e.2 < q ∧ ∃ y ∈ Icc p q, (∃ x ∈ Icc e.1 e.2, |x-y| ≤ h) ∧
      |(e.2-e.1)/h-r y| ≤ η

variable {N : ℕ → ℕ} {V Y W z : ℕ → ℝ} {f F r : ℝ → ℝ}
  {p q α b U s T M β R η h L B y : ℝ}

theorem regular {e : ℝ × ℝ} {x : ℝ} (hh : 0 < h)
    (hy : y ∈ Icc p q) (hl : p+B*h ≤ y) (hu : y+h*1+B*h ≤ q)
    (hx : x ∈ Icc e.1 e.2) (ht : x ∈ Icc y (y+h*1))
    (hr : r y ≤ R) (hb : R+η ≤ B)
    (hw : h/L^6 < e.2-e.1 → |(e.2-e.1)/h-r y| < η) :
    Regular r p q h L η e := by
  intro hd
  have hlt := hw hd
  have hle : (e.2-e.1)/h < B := by linarith only [(abs_lt.mp hlt).2,hr,hb]
  have hwidth := (div_lt_iff₀ hh).mp hle
  refine ⟨by linarith only [hwidth,hx.2,ht.1,hl],by linarith only [hwidth,hx.1,ht.2,hu],
    y,hy,⟨x,hx,?_⟩,hlt.le⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith only [ht.2]

theorem relative (reg : Regime atTop N V Y W)
    (hz : Tendsto (fun i => z i / V i) atTop (𝓝 1)) :
    Tendsto (fun i => (z i - V i)/V i) atTop (𝓝 0) := by
  have h := hz.sub_const 1
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [reg.level.eventually (eventually_gt_atTop 0)] with i hi
  rw [sub_div,div_self hi.ne']

theorem uniform (reg : Regime atTop N V Y W)
    (hz : Tendsto (fun i => z i / V i) atTop (𝓝 1))
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (hη : η ∈ Ioc (0:ℝ) 1)
    (piece : Piece f F p q b U s T M β)
    (hr : ∀ y ∈ Icc p q, 0 < r y ∧ r y ≤ R ∧ (F y)^2/ext f y*(r y)^3 = 6) :
    ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ k ∈ eligible (Y i) 1 0 p q B,
      ∃ E : Set (Fin (N i) → ℝ), (data f (N i)).real E ≤ C/(V i)^6 ∧
        ∀ X ∉ E, ∀ D, NearMax (W i) 1 (criterion α (z i) X) D → ∀ e ∈ D,
        ∀ x ∈ Icc e.1 e.2,
        x ∈ Icc (RawClip.a (Y i) 1 0 p k) (RawClip.b (Y i) 1 0 q k) →
        Regular r p q (Y i) (V i) η e := by
  obtain ⟨_,_,P,hP,hgeo⟩ := ShapeSpacing.uniform reg (relative reg hz)
    ha hb hu hs hf.dens hfu hT hM hβ hR hη.1
  let A := P+3*R
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨_,_,C,hC,hsite⟩ := hgeo (2*A+1) (by positivity)
  refine ⟨A+1,by positivity,C,hC,?_⟩
  filter_upwards [reg.pos,hsite] with i hh hi k hk
  let y := EventPhase.origin (Y i) 1 0 k
  let l := y - A * Y i
  let u := y + Y i*1 + A*Y i
  have hk' := (mem_eligible.mp hk).2
  have hl : p < l := by unfold l y; linarith only [hk'.1,hh]
  have hu' : u < q := by unfold u y; linarith only [hk'.2,hh]
  have ha₁ := mul_le_mul_of_nonneg_right (show 3*R ≤ A by unfold A; linarith) hh.le
  have ha₂ := mul_le_mul_of_nonneg_right (show P ≤ A by unfold A; linarith) hh.le
  obtain ⟨hst,sm,_⟩ := piece.localize hb hβ hh zero_lt_one le_rfl hl hu'
    (show l ≤ y-3*R*Y i from sub_le_sub_left ha₁ _) (add_le_add_right ha₁ _) hR
  have hy := Icc_subset_Icc hl.le hu'.le sm.base
  obtain ⟨hr₁,hr₂,hr₃⟩ := hr _ hy
  obtain ⟨E,_,he,hg⟩ := hi.2 l u (piece.left.trans hl.le) (sm.base.1.trans sm.base.2)
    (hu'.le.trans piece.right) (by unfold u l; linarith only) hst sm.lip
  rw [hf.law_ext] at he
  refine ⟨E,he,fun X hx D hd e hD x hx' ht => ?_⟩
  obtain ⟨ha',hb'⟩ := RawClip.eligible_eq hk' hh (by positivity)
  rw [ha',hb'] at ht
  change x ∈ Icc y (y+Y i*1) at ht
  refine regular hh hy hk'.1 hk'.2 hx' ht hr₂
    (by unfold A; linarith only [hη.2,hP,hR]) (fun h => ?_)
  exact ((hg X hx).2 le_rfl hd).2 sm hr₁ hr₂ hr₃ _ _ hD h x hx'
    (by unfold l; linarith only [ht.1,ha₂]) (by unfold u; linarith only [ht.2,ha₂])

end OracleCount.Penalised.Extreme.Fast.EndpointWindow
