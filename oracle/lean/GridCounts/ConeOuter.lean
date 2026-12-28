module

public import GridCounts.ConeTube
public import PseudoRegular.SegmentLaw
import Mathlib.Tactic

/-!
# Three continuous windows for the guard event

For oracle/notes/ratio-one-general.md, §3, Lemma 1. The central event
uses only a fixed window. Each exterior condition uses displacements
from its endpoint adjacent to that window.
-/

open MeasureTheory ProbabilityTheory Set OracleCount.PseudoRegular
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)

def leftGuard (d : ℝ) : Set Path :=
  {x | ∀ v : unitInterval, |x v - x 1| ≤ 20 + d*(1-v.val)}

def rightGuard (d : ℝ) : Set Path :=
  {x | ∀ v : unitInterval, |x v| ≤ 20 + d*v.val}

theorem leftGuard_closed (d : ℝ) : IsClosed (leftGuard d) := by
  simp only [leftGuard, ofPred_forall]
  exact isClosed_iInter fun v => isClosed_le (by fun_prop) continuous_const

theorem rightGuard_closed (d : ℝ) : IsClosed (rightGuard d) := by
  simp only [rightGuard, ofPred_forall]
  exact isClosed_iInter fun v => isClosed_le (by fun_prop) continuous_const

def clamped : ℝ → unitInterval := projIcc 0 1 zero_le_one

/-- On the central window convert the normalized sample times back to
[-256,257], subtracting the height at coordinate zero. -/
def centerPath (x : Path) (z : ℝ) :=
  x (clamped ((z+256)/513)) - x (clamped (256/513))

def centerTube : Set Path :=
  {x | ∃ t, StrictTube (Icc (-256) 257) (centerPath x) t}


private theorem center_cont {α : Type*} [TopologicalSpace α]
    {x : α → Path} {z : α → ℝ} (hx : Continuous x) (hz : Continuous z) :
    Continuous (fun p => centerPath (x p) (z p)) := by
  have hc : Continuous clamped := continuous_projIcc
  unfold centerPath
  fun_prop

/-- Although the location of the cone is existentially quantified, it
ranges over a compact interval. Each individual constraint is closed. -/
theorem centerTube_closed : IsClosed centerTube := by
  let E := {p : Path × unitInterval | StrictTube (Icc (-256) 257) (centerPath p.1) p.2.val}
  have hE : IsClosed E := by
    apply IsSeqClosed.isClosed
    intro u p hu hp
    have test (f g : Path × unitInterval → ℝ) (hf : Continuous f) (hg : Continuous g)
        (h : ∀ j, f (u j) ≤ g (u j)) : f p ≤ g p :=
      (isClosed_le hf hg).isSeqClosed h hp
    have hval : Continuous (fun p : Path × unitInterval => centerPath p.1 p.2.val) :=
      center_cont continuous_fst (continuous_subtypeVal.comp continuous_snd)
    have hz (z : ℝ) : Continuous (fun p : Path × unitInterval => centerPath p.1 z) :=
      center_cont continuous_fst continuous_const
    change ∀ j, StrictTube _ _ _ at hu
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact test (fun p => |p.2.val-1/2|) (fun _ => 1/10^12) (by fun_prop)
        continuous_const (fun j => (hu j).centre)
    · exact test _ _ continuous_const hval (fun j => (hu j).low)
    · exact test _ _ hval continuous_const (fun j => (hu j).high)
    · intro z hb
      exact test _ _ (hz z).abs continuous_const (fun j => (hu j).buffer z hb)
    · intro z hb
      exact test _ _ continuous_const (hz z) (fun j => (hu j).floor z hb)
    · intro z hl hr
      by_cases he : |z-1/2| ≤ 1/10^11
      · exact Or.inl he
      exact Or.inr (test _ _ continuous_const (hz z)
        (fun j => ((hu j).wall z hl hr).resolve_left he))
    · intro z hc
      exact test _ _ (hval.add (show Continuous
        (fun p : Path × unitInterval => 600002*|z-p.2.val|) by fun_prop))
        (hz z) (fun j => (hu j).cone z hc)
    · intro r hr z hb
      exact test _ _ ((hz z).sub (hz r)).abs continuous_const (fun j => (hu j).guard r hr z hb)
  have he : centerTube = Prod.fst '' E := by
    ext x
    constructor
    · rintro ⟨t,ht⟩
      have ht' : t ∈ unitInterval := by
        constructor <;> linarith [abs_le.mp ht.centre]
      exact ⟨(x,⟨t,ht'⟩),ht,rfl⟩
    · rintro ⟨⟨x,t⟩,ht,rfl⟩
      exact ⟨t.val,ht⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace E hE

private theorem ref_buffer {r : ℝ} (hr : |r+128| ≤ 1 ∨ |r-129| ≤ 1) : r ∈ buffers := by
  rcases hr with h|h
  · left; constructor <;> linarith [abs_le.mp h]
  · right; constructor <;> linarith [abs_le.mp h]

private theorem in_core {r : ℝ} (hr : r ∈ buffers) : r ∈ Icc (-256) 257 := by
  rcases hr with h|h <;> constructor <;> linarith [h.1,h.2]

private theorem core_congr {X Y : ℝ → ℝ} (he : EqOn X Y (Icc (-256) 257))
    {t : ℝ} (hx : StrictTube (Icc (-256) 257) X t) :
    StrictTube (Icc (-256) 257) Y t := by
  have ht : t ∈ Icc (-256 : ℝ) 257 := by
    constructor <;> linarith [abs_le.mp hx.centre]
  refine ⟨hx.centre, he ht ▸ hx.low, he ht ▸ hx.high, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [← he (in_core hz)]
    exact hx.buffer z hz
  · intro z hz
    rw [← he hz]
    exact hx.floor z hz
  · intro z hl hr
    rw [← he (show z ∈ Icc (-256) 257 by constructor <;> linarith)]
    exact hx.wall z hl hr
  · intro z hz
    have hz' : z ∈ Icc (-256 : ℝ) 257 := by constructor <;> linarith [abs_le.mp hz]
    rw [← he ht, ← he hz']
    exact hx.cone z hz
  · intro r hr z hz
    rw [← he (in_core (ref_buffer hr)), ← he hz]
    exact hx.guard r hr z hz

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private theorem center_shift (h : IsBrownianReal W P) (A : ℝ) :
    ∀ᵐ ω ∂P, windowMk h (-256-A) 513 ω ∈ centerTube ↔
      ∃ t, StrictTube (Icc (-256) 257)
        (fun z => W (z-A).toNNReal ω - W (-A).toNNReal ω) t := by
  filter_upwards [windowMk_ae h (-256-A) 513] with ω hw
  have he : EqOn (centerPath (windowMk h (-256-A) 513 ω))
      (fun z => W (z-A).toNNReal ω - W (-A).toNNReal ω) (Icc (-256) 257) := by
    intro z hz
    have hz' : (z+256)/513 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [hz.1,hz.2]
    have h0 : (256:ℝ)/513 ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
    simp only [centerPath, hw, clamped, projIcc_of_mem _ hz', projIcc_of_mem _ h0,
      show -256-A+513*((z+256)/513) = z-A by ring,
      show -256-A+513*(256/513) = -A by ring, sub_sub_sub_cancel_right]
  exact exists_congr fun _ => ⟨core_congr he, core_congr he.symm⟩

/-- Recognize the fixed central event directly on a Brownian path. -/
theorem centerTube_ae (h : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, windowMk h 0 513 ω ∈ centerTube ↔
      ∃ t, StrictTube (Icc (-256) 257)
        (fun z => W (z-(-256)).toNNReal ω - W (-(-256:ℝ)).toNNReal ω) t := by
  simpa only [sub_self] using center_shift h (-256)

/-- Both boundary heights and every reference height are in the flat
buffers. Thus displacements from each boundary suffice for the guards. -/
theorem StrictTube.extend {A B t : ℝ} {Y : ℝ → ℝ}
    (h : StrictTube (Icc (-256) 257) Y t)
    (hl : ∀ z ∈ Icc A (-256), |Y z - Y (-256)| ≤ 20 + (-256-z))
    (hr : ∀ z ∈ Icc 257 B, |Y z - Y 257| ≤ 20 + (z-257)) :
    StrictTube (Icc A B) Y t := by
  refine ⟨h.centre,h.low,h.high,h.buffer,h.floor,h.wall,h.cone,?_⟩
  intro r ref z hz
  have hb := ref_buffer ref
  have hrc := in_core hb
  have comp (p : ℝ) (hp : p ∈ buffers) :
      |Y z - Y r| ≤ |Y z - Y p| + 1 := by
    linarith only [abs_sub_le (Y z) (Y p) (Y r), abs_sub (Y p) (Y r),
      h.buffer p hp, h.buffer r hb]
  rcases le_total z (-256) with h'|h'
  · have h₁ := comp (-256) (.inl ⟨le_rfl, by norm_num⟩)
    linarith only [h₁, hl z ⟨hz.1,h'⟩, hrc.1, neg_le_abs (z-r)]
  rcases le_total z 257 with h''|h''
  · exact h.guard r ref z ⟨h',h''⟩
  · have h₁ := comp 257 (.inr ⟨by norm_num,le_rfl⟩)
    linarith only [h₁, hr z ⟨h'',hz.2⟩, hrc.2, le_abs_self (z-r)]

private theorem unit_time {d s : ℝ} (hd : 0 < d) (hs : s ∈ Icc 0 d) :
    ∃ v : unitInterval, d*v.val = s :=
  ⟨⟨s/d, div_nonneg hs.1 hd.le, (div_le_one hd).mpr hs.2⟩, mul_div_cancel₀ s hd.ne'⟩

/-- Join the central event to the two exterior guard events. All three
are expressed in the coordinates of their own Brownian windows. -/
theorem outer_ae (h : IsBrownianReal W P) {A B : ℝ} (hA : A < -256) (hB : 257 < B) :
    ∀ᵐ ω ∂P, windowMk h 0 (-256-A) ω ∈ leftGuard (-256-A) →
      windowMk h (-256-A) 513 ω ∈ centerTube →
      windowMk h (-256-A+513) (B-257) ω ∈ rightGuard (B-257) →
      ∃ t, StrictTube (Icc A B)
        (fun z => W (z-A).toNNReal ω - W (-A).toNNReal ω) t := by
  filter_upwards [windowMk_ae h 0 (-256-A), center_shift h A,
    windowMk_ae h (-256-A+513) (B-257)] with ω hw₁ hw₂ hw₃ hl hc hr
  obtain ⟨t,ht⟩ := hw₂.mp hc
  refine ⟨t,ht.extend ?_ ?_⟩
  · intro z hz
    obtain ⟨v,hv⟩ := unit_time (sub_pos.mpr hA)
      (show z-A ∈ Icc 0 (-256-A) by constructor <;> linarith [hz.1,hz.2])
    have hv' : (-256-A)*(1-v.val) = -256-z := by linarith
    have he := hl v
    simpa only [hw₁, zero_add, hv, hv', show (1 : unitInterval).val = 1 by rfl, mul_one,
      sub_sub_sub_cancel_right] using he
  · intro z hz
    obtain ⟨v,hv⟩ := unit_time (sub_pos.mpr hB)
      (show z-257 ∈ Icc 0 (B-257) by constructor <;> linarith [hz.1,hz.2])
    have he := hr v
    rw [hw₃] at he
    simpa only [hv, show -256-A+513 = 257-A by ring,
      show 257-A + (z-257) = z-A by ring, sub_sub_sub_cancel_right] using he

end OracleCount.GridCone
