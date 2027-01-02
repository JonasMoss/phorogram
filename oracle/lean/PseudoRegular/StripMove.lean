module

public import PseudoRegular.StripPersist
public import PseudoRegular.ThinGap
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open scoped Topology
open TopologicalSpace
local notation "I" => unitInterval
local notation "Path" => C(unitInterval, ℝ)

structure StableZeros (X : Path) : Prop where
  cont : ContinuousAt pathZerosK X
  many : pathZeros X = ∅ ∨ sInf (pathZeros X) < sSup (pathZeros X)
  four : NoFour (pathZeros X)
  ends : SafeEnds (pathZeros X)
  persist : ∀ k, chainPersistence k X

variable {α : Type*} {l : Filter α} {v : α → Path} {X : Path}
    {ε x c : ℝ} {k n : ℕ} {u : Fin (k+1) → ℝ}

def TendsSmall (v : α → Path) (l : Filter α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, smallShift ε (v i)

theorem TendsSmall.uniform (h : TendsSmall v l) : Tendsto v l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h _ (half_pos he)] with i hi
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ (half_lt_self he)
  exact (ContinuousMap.norm_le _ (half_pos he).le).mpr fun t => by
    rw [Real.norm_eq_abs]; exact hi.1 t

theorem StableZeros.lim (h : StableZeros X) (hv : TendsSmall v l) :
    Tendsto (fun i => pathZerosK (X - v i)) l (𝓝 (pathZerosK X)) := by
  apply h.cont.tendsto.comp (f := fun i => X - v i)
  simpa using (tendsto_const_nhds (x := X)).sub hv.uniform

theorem StableZeros.span (h : StableZeros X) (hx : x ∈ pathZeros X) :
    sInf (pathZeros X) < sSup (pathZeros X) :=
  h.many.resolve_left (ne_empty_iff_nonempty.mpr ⟨_,hx⟩)

theorem StableZeros.point (h : StableZeros X) (hv : TendsSmall v l)
    (hx : x ∈ pathZeros X) (he : 0 < ε) :
    ∀ᶠ i in l, ∃ y ∈ pathZeros (X-v i), |y-x| < ε ∧
      (x = sInf (pathZeros X) → y = sInf (pathZeros (X-v i))) ∧
      (x = sSup (pathZeros X) → y = sSup (pathZeros (X-v i))) := by
  have hl := h.lim hv
  have ha := hl.eventually (eventually_nonempty_compacts (K := pathZerosK X) ⟨_,hx⟩)
  by_cases h1 : x = sInf (pathZeros X)
  · have hn := (h.span hx).ne
    have ht := continuous_sInf_compacts.continuousAt.tendsto.comp hl
    filter_upwards [ha,Metric.tendsto_nhds.mp ht ε he] with i hi hm
    rw [Real.dist_eq] at hm
    exact ⟨_,(pathZeros_isCompact _).sInf_mem hi,by rwa [h1],fun _ => rfl,
      fun h2 => (hn (h1.symm.trans h2)).elim⟩
  by_cases h2 : x = sSup (pathZeros X)
  · have ht := continuous_sSup_compacts.continuousAt.tendsto.comp hl
    filter_upwards [ha,Metric.tendsto_nhds.mp ht ε he] with i hi hm
    rw [Real.dist_eq] at hm
    exact ⟨_,(pathZeros_isCompact _).sSup_mem hi,by rwa [h2],fun he => (h1 he).elim,fun _ => rfl⟩
  have hm : pathZerosK X ∈ {K : Compacts ℝ | ((K : Set ℝ) ∩ Metric.ball x ε).Nonempty} :=
    ⟨x,hx,Metric.mem_ball_self he⟩
  filter_upwards [hl.eventually
    ((Compacts.isOpen_inter_nonempty_of_isOpen Metric.isOpen_ball).eventually_mem hm)] with i hi
  obtain ⟨y,hy,he⟩ := hi
  exact ⟨y,hy,by simpa only [Metric.mem_ball,Real.dist_eq] using he,
    fun he => (h1 he).elim,fun he => (h2 he).elim⟩

theorem PairStrip.move (hu : PairStrip (pathZeros X) u)
    (h : StableZeros X) (hv : TendsSmall v l) (he : 0 < ε) :
    ∀ᶠ i in l, ∃ w : Fin (k+1) → ℝ, PairStrip (pathZeros (X-v i)) w ∧
      (∀ j, |w j-u j| < ε) ∧ |stripCost w - stripCost u| < ε ∧
      (u 0 = sInf (pathZeros X) → w 0 = sInf (pathZeros (X-v i))) ∧
      (u (Fin.last k) = sSup (pathZeros X) → w (Fin.last k) = sSup (pathZeros (X-v i))) := by
  by_cases hk : k = 0
  · subst k
    filter_upwards [h.point hv (hu.hit 0) he] with i hi
    obtain ⟨y,hy,h1,h2,h3⟩ := hi
    refine ⟨fun _ => y,⟨fun i => Fin.elim0 i,fun _ => hy,fun i => Fin.elim0 i⟩,
      fun j => ?_,by simpa [stripCost] using he,h2,h3⟩
    rwa [show j = 0 by omega]
  obtain ⟨hl,hr⟩ := hu.interior h.ends hk
  obtain ⟨η,hη,ht⟩ := hu.persist hk h.ends (h.persist k) he
  filter_upwards [hv _ hη] with i hi
  obtain ⟨w,hw,hw',hc⟩ := ht _ hi
  exact ⟨w,hw,hw',hc,fun he => (hl.ne' he).elim,fun he => (hr.ne he).elim⟩

theorem join_cube_close {y z : ℝ} (h : y < z) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ a b : ℝ, |a-y| < δ → |b-z| < δ →
      a < b ∧ |(b-a)^3/12 - (z-y)^3/12| < ε := by
  have hc : Continuous (fun t : ℝ => t^3/12) := by fun_prop
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := z-y)) ε he
  refine ⟨min ε (min (r/2) ((z-y)/2)), by have := sub_pos.mpr h; positivity,
    min_le_left _ _,fun a b h1 h2 => ?_⟩
  simp only [lt_min_iff,abs_lt] at h1 h2
  have h3 : dist (b-a) (z-y) < r := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  exact ⟨by linarith,by simpa only [Real.dist_eq] using hr' h3⟩


/-- Move a tail of a priced trace. Its right endpoint must always be
the last zero. Its left endpoint moves freely unless it is the first
zero. Single bins connect the independently displaced chains. -/
theorem ThinTrace.move_runs (h : StableZeros X) (hv : TendsSmall v l)
    (hx : x ∈ pathZeros X) (ht : ThinTrace true (pathZeros X) n x (sSup (pathZeros X)) c)
    (he : 0 < ε) :
    ∀ᶠ i in l, ∃ a ∈ pathZeros (X-v i), |a-x| < ε ∧
      (x = sInf (pathZeros X) → a = sInf (pathZeros (X-v i))) ∧
      ∃ m ≤ n, ∃ b : ℝ, |b-c| < ε ∧
        ThinTrace true (pathZeros (X-v i)) m a (sSup (pathZeros (X-v i))) b := by
  induction n using Nat.strong_induction_on generalizing x c ε with
  | _ n ih =>
    obtain ⟨k,u,hk,hu,rfl,hd⟩ := ht.strip h.four hx
    rcases hd with ⟨h1,h2⟩|⟨z,m,hz,hz',hm,hr⟩
    · filter_upwards [hu.move h hv he] with i hi
      obtain ⟨w,hw,h1',h2',hl,hr⟩ := hi
      refine ⟨w 0,hw.hit 0,h1' 0,hl,k,hk,stripCost w,?_,?_⟩
      · rwa [sub_eq_zero.mp h2]
      rw [← hr h1]
      exact hw.trace
    have hp : 0 < ε/3 := by positivity
    obtain ⟨δ,hδ,hle,ha⟩ := join_cube_close hz hp
    filter_upwards [hu.move h hv hδ,ih m (by omega) hz' hr hδ] with i h1 h2
    obtain ⟨w,hw,hw',hwc,hl,_⟩ := h1
    obtain ⟨a,ha',ha'',_,m',hm',b,hb,htr⟩ := h2
    obtain ⟨h3,h4⟩ := ha _ _ (hw' (Fin.last k)) ha''

    let p := w (Fin.last k)
    have hsingle : ThinTrace true (pathZeros (X-v i)) 1 p a ((a-p)^3/12) := by
      refine ⟨a,a-p,ThinStride.single true (hw.hit _) ha' h3.le,?_⟩
      exact ⟨rfl,by ring⟩
    refine ⟨w 0,hw.hit 0,(hw' 0).trans_le (by linarith),hl,k+1+m',by omega,
      _,?_,(hw.trace.join hsingle).join htr⟩
    rw [abs_lt] at hb hwc h4 ⊢
    unfold p
    constructor <;> linarith

end OracleCount.PseudoRegular
