module

public import GridCounts.ConeSites
public import GridCounts.ConeDistant
import Mathlib.Tactic

/-!
# From one local test to every crossing lattice path

In oracle/notes/ratio-one-general.md, §3, Lemma 1, the test at b uses
two extra anchors on its buffers. These are needed for the guard proof
but are not made available to any competitor. Restrict only to the
actual lattice in the fitted interval inside [D,T].
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {a u b R D T t price : ℝ} {Y : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ}

private def shiftedSites (a u b A B : ℝ) := latticeSites (a-b) u ∩ Icc (A-b) (B-b)

private theorem translate_mem {z : ℝ} (hz : z ∈ latticeSites a u) (b : ℝ) :
    z-b ∈ latticeSites (a-b) u := by
  obtain ⟨i,rfl⟩ := hz
  exact ⟨i,by ring⟩

private theorem translate_path {F : ℝ → ℝ → ℝ} (hx : BestPath (latticeSites a u) F x n)
    (b : ℝ) :
    BestPath (shiftedSites a u b (x 0) (x n)) (fun y z => F (b+y) (b+z))
      (fun i => x i-b) n := by
  refine ⟨?_, fun i hi => sub_lt_sub_right (hx.inc i hi) _, ?_⟩
  · intro i hi
    exact ⟨translate_mem (hx.mem i hi) b,
      by linarith [hx.ordered (Nat.zero_le i) hi], by linarith [hx.ordered hi le_rfl]⟩
  · intro y m h0 hm hmem hinc
    have hmem' (j : ℕ) (hj : j ≤ m) : b+y j ∈ latticeSites a u := by
      obtain ⟨k,hk⟩ := (hmem j hj).1
      refine ⟨k,?_⟩
      rw [← hk]; ring
    have h := hx.best (fun i => b+y i) m (by simp [h0]) (by simp [hm]) hmem'
      (fun i hi => by linarith only [hinc i hi])
    simpa only [pathCost, add_sub_cancel] using h

/-- Translation of the linear target changes no bias terms. -/
private theorem translate_linear (hx : BestPath (latticeSites a u) (fee Y id price) x n)
    (b : ℝ) :
    BestPath (shiftedSites a u b (x 0) (x n)) (fee (shiftedPath Y b) id price)
      (fun i => x i-b) n := by
  apply (translate_path hx b).recost
  intro y _ z _ hyz
  have h : b+y < b+z := by linarith
  simp only [fee, energy, targetBias_id h, targetBias_id hyz, shiftedPath,
    add_sub_add_left_eq_sub, sub_sub_sub_cancel_right]

private theorem mem_local (hR : 0 < R) {z : ℝ} (hz : z ∈ latticeSites (a-b) u)
    (h : z ∈ Icc (-256) 257) : z ∈ localSites a u b R :=
  ⟨Or.inl hz, by linarith [h.1],by linarith [h.2]⟩

private theorem extend_spike {A B : ℝ} (e : ReferenceSpike (localSites a u b R) Y t)
    (hD : Distant Y (b-D) (T-D) R) (hR : 0 < R) (h0 : D ≤ A) (hT : B ≤ T)
    (ha : A ≤ b-256) (hb : b+257 ≤ B) :
    ReferenceSpike (shiftedSites a u b A B) Y t := by
  have ht := abs_le.mp e.centre
  refine ⟨⟨?_,e.centre,e.low,e.high,?_,?_,?_⟩,?_,?_⟩
  · refine ⟨e.site.1.resolve_right ?_,by linarith,by linarith⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl|rfl) <;> linarith
  · intro z hz hf
    refine e.buffer z (mem_local hR hz.1 ?_) hf
    rcases hf with h|h <;> constructor <;> linarith [h.1,h.2]
  · intro z hz hf
    exact e.floor z (mem_local hR hz.1 hf) hf
  · intro z hz hl hr
    exact e.wall z (mem_local hR hz.1 ⟨by linarith,by linarith⟩) hl hr
  · intro z hz hc
    exact e.cone z (mem_local hR hz.1 (by constructor <;> linarith [abs_le.mp hc])) hc
  · intro r hr hm z hz
    have hb' : r ∈ buffers := by
      rcases hm with h|h
      · left; constructor <;> linarith [abs_le.mp h]
      · right; constructor <;> linarith [abs_le.mp h]
    have hri : r ∈ Icc (-256 : ℝ) 257 := by
      rcases hb' with h|h <;> constructor <;> linarith [h.1,h.2]
    have hr' := mem_local hR hr.1 hri
    have comp (p : ℝ) (hp : p ∈ localSites a u b R) (hpf : p ∈ buffers) :
        |Y z - Y r| ≤ |Y z - Y p| + 1 := by
      linarith only [abs_sub_le (Y z) (Y p) (Y r), abs_sub (Y p) (Y r),
        e.buffer p hp hpf, e.buffer r hr' hb']
    rcases le_total z (-256-R) with hl|hl
    · have h := comp (-256) ⟨Or.inr (by simp),by linarith,by linarith⟩
        (.inl ⟨le_rfl, by norm_num⟩)
      linarith only [h,hD.1 z ⟨by linarith [hz.2.1],hl⟩,hri.1, neg_le_abs (z-r)]
    rcases le_total z (257+R) with hg|hg
    · exact e.guard _ hr' hm _ ⟨Or.inl hz.1,hl,hg⟩
    · have h := comp 257 ⟨Or.inr (by simp),by linarith,by linarith⟩
        (.inr ⟨by norm_num,le_rfl⟩)
      linarith only [h,hD.2 z ⟨hg,by linarith [hz.2.2]⟩,hri.2, le_abs_self (z-r)]

/-- If a nearest lattice site falls just outside the observation interval,
the nearer endpoint of the fitted path works instead. -/
private theorem shifted_dense {A B : ℝ} (hu : 0 < u) (hf : u ≤ 1/10^11)
    {p q : ℝ} (hp : p ∈ shiftedSites a u b A B) (hq : q ∈ shiftedSites a u b A B)
    (hl : p ≤ -256) (hr : 257 ≤ q) :
    ∀ z ∈ buffers, ∃ r ∈ shiftedSites a u b A B, |r-z| ≤ 1/10^11 := by
  intro z hz
  have hzi : z ∈ Icc (-256 : ℝ) 257 := by
    rcases hz with h|h <;> constructor <;> linarith [h.1,h.2]
  obtain ⟨r,hmem,he⟩ := lattice_dense (a-b) hu hf z
  rcases le_total r p with hl'|hl'
  · refine ⟨p,hp,abs_le.mpr ?_⟩
    constructor <;> linarith [hzi.1,abs_le.mp he]
  rcases le_total q r with hr'|hr'
  · refine ⟨q,hq,abs_le.mpr ?_⟩
    constructor <;> linarith [hzi.2,abs_le.mp he]
  exact ⟨r,⟨hmem,hp.2.1.trans hl',hr'.trans hq.2.2⟩,he⟩

/-- A successful local test forces a single common interior site on the
original lattice. The same site works simultaneously for all intervals
crossing the buffers and all prices in the stated range. -/
theorem ReferenceSpike.shift_knot
    (e : ReferenceSpike (localSites a u b R) (shiftedPath Y b) t)
    (hD : Distant (shiftedPath Y b) (b-D) (T-D) R) (hR : 0 < R)
    (hu : 0 < u) (hf : u ≤ 1/10^11) (hl : -(u/10^13) ≤ price) (hp : price ≤ 1/10^26)
    (hx : BestPath (latticeSites a u) (fee Y id price) x n)
    (hl0 : D ≤ x 0) (hr0 : x n ≤ T) (ha : x 0 ≤ b-256) (hb : b+257 ≤ x n) :
    ∃ k, 0 < k ∧ k < n ∧ x k = b+t := by
  have he := extend_spike e hD hR hl0 hr0 ha hb
  have h := translate_linear hx b
  have ha' : x 0-b ≤ -256 := by linarith
  have hb' : 257 ≤ x n-b := by linarith
  have hd := shifted_dense hu hf (h.mem 0 (Nat.zero_le n)) (h.mem n le_rfl) ha' hb'
  have hz : SmallDrift 0 := by
    refine ⟨rfl, fun z w => ?_⟩
    simp only [Pi.zero_apply, sub_zero, abs_zero]
    positivity
  have hs := he.stable hz
  rw [sub_zero] at hs
  have hq : NearLine id := by
    refine ⟨continuous_id, 1, abs_one, fun z w => ?_⟩
    simp only [id_eq, one_mul, sub_self, abs_zero]
    positivity
  obtain ⟨k,hk,hn,hkt⟩ := h.spike hs.1 hs.2 hq hd hu
    (fun y hy z hz => lattice_sep (a-b) hu y hy.1 z hz.1) hl hp ha' hb'
  exact ⟨k,hk,hn,by linarith only [hkt]⟩

private theorem SlopeOn.shift {A B s : ℝ} {f : ℝ → ℝ} (h : SlopeOn A B s f) (b : ℝ) :
    SlopeOn (A-b) (B-b) s (fun z => f (b+z)) := by
  have mem (z : ℝ) (hz : z ∈ Ioo (A-b) (B-b)) : b+z ∈ Ioo A B :=
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hd (z : ℝ) (hz : z ∈ Ioo (A-b) (B-b)) :
      HasDerivAt (fun z => f (b+z)) (deriv f (b+z)) z := by
    have hf := (h.diff.differentiableAt (isOpen_Ioo.mem_nhds (mem z hz))).hasDerivAt
    simpa only [Function.comp_def, mul_one] using
      hf.comp z ((hasDerivAt_id' z).const_add b)
  refine ⟨h.cont.comp (f := fun z => b+z) (by fun_prop) ?_,
    fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, ?_⟩
  · intro z hz
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  · intro z hz
    rw [(hd z hz).deriv]
    exact h.close _ (mem z hz)

/-- The same spike works for the integrated histogram loss. The derivative
and centering hypotheses are local to the fitted interval, so this also
allows different targets on different crossing intervals. -/
theorem ReferenceSpike.shift_histogram {M f q : ℝ → ℝ} {s : ℝ}
    (e : ReferenceSpike (localSites a u b R) (shiftedPath Y b) t)
    (hD : Distant (shiftedPath Y b) (b-D) (T-D) R) (hR : 0 < R)
    (hu : 0 < u) (hf : u ≤ 1/10^11) (hl : -(u/10^13) ≤ price) (hp : price ≤ 1/10^26)
    (hx : BestPath (latticeSites a u) (histogramFee M q price) x n)
    (hl0 : D ≤ x 0) (hr0 : x n ≤ T) (ha : x 0 ≤ b-256) (hb : b+257 ≤ x n)
    (hc : CentredOn (latticeSites a u ∩ Icc (x 0) (x n)) M f Y) (hs : |s| = 1)
    (hF : SlopeOn (x 0) (x n) s f) (hq : SlopeOn (x 0) (x n) s q) :
    ∃ k, 0 < k ∧ k < n ∧ x k = b+t := by
  have he := extend_spike e hD hR hl0 hr0 ha hb
  let S := shiftedSites a u b (x 0) (x n)
  have h : BestPath S (histogramFee (fun z => M (b+z)) (fun z => q (b+z)) price)
      (fun i => x i-b) n := by
    apply (translate_path hx b).recost
    intro y _ z _ _
    unfold histogramFee
    rw [add_sub_add_left_eq_sub,
      intervalIntegral.integral_comp_add_left
        (fun v => ((M (b+z)-M (b+y))/(z-y)-q v)^2) b]
  have mem (z : ℝ) (hz : z ∈ S) : b+z ∈ latticeSites a u ∩ Icc (x 0) (x n) := by
    obtain ⟨⟨i,hi⟩,h1,h2⟩ := hz
    exact ⟨⟨i,by rw [← hi]; ring⟩,by linarith,by linarith⟩
  have hm : CentredOn S (fun z => M (b+z)) (fun z => f (b+z)) (shiftedPath Y b) := by
    intro y hy z hz hyz
    rw [shiftedPath, shiftedPath, sub_sub_sub_cancel_right,
        intervalIntegral.integral_comp_add_left f b]
    exact hc _ (mem _ hy) _ (mem _ hz) (by linarith)
  have ha' : x 0-b ≤ -256 := by linarith
  have hb' : 257 ≤ x n-b := by linarith
  have hd := shifted_dense hu hf (h.mem 0 (Nat.zero_le n)) (h.mem n le_rfl) ha' hb'
  have hAB : x 0-b ≤ x n-b := by linarith
  obtain ⟨cf,df⟩ := (hF.shift b).extend hAB
  obtain ⟨cq,dq⟩ := (hq.shift b).extend hAB
  have h' := h.recost (G := histogramFee (fun z => M (b+z))
      (lineExtension (x 0-b) (x n-b) s (fun z => q (b+z))) price)
    (fun _ hy _ hz _ => (histogramFee_extend _ _ _ _ hy.2 hz.2).symm)
  obtain ⟨k,hk,hn,hkt⟩ := he.common_knot hd hu
    (fun y hy z hz => lattice_sep (a-b) hu y hy.1 z hz.1)
    (hm.extend inter_subset_right s) hs cf cq df dq hl hp h' ha' hb'
  exact ⟨k,hk,hn,by linarith only [hkt]⟩

end OracleCount.GridCone
