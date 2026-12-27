module
public import GridCounts.ConeTrial

/-! # Sampling the strict path event on a fine grid

Step 1 of Lemma 1 in oracle/notes/ratio-one-general.md. A single event
on the limiting path works for every positive omitted radius. The needed
accuracy of the approximation depends on the radius.
-/

open Set MeasureTheory Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- A reference event independent of the mesh and of the omitted radius.
Guards are only required on the specified window U. -/
structure StrictTube (U : Set ℝ) (W : ℝ → ℝ) (t : ℝ) : Prop where
  centre : |t-1/2| ≤ 1/10^12
  low : 1002/10^8 ≤ W t
  high : W t ≤ 1008/10^8
  buffer : ∀ z ∈ buffers, |W z| ≤ 1/10^20
  floor : ∀ z ∈ Icc (-256) 257, -(1/10^7) ≤ W z
  wall : ∀ z : ℝ, 1/10^11 < z → z < 1-1/10^11 → |z-1/2| ≤ 1/10^11 ∨ 13/2 ≤ W z
  cone : ∀ z : ℝ, |z-1/2| ≤ 1/10^11 → W t + 600002*|z-t| ≤ W z
  guard : ∀ r : ℝ, (|r+128| ≤ 1 ∨ |r-129| ≤ 1) →
    ∀ z ∈ U, |W z-W r| ≤ 31 + |z-r|

/-- The listed central sites include only points in the spike. The index
and distance implications allow for rounding at both ends. -/
structure TrialGrid (S U : Set ℝ) (g : ℕ → ℝ) (N M : ℕ) (κ : ℝ) : Prop where
  core : Icc (-256) 257 ⊆ U
  central : ∀ i ≤ N, g i ∈ S ∧ |g i-1/2| ≤ 1/10^11
  middle : ∀ i ≤ N, |g i-1/2| ≤ 2/10^12 → N ≤ 4*i ∧ 4*i ≤ 3*N
  far : ∀ i ≤ N, ∀ j ≤ N, M < Nat.dist i j → κ ≤ |g j-g i|

variable {S U : Set ℝ} {W Y : ℝ → ℝ} {g : ℕ → ℝ} {N M : ℕ} {κ η t : ℝ}

/-- Uniform approximation and one site approaching the continuous tip
suffice. No uniqueness of the discrete minimum is needed. -/
theorem StrictTube.sample (w : StrictTube U W t) (d : TrialGrid S U g N M κ)
    (he : η ≤ 1/10^20) (hk : 6*η ≤ 300001*κ)
    (hy : ∀ z ∈ S ∩ U, |Y z-W z| ≤ η)
    (ht : ∃ k ≤ N, W (g k) ≤ W t + η) :
    coarseTrial S U g N M Y := by
  have hc (i : ℕ) (hi : i ≤ N) : |Y (g i)-W (g i)| ≤ η := by
    obtain ⟨hs,hh⟩ := d.central i hi
    exact hy _ ⟨hs, d.core (by constructor <;> linarith [abs_le.mp hh])⟩
  obtain ⟨k,hk',hkt⟩ := ht
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (Finset.range (N+1)) (fun j => Y (g j))
    ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk')⟩
  have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hm (j : ℕ) (hj : j ≤ N) : Y (g i) ≤ Y (g j) :=
    hmin j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hu : Y (g i) ≤ W t + 2*η := by linarith [hm k hk', abs_le.mp (hc k hk')]
  have hlow := w.cone _ (d.central i hin).2
  have hi' := abs_le.mp (hc i hin)
  have hdist : 600002*|g i-t| ≤ 3*η := by linarith
  obtain ⟨hl,hr⟩ := d.middle i hin (by
    linarith only [hdist,he,abs_sub_le (g i) t (1/2), w.centre])
  refine ⟨?_, i,hl,hr,⟨(d.central i hin).1, (d.central i hin).2, ?_, ?_, ?_, ?_, ?_⟩, hm, ?_⟩
  · intro r hr ha z hz hzu
    have hru : r ∈ U := d.core (by
      rcases ha with h|h <;> constructor <;> linarith [abs_le.mp h])
    linarith only [he, hy z ⟨hz,hzu⟩, hy r ⟨hr,hru⟩, w.guard r ha z hzu,
      abs_sub_le (Y z) (W z) (Y r), abs_sub_le (W z) (W r) (Y r), abs_sub_comm (W r) (Y r)]
  · linarith only [hlow, hi', he, w.low, abs_nonneg (g i-t)]
  · linarith only [hu, he, w.high]
  · intro z hz hb
    have hzu : z ∈ U := d.core (by
      rcases hb with h|h <;> constructor <;> linarith [h.1,h.2])
    linarith only [he, hy z ⟨hz,hzu⟩, w.buffer z hb, abs_sub_abs_le_abs_sub (Y z) (W z)]
  · intro z hz hb
    linarith only [he, w.floor z hb, abs_le.mp (hy z ⟨hz,d.core hb⟩)]
  · intro z hz hl hr
    rcases w.wall z hl hr with hh|hh
    · exact Or.inl hh
    have hzu : z ∈ U := d.core ⟨by linarith, by linarith⟩
    exact Or.inr (by linarith only [he, hh, abs_le.mp (hy z ⟨hz,hzu⟩)])
  · intro j hj hfar
    linarith only [hu, hk, hdist, d.far i hin j hj hfar, abs_le.mp (hc j hj),
      w.cone _ (d.central j hj).2, abs_sub_le (g j) t (g i), abs_sub_comm t (g i)]

variable {Ω : Type*} {grids : ℕ → Set ℝ} {sites : ℕ → ℕ → ℝ}
  {size radius : ℕ → ℕ} {paths : ℕ → Ω → ℝ → ℝ} {ω : Ω}

def sampledTrial (grids : ℕ → Set ℝ) (U : Set ℝ) (sites : ℕ → ℕ → ℝ)
    (size radius : ℕ → ℕ) (paths : ℕ → Ω → ℝ → ℝ) (n : ℕ) : Set Ω :=
  {ω | coarseTrial (grids n) U (sites n) (size n) (radius n) (paths n ω)}

/-- For every fixed omitted radius, convergence on the window gives
eventual success on each path of the same strict event. -/
theorem StrictTube.eventually_sample (w : StrictTube U W t) (hk : 0 < κ)
    (hd : ∀ᶠ n in atTop, TrialGrid (grids n) U (sites n) (size n) (radius n) κ)
    (ht : ∀ δ > 0, ∀ᶠ n in atTop, ∃ j ≤ size n, |sites n j - t| < δ)
    (hc : ContinuousAt W t)
    (hy : TendstoUniformlyOn (fun n => paths n ω) W atTop U) :
    ∀ᶠ n in atTop, ω ∈ sampledTrial grids U sites size radius paths n := by
  let e := min (1/10^20) κ
  have hp : 0 < e := lt_min (by norm_num) hk
  obtain ⟨δ,hδ,hc'⟩ := Metric.continuousAt_iff.mp hc e hp
  filter_upwards [hd,ht δ hδ,Metric.tendstoUniformlyOn_iff.mp hy e hp] with n h₁ h₂ h₃
  refine w.sample (η := e) h₁ (min_le_left _ _) (by unfold e; linarith only [min_le_right (1/10^20) κ, hk]) ?_ ?_
  · intro z hz
    rw [abs_sub_comm]
    simpa only [Real.dist_eq] using (h₃ z hz.2).le
  · obtain ⟨j,hj,hjt⟩ := h₂
    rw [← Real.dist_eq] at hjt
    have h := hc' hjt
    rw [Real.dist_eq] at h
    exact ⟨j,hj,by linarith only [(abs_lt.mp h).2]⟩

/-- A strict event of mass above p gives the required coarse failure
bound 1-p for all sufficiently fine grids. The lower bound p can be
chosen before κ. Only the threshold on the grid depends on κ. -/
theorem coarse_probability [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} {p : ℝ} {limit : Ω → ℝ → ℝ}
    (hp : p < μ.real E) (hk : 0 < κ)
    (hd : ∀ᶠ n in atTop, TrialGrid (grids n) U (sites n) (size n) (radius n) κ)
    (ht : ∀ t : ℝ, |t-1/2| ≤ 1/10^12 → ∀ δ > 0, ∀ᶠ n in atTop,
      ∃ j ≤ size n, |sites n j - t| < δ)
    (hw : ∀ ω ∈ E, ∃ t, StrictTube U (limit ω) t ∧ ContinuousAt (limit ω) t)
    (hy : ∀ ω ∈ E, TendstoUniformlyOn (fun n => paths n ω) (limit ω) atTop U)
    (hm : ∀ n, MeasurableSet (sampledTrial grids U sites size radius paths n)) :
    ∀ᶠ n in atTop, μ.real (sampledTrial grids U sites size radius paths n)ᶜ ≤ 1-p := by
  let A := sampledTrial grids U sites size radius paths
  let B := fun n => {ω | ∀ k ≥ n, ω ∈ A k}
  have hb : Monotone B := fun _ _ hn _ h k hk' => h k (hn.trans hk')
  have hs : E ⊆ ⋃ n, B n := by
    intro ω hω
    obtain ⟨t,w,hc⟩ := hw ω hω
    exact mem_iUnion.mpr (eventually_atTop.mp
      (w.eventually_sample hk hd (ht t w.centre) hc (hy ω hω)))
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) hb)
  have hlt : p < μ.real (⋃ n, B n) := hp.trans_le (measureReal_mono hs)
  have hev : ∀ᶠ n in atTop, p < μ.real (B n) := hlim.eventually (lt_mem_nhds hlt)
  filter_upwards [hev] with n hn
  rw [measureReal_compl (hm n), probReal_univ]
  exact sub_le_sub_left (hn.le.trans (measureReal_mono (show B n ⊆ A n from
    fun _ h => h n le_rfl))) _

end OracleCount.GridCone
