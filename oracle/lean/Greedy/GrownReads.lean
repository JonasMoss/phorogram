import Greedy.GrownCost

/-!
# Cuts and the counts at grid points

The transform by the distribution function makes the sample uniform, so its counts are those of
`nice_prob` (`uniform_law`, `reads_tal`). If all windows of G steps hold observations, both rules
offer a cut near every place that is not too close to an end (`rich_floor`, `rich_real`).
-/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised GrownNoise

variable {X : List ℝ} {A : Rule X} {l c r d e : Cut X} {f g : ℝ → ℝ} {b B K : ℝ} {τ : ℕ → ℝ}
  {n : ℕ}

/-- The sample after the transform. -/
def unif (f : ℝ → ℝ) (Y : Fin n → ℝ) : Fin n → ℝ := fun i => prim f (Y i)

theorem uniform_law (hf : Dens f g) (n : ℕ) :
    MeasurePreserving (unif f) (iidLaw (densLaw f) n) (iidLaw uniformTime n) := by
  have := hf.prob
  have hc : Continuous (prim f) :=
    intervalIntegral.continuous_primitive (fun a b => hf.cont.intervalIntegrable a b) 0
  refine ⟨measurable_pi_iff.mpr fun i => hc.measurable.comp (measurable_pi_apply i), ?_⟩
  have h1 : ∀ _ : Fin n, IsProbabilityMeasure ((densLaw f).map (prim f)) := fun _ =>
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance
  have h2 := Measure.pi_map_pi (μ := fun _ : Fin n => densLaw f) (f := fun _ => prim f)
    (fun _ => hc.measurable.aemeasurable)
  refine Eq.trans h2 ?_
  simp only [hf.map]
  rfl

theorem mem_unit (hf : Dens f g) (n : ℕ) :
    ∀ᵐ Y ∂iidLaw (densLaw f) n, ∀ i, Y i ∈ Icc (0:ℝ) 1 := by
  have := hf.prob
  refine ae_all_iff.mpr fun i => ?_
  refine (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae
    (p := fun x => x ∈ Icc (0:ℝ) 1) ?_
  have h1 : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), x ∈ Icc (0:ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Ioc_subset_Icc_self hx
  exact (withDensity_absolutelyContinuous _ _).ae_le h1

/-- The counts of the transformed sample, for a primitive that increases strictly on [0,1]. -/
theorem reads_strict (h : ∀ x y, 0 ≤ x → x < y → y ≤ 1 → prim f x < prim f y) (hn : 0 < n) {Y : Fin n → ℝ}
    (hY : Function.Injective Y) (hu : ∀ i, Y i ∈ Icc (0:ℝ) 1) : Reads f (List.ofFn Y) (tal (unif f Y)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e (i : ℕ) (hi : i ≤ n) : tal (unif f Y) i + i = n*leftCDF (unif f Y) ((i:ℝ)/n) := by
    simp only [tal, tally, min_eq_left hi]; ring
  have sum_le_sum' {p q : Fin n → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ i, p i → q i) :
      (∑ i, if p i then (1:ℝ) else 0) ≤ ∑ i, if q i then (1:ℝ) else 0 :=
    Finset.sum_le_sum fun i _ => by
      by_cases hp : p i
      · simp [hp, hpq i hp]
      · by_cases hq : q i <;> simp [hp, hq]
  have hlen : (List.ofFn Y).length = n := by simp
  refine ⟨fun i j hij hj => ?_, fun c i hi h0 h1 hc => ?_, fun c i hi h0 h1 hc => ?_⟩
  · rw [hlen] at hj
    rw [e i (hij.trans hj), e j hj]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sum_le_sum' fun k hk => ?_)
      hn'.le) hn'.le
    exact hk.trans_le (by gcongr)
  · rw [hlen] at hi hc
    rw [e i hi]
    have h2 := (cut_count hY c).1
    rw [le_div_iff₀ hn', mul_comm] at h2
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sum_le_sum' fun k hk => ?_) hn'.le) hn'.le) h2
    have h3 : (i:ℝ)/n ≤ prim f c.x := by rw [div_le_iff₀ hn']; linarith
    by_contra hneg
    have h5 : prim f (Y k) < i/n := hk
    rcases (not_lt.mp hneg).eq_or_lt with h4 | h4
    · rw [← h4] at h5; linarith
    · linarith [h _ _ h0 h4 (hu k).2]
  · rw [hlen] at hi hc
    rw [e i hi]
    have h2 := (cut_count hY c).2
    rw [div_le_iff₀ hn', add_mul, one_div, inv_mul_cancel₀ hn'.ne', mul_comm] at h2
    refine h2.trans (add_le_add_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sum_le_sum' fun k hk => ?_) hn'.le) hn'.le) _)
    have h3 : prim f c.x ≤ (i:ℝ)/n := by rw [le_div_iff₀ hn']; linarith
    change prim f (Y k) < i/n
    exact (h _ _ (hu k).1 hk h1).trans_le h3

theorem reads_tal (h : Shape f b B K) (hn : 0 < n) {Y : Fin n → ℝ} (hY : Function.Injective Y)
    (hu : ∀ i, Y i ∈ Icc (0:ℝ) 1) : Reads f (List.ofFn Y) (tal (unif f Y)) :=
  reads_strict (fun x y h0 hxy h1 => by
    have := h.prim_low h0 hxy.le h1
    have h4 := mul_pos h.pos (sub_pos.mpr hxy)
    linarith) hn hY hu

/-- p full windows hold at least pG/2 observations. -/
theorem full_windows {G : ℕ} (h : Full n G τ) (i p : ℕ) (hp : i+p*G ≤ n) :
    τ i - p*(G/2) ≤ τ (i+p*G) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have e : i+(p+1)*G = i+p*G+G := by ring
    rw [e] at hp ⊢
    have h1 := (abs_le.mp (h _ hp)).1
    have h2 := ih (by omega)
    push_cast; linarith

/-- The number of observations between two cuts at a distance. -/
theorem full_count (h : Shape f b B K) (hR : Reads f X τ) (hX : X ≠ []) {G : ℕ}
    (hF : Full X.length G τ) (h0 : 0 ≤ c.x) (hcd : c.x ≤ d.x) (h1 : d.x ≤ 1) (p : ℕ)
    (hp : (p:ℝ)*G + 1 ≤ X.length*b*(d.x-c.x)) : (c.k:ℝ) - 1 + p*G/2 ≤ d.k := by
  have hn : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
  have hF0 : 0 ≤ X.length*prim f c.x := by
    have := h.prim_low le_rfl h0 (hcd.trans h1)
    rw [prim_zero, sub_zero, sub_zero] at this
    exact mul_nonneg hn.le ((mul_nonneg h.pos.le h0).trans this)
  have a1 := mul_le_mul_of_nonneg_left (h.prim_low h0 hcd h1) hn.le
  have a2 : prim f d.x ≤ 1 := by
    have := h.prim_low (h0.trans hcd) h1 le_rfl
    rw [h.total] at this
    linarith [mul_nonneg h.pos.le (sub_nonneg.mpr h1)]
  have a3 : X.length*prim f d.x ≤ X.length := mul_le_of_le_one_right hn.le a2
  set i := ⌈X.length*prim f c.x⌉₊
  have i1 : X.length*prim f c.x ≤ i := Nat.le_ceil _
  have i2 : (i:ℝ) < X.length*prim f c.x + 1 := Nat.ceil_lt_add_one hF0
  have i3 : ((i+p*G : ℕ):ℝ) ≤ X.length*prim f d.x := by
    push_cast
    linarith
  have i4 : i+p*G ≤ X.length := by exact_mod_cast i3.trans a3
  have b1 := hR.high c i (by omega) h0 (hcd.trans h1) i1
  have b2 := hR.low d _ i4 (h0.trans hcd) h1 i3
  have b3 := full_windows hF i p i4
  push_cast at b2
  linarith

/-- Cuts at midpoints, least width w, least count k. -/
theorem rich_floor (h : Shape f b B K) (hR : Reads f X τ) (hX : X ≠ []) {G : ℕ} (hG : 3 ≤ G)
    (hF : Full X.length G τ) {w h₀ γ : ℝ} {k : ℕ} (hγ : (G:ℝ)+1 ≤ X.length*b*γ) (hw : w+γ ≤ h₀)
    (hk : 2*((k:ℝ)+2) + G + 1 ≤ X.length*b*h₀) : Rich (floorRule w k : Rule X) h₀ γ := by
  have hn : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
  have hbp := h.pos
  have hG' : (3:ℝ) ≤ G := by exact_mod_cast hG
  have hγ0 : 0 < γ := by
    by_contra hneg
    have := mul_nonneg (mul_pos hn hbp).le (sub_nonneg.mpr (not_lt.mp hneg))
    linarith
  have hh0 : 0 < h₀ := by
    by_contra hneg
    have := mul_nonneg (mul_pos hn hbp).le (sub_nonneg.mpr (not_lt.mp hneg))
    have : (0:ℝ) ≤ k := k.cast_nonneg
    linarith
  -- far apart cuts have k + 1 observations between them
  have far {c d : Cut X} (h0 : 0 ≤ c.x) (h1 : d.x ≤ 1) (hcd : h₀ ≤ d.x-c.x) : c.k + k + 1 ≤ d.k := by
    set p := ⌈2*((k:ℝ)+2)/G⌉₊
    have p1 : 2*((k:ℝ)+2) ≤ p*G := by
      rw [← div_le_iff₀ (by linarith)]; exact Nat.le_ceil _
    have p2 : (p:ℝ)*G ≤ 2*((k:ℝ)+2)+G := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 2*((k:ℝ)+2)/G by positivity)
      calc (p:ℝ)*G ≤ (2*((k:ℝ)+2)/G+1)*G := by gcongr
        _ = _ := by field_simp
    have := full_count h hR hX hF h0 (by linarith) h1 p (by
      have : X.length*b*h₀ ≤ X.length*b*(d.x-c.x) := by gcongr
      linarith)
    have : (c.k:ℝ) + k + 1 ≤ d.k := by linarith
    exact_mod_cast this
  have close {c d : Cut X} (h0 : 0 ≤ c.x) (h1 : d.x ≤ 1) (hcd : γ ≤ d.x-c.x) : c.k < d.k := by
    have := full_count h hR hX hF h0 (by linarith) h1 1 (by
      have : X.length*b*γ ≤ X.length*b*(d.x-c.x) := by gcongr
      push_cast; linarith)
    have : (c.k:ℝ) < d.k := by push_cast at this; linarith
    exact_mod_cast this
  intro l r z h0 h1 d1 d2
  have k1 := far (c := l) (d := cutAt X z) h0 (by change z ≤ 1; linarith) d1
  have k2 := far (c := cutAt X z) (d := r) (by change 0 ≤ z; linarith) h1 d2
  obtain ⟨d, hm, hi, hd⟩ := exists_midpoint (X := X) (l := l) (r := r) (t := z) (by linarith)
    (by linarith) (by omega) (by omega)
  have g1 : d.x-z < γ := by
    by_contra hneg
    have := close (c := cutAt X z) (d := d) (by change 0 ≤ z; linarith) (hi.2.le.trans h1)
      (not_lt.mp hneg)
    omega
  have g2 : z-d.x < γ := by
    by_contra hneg
    have := close (c := d) (d := cutAt X z) (h0.trans hi.1.le) (by change z ≤ 1; linarith)
      (not_lt.mp hneg)
    omega
  refine ⟨d, ⟨hi, hm, ⟨by linarith, by linarith⟩, by omega, by omega⟩, hd, ?_⟩
  rw [abs_le]; constructor <;> linarith

/-- Cuts at every real number, least width w. -/
theorem rich_real {w h₀ γ : ℝ} (hw : w ≤ h₀) (h₀0 : 0 < h₀) (hγ : 0 ≤ γ) :
    Rich (realRule w : Rule X) h₀ γ := by
  intro l r z _ _ d1 d2
  refine ⟨cutAt X z, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl, ?_⟩
  · change l.x < z; linarith
  · change z < r.x; linarith
  · change w ≤ z-l.x; linarith
  · change w ≤ r.x-z; linarith
  · change |z-z| ≤ γ; simpa using hγ

end GrownTree
