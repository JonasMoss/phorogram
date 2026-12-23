module

public import H1Counts.Pack
public import Count.BlockFrequency

/-! Many good blocks whose crossings avoid a small set of grid cells. The set
of cells is deterministic and may depend on n. Blocks in which the set is not
small are discarded, and there are few of them. -/

open MeasureTheory Set ProbabilityTheory Real Filter
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

variable {n G : ℕ} {T A L p d γ η β δ : ℝ} {I : Finset ℕ}

/-- The cells of I in the time coordinate of the window that starts at p. -/
def cellTimes (T : ℝ) (G : ℕ) (I : Finset ℕ) (p d : ℝ) : Set ℝ :=
  ⋃ k ∈ I, Ico ((T*cdf ((k:ℝ)/G) - p)/d) ((T*cdf (((k+1:ℕ):ℝ)/G) - p)/d)

theorem cellTimes_meas : MeasurableSet (cellTimes T G I p d) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico

theorem cellTimes_weight : Weight (ind (cellTimes T G I p d)) := by
  let a (k : ℕ) := (T*cdf ((k:ℝ)/G) - p)/d
  let b (k : ℕ) := (T*cdf (((k+1:ℕ):ℝ)/G) - p)/d
  constructor
  · intro t; unfold ind; by_cases ht : t ∈ cellTimes T G I p d <;> simp [ht]
  · refine ((I.image a ∪ I.image b).finite_toSet.countable).mono fun t ht => ?_
    by_contra hno
    apply ht
    have h1 : ∀ᶠ s in nhds t, ∀ k ∈ I, (s ∈ Ico (a k) (b k) ↔ t ∈ Ico (a k) (b k)) := by
      refine (Filter.eventually_all_finset I).mpr fun k hk => ?_
      have ha : t ≠ a k := fun e => hno (by
        rw [e]; exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)))
      have hb : t ≠ b k := fun e => hno (by
        rw [e]; exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)))
      have h2 : ∀ᶠ s in nhds t, (a k ≤ s ↔ a k ≤ t) := by
        rcases lt_or_gt_of_ne ha with h|h
        · filter_upwards [Iio_mem_nhds h] with s hs
          exact ⟨fun h' => absurd h' (not_le.mpr hs),fun h' => absurd h' (not_le.mpr h)⟩
        · filter_upwards [Ioi_mem_nhds h] with s hs
          exact ⟨fun _ => h.le,fun _ => (mem_Ioi.mp hs).le⟩
      have h3 : ∀ᶠ s in nhds t, (s < b k ↔ t < b k) := by
        rcases lt_or_gt_of_ne hb with h|h
        · filter_upwards [Iio_mem_nhds h] with s hs
          exact ⟨fun _ => h,fun _ => hs⟩
        · filter_upwards [Ioi_mem_nhds h] with s hs
          exact ⟨fun h' => absurd h' (not_lt.mpr (mem_Ioi.mp hs).le),
            fun h' => absurd h' (not_lt.mpr h.le)⟩
      filter_upwards [h2,h3] with s hs hs'
      exact and_congr hs hs'
    refine (continuousAt_const (y := ind (cellTimes T G I p d) t)).congr ?_
    filter_upwards [h1] with s hs
    have : s ∈ cellTimes T G I p d ↔ t ∈ cellTimes T G I p d := by
      simp only [cellTimes,mem_iUnion,exists_prop]
      exact exists_congr fun k => and_congr_right fun hk => hs k hk
    unfold ind
    by_cases ht : t ∈ cellTimes T G I p d
    · rw [indicator_of_mem ht,indicator_of_mem (this.mpr ht)]; rfl
    · rw [indicator_of_notMem ht,indicator_of_notMem (fun h => ht (this.mp h))]

/-- The time coordinate of a point of a cell of I lies in the set. -/
theorem mem_cellTimes (hT : 0 < T) (hd : 0 < d) (hG : 0 < G) (hI : I ⊆ Finset.range G) {x : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) (hk : ⌊(G:ℝ)*x⌋₊ ∈ I) :
    (cdf x-p/T)/(d/T) ∈ cellTimes T G I p d := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  set k := ⌊(G:ℝ)*x⌋₊ with hkd
  have hkG := Finset.mem_range.mp (hI hk)
  have h0 : 0 ≤ (G:ℝ)*x := mul_nonneg hG'.le hx.1
  have h1 : (k:ℝ)/G ≤ x := by rw [div_le_iff₀ hG']; linarith [Nat.floor_le h0]
  have h2 : x < ((k+1:ℕ):ℝ)/G := by
    rw [lt_div_iff₀ hG']; push_cast; linarith [Nat.lt_floor_add_one ((G:ℝ)*x)]
  have h3 : ((k+1:ℕ):ℝ)/G ≤ 1 := (div_le_one hG').mpr (by exact_mod_cast hkG)
  have h4 : (0:ℝ) ≤ (k:ℝ)/G := by positivity
  have e : (cdf x-p/T)/(d/T) = (T*cdf x-p)/d := by field_simp
  rw [e]
  refine mem_iUnion₂.mpr ⟨k,hk,?_,?_⟩
  · have := strictMonoOn_cdf.monotoneOn ⟨h4,h1.trans hx.2.le⟩ (Ico_subset_Icc_self hx) h1
    gcongr
  · have := strictMonoOn_cdf (Ico_subset_Icc_self hx) ⟨h4.trans (h1.trans h2.le),h3⟩ h2
    gcongr

/-- The cells of I in time. -/
def timeCells (T : ℝ) (G : ℕ) (I : Finset ℕ) : Set ℝ :=
  ⋃ k ∈ I, Ico (T*cdf ((k:ℝ)/G)) (T*cdf (((k+1:ℕ):ℝ)/G))

theorem timeCells_meas : MeasurableSet (timeCells T G I) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico

theorem timeCells_volume (hT : 0 < T) (hG : 0 < G) (hI : I ⊆ Finset.range G) :
    volume (timeCells T G I) ≤ ENNReal.ofReal (3/2*T*I.card/G) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  refine (measure_biUnion_finset_le _ _).trans ?_
  have h (k : ℕ) (hk : k ∈ I) : volume (Ico (T*cdf ((k:ℝ)/G)) (T*cdf (((k+1:ℕ):ℝ)/G))) ≤
      ENNReal.ofReal (3/2*T/G) := by
    rw [Real.volume_Ico]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ((k+1:ℕ):ℝ)/G ≤ 1 :=
      (div_le_one hG').mpr (by exact_mod_cast Finset.mem_range.mp (hI hk))
    have h2 : ((k+1:ℕ):ℝ)/G = (k:ℝ)/G+1/G := by push_cast; ring
    have h3 : (0:ℝ) < 1/G := by positivity
    have h4 : (0:ℝ) ≤ (k:ℝ)/G := by positivity
    rw [h2] at h1 ⊢
    have h5 : cdf ((k:ℝ)/G+1/G) - cdf ((k:ℝ)/G) ≤ 3/2*(1/G) := by
      have : cdf ((k:ℝ)/G+1/G) - cdf ((k:ℝ)/G) = 1/G*(1+2*((k:ℝ)/G)+1/G)/2 := by unfold cdf; ring
      rw [this]; nlinarith
    calc _ = T*(cdf ((k:ℝ)/G+1/G) - cdf ((k:ℝ)/G)) := by ring
      _ ≤ T*(3/2*(1/G)) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem cellTimes_window (hd : 0 < d) :
    volume (timeCells T G I ∩ Ioc p (p+d)) =
      ENNReal.ofReal d * volume (cellTimes T G I p d ∩ Ico 0 1) := by
  have e : cellTimes T G I p d ∩ Ico 0 1 = (fun s => d*s+p) ⁻¹' (timeCells T G I ∩ Ico p (p+d)) :=
      by
    ext s
    simp only [cellTimes,timeCells,mem_inter_iff,mem_iUnion,mem_preimage,mem_Ico,exists_prop,
      div_le_iff₀ hd,lt_div_iff₀ hd]
    refine and_congr (exists_congr fun k => and_congr_right fun _ => ?_) ?_
    · constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    · constructor
      · rintro ⟨h1,h2⟩; constructor <;> nlinarith
      · rintro ⟨h1,h2⟩
        exact ⟨le_of_mul_le_mul_left (by linarith) hd,lt_of_mul_lt_mul_left (by linarith) hd.le⟩
  have e2 : (fun s => d*s+p) ⁻¹' (timeCells T G I ∩ Ico p (p+d)) =
      (fun s => d*s) ⁻¹' ((fun s => s+p) ⁻¹' (timeCells T G I ∩ Ico p (p+d))) := rfl
  rw [e,e2,Real.volume_preimage_mul_left hd.ne',measure_preimage_add_right,← mul_assoc,
    ← ENNReal.ofReal_mul hd.le,abs_of_pos (inv_pos.mpr hd),mul_inv_cancel₀ hd.ne',
    ENNReal.ofReal_one,one_mul]
  refine measure_congr ?_
  exact Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl
    (Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm)

/-- Few disjoint windows contain much of a small set of cells. -/
theorem few_bad_windows (hT : 0 < T) (hG : 0 < G) (hI : I ⊆ Finset.range G) (hd : 0 < d)
    (s : Finset ℝ) (hs : ∀ p ∈ s, ¬ SmallSet (cellTimes T G I p d) δ)
    (hdis : (s : Set ℝ).PairwiseDisjoint (fun p => Ioc p (p+d))) :
    (s.card:ℝ)*(d*δ) ≤ 3/2*T*I.card/G := by
  have h1 (p : ℝ) (hp : p ∈ s) : ENNReal.ofReal (d*δ) ≤ volume (timeCells T G I ∩ Ioc p (p+d)) := by
    have h : δ < volume.real (cellTimes T G I p d ∩ Ico 0 1) := by
      by_contra! h; exact hs p hp ⟨cellTimes_meas,cellTimes_weight,h⟩
    rw [cellTimes_window hd,ENNReal.ofReal_mul hd.le]
    gcongr
    exact ENNReal.ofReal_le_of_le_toReal h.le
  have h2 : ∑ p ∈ s, volume (timeCells T G I ∩ Ioc p (p+d)) ≤ volume (timeCells T G I) := by
    rw [← measure_biUnion_finset (fun p hp q hq hpq => (hdis hp hq hpq).mono inter_subset_right
      inter_subset_right) (fun p _ => timeCells_meas.inter measurableSet_Ioc)]
    exact measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)
  have h3 := ((Finset.sum_le_sum h1).trans h2).trans (timeCells_volume hT hG hI)
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact h3

/-- A good block whose crossings avoid the cells of I. -/
def OffBlock (X : Fin n → ℝ) (T A L d γ η β : ℝ) (G : ℕ) (I : Finset ℕ) (p : ℝ) : Prop :=
  BufferTubes (blockCenter X T) T A L p d γ ∧
    GoodOff η β (1/√((n:ℝ)*(d/T))) (cellTimes T G I p d) (windowJumps (p/T) (d/T) (sampleTimes n X))

/-- Off a small set of cells there are still of order T good blocks. -/
theorem off_blocks : ∃ A η β : ℝ, 0 ≤ A ∧ 0 < η ∧ 0 < β ∧ ∀ L d γ : ℝ, 0 < L → 0 < d → d ≤ 1 →
    0 < γ → ∃ α θ : ℝ, 0 < α ∧ 0 < θ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ (G : ℕ) (I : Finset ℕ), 0 < G → I ⊆ Finset.range G → (I.card:ℝ) ≤ θ*G →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (iidLaw linearLaw n).real Eᶜ ≤ ε ∧
      ∀ X ∈ E, ∃ s : Finset ℝ, α*(n:ℝ)^(1/3:ℝ) ≤ (s.card:ℝ) ∧
        (s : Set ℝ).PairwiseDisjoint (fun p => Ioc p (p+d)) ∧
        ∀ p ∈ s, OffBlock X ((n:ℝ)^(1/3:ℝ)) A L d γ η β G I p := by
  obtain ⟨A,η,β,δ,hA,hη,hβ,hδ,hblock⟩ := block_off
  refine ⟨A,η,β,hA,hη,hβ,?_⟩
  intro L d γ hL hd hd1 hγ
  obtain ⟨q₀,N,hq₀,hlocal⟩ := hblock L d γ hL hd hd1 hγ
  obtain ⟨C,hC,hfail⟩ := fixed_sample_failure
  let q := min q₀ 1
  have hq : 0 < q := lt_min hq₀ one_pos
  let W := 2*(8*L+2*(8*L+2*d))
  have hW : 0 < W := by unfold W; positivity
  refine ⟨q/(128*W),q*(d*δ)/(192*W),by positivity,by positivity,?_⟩
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [pack_scale hW hq (zero_lt_one.trans_le hC) hε,
    ht.eventually_ge_atTop (max 1 N),eventually_gt_atTop 0] with n hs hn' hn0
  intro G I hG hI hcard
  let T := (n:ℝ)^(1/3:ℝ)
  obtain ⟨m,hm,hlo,hhi,hr,hε'⟩ := hs
  obtain ⟨hT1,hN⟩ := max_le_iff.mp hn'
  have hT : 0 < T := zero_lt_one.trans_le hT1
  have hn : (n:ℝ) = T^3 := (cube_scale n).2.1
  let R := W*(m:ℝ)^3/4
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  obtain ⟨E,he,hprob,hE⟩ := pack_in (n := n) (W := W) (L := L) (d := d) (T := T) (S := T) (u := 0)
    (K := fun p => SmallSet (cellTimes T G I p d) δ)
    (P := fun p w => LocalBlock n T A L d γ η β R p w ∧ CoreOff n T p d η β (cellTimes T G I p d) w)
    hL hd rfl hm hlo hT hq (min_le_right _ _)
    (fun p h1 h2 hK => by
      obtain ⟨F,h3,h4,h5⟩ := hlocal n T R p hT1 hN hn (by unfold R; positivity) h1
        (by rw [zero_add] at h2; exact h2) _ hK
      exact ⟨F,h3,(min_le_left _ _).trans h4,h5⟩)
    (fun s hs hdis => by
      have h := few_bad_windows hT hG hI hd s (fun p hp => (hs p hp).2.2)
        (fun p hp p' hp' hne => (hdis hp hp' hne).mono (Ioc_subset_Ioc (by linarith) (by linarith))
          (Ioc_subset_Ioc (by linarith) (by linarith)))
      have h1 : 3/2*T*I.card/G ≤ 3/2*T*(q*(d*δ)/(192*W)) := by
        rw [div_le_iff₀ hG']
        calc _ ≤ 3/2*T*(q*(d*δ)/(192*W)*G) := by gcongr
          _ = _ := by ring
      have h2 : 3/2*T*(q*(d*δ)/(192*W)) ≤ q/8*(m:ℝ)^4*(d*δ) := by
        calc _ ≤ 3/2*(16*W*(m:ℝ)^4)*(q*(d*δ)/(192*W)) := by gcongr
          _ = _ := by field_simp; norm_num
      exact le_of_mul_le_mul_right ((h.trans h1).trans h2) (by positivity))
  obtain ⟨F,hf,hprob',hF⟩ := zone_max hT hn le_rfl hT le_rfl (by positivity : (0:ℝ) < m)
  have hf' : MeasurableSet F := region_le measurableSet_Ioc _ hf
  refine ⟨sampleTimes n ⁻¹' (F ∩ E),measurable_sampleTimes n (hf'.inter he),?_,?_⟩
  · rw [← preimage_compl]
    refine (hfail n hn0 _ (hf'.inter he).compl).trans (le_trans ?_ hε')
    rw [compl_inter]
    exact mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans (add_le_add hprob' hprob))
      (by have := zero_lt_one.trans_le hC; positivity)
  · rintro X ⟨hfX,heX⟩
    obtain ⟨s,hcard',hlocal',hdis⟩ := hE _ heX
    refine ⟨s,le_trans ?_ hcard',hdis,?_⟩
    · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hhi hq.le]
    intro p hp
    obtain ⟨_,_,_,h1,h2⟩ := hlocal' p hp
    refine ⟨(h1.extend hA hL hd ?_).1,h2⟩
    have hosc := hF _ hfX
    rw [sub_zero, batchZ_sample] at hosc
    intro s hs t ht'
    refine (abs_sub_le _ (blockCenter X T 0) _).trans ?_
    rw [abs_sub_comm (blockCenter X T 0)]
    exact (add_le_add (hosc s hs) (hosc t ht')).trans (by rw [← two_mul]; exact hr)

end OracleCount.GridFine
