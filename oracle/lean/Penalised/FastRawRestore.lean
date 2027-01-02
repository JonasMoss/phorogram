module
public import Penalised.FastRawClip
public import Penalised.FastRawSite
public import Penalised.FastRawCount
public import Penalised.FastRawSparse
import Mathlib.Tactic

/-! Restore all weighted raw endpoints in a slope piece, including
the boundary tiles and failed tiles. The endpoint weights may vary
inside the tiles. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawRestore
open MeasureTheory Set Classical EventPhase RawWeight EventRaw RawLattice RawClip

variable {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {X : Fin n → ℝ} {fit : (Fin n → ℝ) → Bins} {F : ℤ → Set (Fin n → ℝ)}
    {p q h τ s B w α z L M b₀ A Q e g₀ : ℝ} {I : Set ℝ} {v f : ℝ → ℝ}
    {k : ℤ} {mark : Bool} {u : ℤ → ℝ}

def mass (μ : Measure (Fin n → ℝ)) (fit : (Fin n → ℝ) → Bins)
    (h τ s L : ℝ) (I : Set ℝ) (mark : Bool) (v : ℝ → ℝ) :=
  ∑ k ∈ grid h τ, ∫ X, part mark (h/L^6) v (origin h τ s k) h I (fit X) ∂μ

def pr (μ : Measure (Fin n → ℝ)) (fit : (Fin n → ℝ) → Bins)
    (h τ s L p q B : ℝ) (I : Set ℝ) (mark : Bool) (u : ℤ → ℝ) :=
  ∑ k ∈ eligible h τ s p q B, u k * μ.real (event fit (h/L^6) mark (origin h τ s k) h I)
theorem part_le {D : Bins} (hp : FreePartition D) (hh : 0 < h) (hi : I ⊆ Ioo 0 τ)
    (hM : 0 ≤ M) (hb : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ M)
    (hs : ∀ x, v x ≠ 0 → x ∈ Icc p q) (mark : Bool) (d s : ℝ) (k : ℤ) :
    part mark d v (origin h τ s k) h I D ≤
      M * RawSparse.count D {k} (a h τ s p) (b h τ s q) := by
  let J := bins D d mark (origin h τ s k) h I
  let T := J.filter fun e => v (point mark e) ≠ 0
  have hsub : T ⊆ ShapePacking.meeting D {k} (a h τ s p) (b h τ s q) := by
    intro e he
    obtain ⟨hj,hv⟩ := Finset.mem_filter.mp he
    obtain ⟨hd,_,ht⟩ := Finset.mem_filter.mp hj
    exact meeting hp hd (Finset.mem_singleton_self k) (mem_of_local hh hi (hs _ hv) ht)
  calc
    _ = ∑ e ∈ T, v (point mark e) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ J) ?_
      exact fun e hj he => by_contra fun h => he (Finset.mem_filter.mpr ⟨hj,h⟩)
    _ ≤ ∑ _ ∈ T, M := Finset.sum_le_sum fun e he => (le_abs_self _).trans
      (hb _ (point_mem hp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1 mark))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) hM
theorem lower (hf : EventMeas.Observable fit μ) (hv : ∀ᵐ X ∂μ, Valid w (fit X))
    (hw : 0 < w) (hh : 0 < h) (hg : Measurable v)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ M) (hm : MeasurableSet I)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ v x)
    (ha : ∀ k ∈ eligible h τ s p q B, ∀ t, (t-origin h τ s k)/h ∈ I → u k ≤ v t)
    (mark : Bool) (L : ℝ) :
    pr μ fit h τ s L p q B I mark u ≤ mass μ fit h τ s L I mark v := by
  refine le_trans (Finset.sum_le_sum (fun i hi =>
    RawCount.prob_le hf hv hw hh hg hb hm hpos (ha i hi) mark (h/L^6))) ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
  intro i _ _
  apply integral_nonneg_of_ae
  filter_upwards [hv] with X hX
  exact Finset.sum_nonneg fun e he =>
    hpos _ (point_mem hX.1 (Finset.mem_filter.mp he).1 mark)
theorem pointwise (hp : FreePartition (fit X)) (hh : 0 < h) (ht : 0 < τ)
    (hi : I ⊆ Ioo 0 τ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ M) (hs : ∀ x, v x ≠ 0 → x ∈ Icc p q)
    (hu : ∀ k ∈ eligible h τ s p q B, 0 ≤ u k)
    (ha : ∀ k ∈ eligible h τ s p q B, ∀ t, (t-origin h τ s k)/h ∈ I → v t ≤ u k)
    (hg : ∀ k ∈ active h τ s p q, X ∉ F k →
      k ∈ eligible h τ s p q B ∧ RawSite.Good X (fit X) w (origin h τ s k) h τ L α z)
    (mark : Bool) :
    ∑ k ∈ grid h τ, part mark (h/L^6) v (origin h τ s k) h I (fit X) ≤
      (∑ k ∈ eligible h τ s p q B,
        (event fit (h/L^6) mark (origin h τ s k) h I).indicator (fun _ => u k) X) +
      M * RawSparse.total (fit X) (RawSparse.failed (active h τ s p q) F X)
        (a h τ s p) (b h τ s q) := by
  let Y := fun k => part mark (h/L^6) v (origin h τ s k) h I (fit X)
  let Z := fun k => (event fit (h/L^6) mark (origin h τ s k) h I).indicator (fun _ => u k) X
  let T := active h τ s p q
  have he : ∑ k ∈ grid h τ, Y k = ∑ k ∈ T, Y k := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro k hk hn
    refine Finset.sum_eq_zero fun e he => ?_
    by_contra hx
    exact hn (mem_active.mpr ⟨hk,point mark e,hs _ hx,
      EventPhase.inside hh hi (Finset.mem_filter.mp he).2.2⟩)
  have hz : (∑ k ∈ eligible h τ s p q B, Z k) =
      ∑ k ∈ T, if Eligible h τ s p q B k then Z k else 0 := by
    rw [← Finset.sum_filter]
    have he : eligible h τ s p q B = T.filter (Eligible h τ s p q B) := by
      ext k
      rw [Finset.mem_filter]
      exact ⟨fun h => ⟨eligible_subset hh ht hB s p q h,(mem_eligible.mp h).2⟩,
        fun h => mem_eligible.mpr ⟨(mem_active.mp h.1).1,h.2⟩⟩
    rw [he]
  rw [he,hz,RawSparse.total,RawSparse.failed,Finset.sum_filter,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  by_cases hx : X ∈ F k
  · rw [ite_eq_left hx]
    refine (part_le hp hh hi hM hb hs mark (h/L^6) s k).trans (le_add_of_nonneg_left ?_)
    split
    · rename_i hel
      exact indicator_nonneg (fun _ _ => hu k (mem_eligible.mpr ⟨(mem_active.mp hk).1,hel⟩)) X
    exact le_rfl
  obtain ⟨hel,hgood⟩ := hg k hk hx
  rw [ite_eq_right hx,mul_zero,add_zero,ite_eq_left (mem_eligible.mp hel).2]
  exact RawCount.upper (hgood.card_eq (hi.trans Ioo_subset_Icc_self) mark) (ha k hel)
theorem upper (rd : RawSparse.Ready ℤ μ f w h L α b₀ A Q e g₀)
    (tiles : ShapeSparse.Tiles f (active h τ s p q) (a h τ s p) (b h τ s q) h L A Q)
    (hz : z ∈ Icc (98/100*L) (2*L)) (hf : EventMeas.Observable fit μ)
    (hfit : ∀ᵐ X ∂μ, NearMax w 1 (criterion α z X) (fit X))
    (hh : 0 < h) (ht : 0 < τ) (hi : I ⊆ Ioo 0 τ) (hm : MeasurableSet I)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hv : Measurable v)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ M) (hs : ∀ x, v x ≠ 0 → x ∈ Icc p q)
    (hu : ∀ k ∈ eligible h τ s p q B, 0 ≤ u k)
    (ha : ∀ k ∈ eligible h τ s p q B, ∀ t, (t-origin h τ s k)/h ∈ I → v t ≤ u k)
    (hg : ∀ᵐ X ∂μ, ∀ k ∈ active h τ s p q, X ∉ F k →
      k ∈ eligible h τ s p q B ∧ RawSite.Good X (fit X) w (origin h τ s k) h τ L α z)
    (mark : Bool) :
    mass μ fit h τ s L I mark v ≤ pr μ fit h τ s L p q B I mark u +
      M * RawSparse.bound b₀ A Q w L e g₀ 2 (∑ k ∈ active h τ s p q, μ.real (F k)) := by
  let S := RawSparse.failed (active h τ s p q) F
  have hsub (X) : S X ⊆ active h τ s p q := fun _ hk => (RawSparse.mem_failed.mp hk).1
  obtain ⟨Z,hZ,hmean,hdom⟩ := rd.envelope (S := S) (F := F) tiles hz hfit
    (Filter.Eventually.of_forall fun X => ⟨hsub X,fun _ hk => (RawSparse.mem_failed.mp hk).2⟩)
    (show (0:ℝ) ≤ 2 by norm_num)
  let J := eligible h τ s p q B
  let E := fun k => event fit (h/L^6) mark (origin h τ s k) h I
  let G := fun k => (E k).indicator (fun _ => u k)
  let Y := fun k X => part mark (h/L^6) v (origin h τ s k) h I (fit X)
  have hn (k) : NullMeasurableSet (E k) μ :=
    RawCount.event_null hf hm (h/L^6) mark (origin h τ s k) h
  have hiG (k) (_ : k ∈ J) : Integrable (G k) μ := (integrable_const _).indicator₀ (hn k)
  have hiY (k) (_ : k ∈ grid h τ) : Integrable (Y k) μ :=
    part_int (RawMeas.single hf) (hfit.mono fun _ hx => hx.valid) rd.width hv hb hm mark _ _ _
  have hc : ∀ᵐ X ∂μ, ∑ k ∈ grid h τ, Y k X ≤ (∑ k ∈ J, G k X) + M * Z X := by
    filter_upwards [hg,hfit,hdom] with X hX hd hZ'
    have hl := RawSparse.total_le hd.valid (RawSparse.restrict_tiles tiles (hsub X)).disjoint
    exact (pointwise hd.valid.1 hh ht hi hB hM hb hs hu ha hX mark).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hl.trans hZ') hM))
  have h := integral_mono_ae (integrable_finsetSum _ hiY)
    ((integrable_finsetSum _ hiG).add (hZ.const_mul M)) hc
  have he (k) : (∫ X, G k X ∂μ) = u k * μ.real (E k) := by
    rw [show G k = (E k).indicator (fun _ => u k) from rfl,integral_indicator₀ (hn k),
      setIntegral_const,smul_eq_mul,mul_comm]
  simp only [Pi.add_apply] at h
  rw [integral_finsetSum _ hiY,integral_add (integrable_finsetSum _ hiG) (hZ.const_mul M),
    integral_finsetSum _ hiG,integral_const_mul] at h
  simp_rw [he] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmean hM))

/-- Exclude every boundary tile and charge the geometric exceptions
only on the eligible tiles. The bound is independent of the phase. -/
theorem failures {C : ℝ} (hh : 0 < h) (ht : 0 < τ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hg : ∀ k ∈ eligible h τ s p q B, ∃ E : Set (Fin n → ℝ), μ.real E ≤ C/L^6 ∧
      ∀ᵐ X ∂μ, X ∉ E → RawSite.Good X (fit X) w (origin h τ s k) h τ L α z) :
    ∃ F : ℤ → Set (Fin n → ℝ),
      (∑ k ∈ active h τ s p q, μ.real (F k)) ≤
        2*(B/τ+2) + (1/(h*τ)+3)*(C/L^6) ∧
      ∀ᵐ X ∂μ, ∀ k ∈ active h τ s p q, X ∉ F k →
        k ∈ eligible h τ s p q B ∧ RawSite.Good X (fit X) w (origin h τ s k) h τ L α z := by
  choose! E hE hgood using hg
  let J := eligible h τ s p q B
  let F := fun k => if k ∈ J then E k else Set.univ
  refine ⟨F,?_,?_⟩
  · rw [← Finset.sum_sdiff (eligible_subset hh ht hB s p q),RawClip.sdiff]
    apply add_le_add
    · refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ))
        (fun _ _ => measureReal_le_one)) ?_
      simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using boundary_bound hh ht hB s p q
    refine le_trans (Finset.sum_le_sum (g := fun _ => C/L^6) (fun k hk => ?_)) ?_
    · change μ.real (if k ∈ J then E k else Set.univ) ≤ _
      rw [ite_eq_left (show k ∈ J from hk)]
      exact hE k hk
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (eligible_card hh ht s p q B) (by positivity)
  filter_upwards [Filter.eventually_all_finset J |>.mpr hgood] with X hX k hk hn
  by_cases hj : k ∈ J
  · rw [show F k = E k by simp [F,hj]] at hn
    exact ⟨hj,hX k hj hn⟩
  simp [F,hj] at hn

theorem integral_mass (hf : EventMeas.Observable fit μ) (hv : ∀ᵐ X ∂μ, Valid w (fit X))
    (hw : 0 < w) (hh : 0 < h) (ht : 0 < τ) (hg : Measurable v)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ M) (hm : MeasurableSet I) (hi : I ⊆ Ioo 0 τ)
    (mark : Bool) (L : ℝ) :
    IntegrableOn (fun s => mass μ fit h τ s L I mark v) (Ico 0 (h*τ)) ∧
    (∫ s in Ico 0 (h*τ), mass μ fit h τ s L I mark v) / (h*τ) =
      volume.real I / τ * ∫ X, RawWeight.total mark (h/L^6) v (fit X) ∂μ := by
  refine ⟨?_,RawWeight.average (RawMeas.single hf) hv hw hg hb hh ht hm hi
    (last_covers hh ht) mark (h/L^6)⟩
  have hu := thin_int (RawMeas.single hf) hv hw hg hb hm mark (h/L^6) h τ
  refine hu.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  unfold mass
  rw [← integral_finsetSum _ (fun k _ => part_int (RawMeas.single hf) hv hw hg hb hm mark
    (h/L^6) (origin h τ s k) h)]
  apply integral_congr_ae
  filter_upwards [hv] with X hX
  exact (sum_part hX.1 hh ht hi (last_covers hh ht) hs mark (h/L^6) v).symm

end OracleCount.Penalised.Extreme.Fast.RawRestore
