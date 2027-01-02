module
public import Penalised.FastMarkedLimit
import Mathlib.Tactic

/-! Finite slope and flat pieces. The common Lipschitz bound follows from the pieces. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedPieces
open Real MeasureTheory Set Filter Topology MarkedBase RawSmooth
open scoped Classical

variable {f : ℝ → ℝ} {b U T : ℝ} {D S : Bins}

structure Conditions (f : ℝ → ℝ) (D S : Bins) (b U : ℝ) : Prop where
  partition : FreePartition D
  subset : S ⊆ D
  pos : 0 < b
  lower : ∀ x ∈ Icc (0:ℝ) 1, b ≤ ext f x
  upper : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ U
  slope : ∀ e ∈ S, ∃ (F : ℝ → ℝ) (s T M β : ℝ), 0 < s ∧ 0 ≤ T ∧ 0 ≤ M ∧ 0 < β ∧
    Piece f F e.1 e.2 b U s T M β
  flat : ∀ e ∈ D, e ∉ S → ∀ x ∈ Icc e.1 e.2, ∀ y ∈ Icc e.1 e.2, ext f x = ext f y

private theorem rightward (hd : FreePartition D)
    (hl : ∀ e ∈ D, ∀ x ∈ Icc e.1 e.2, ∀ y ∈ Icc e.1 e.2, |f x-f y| ≤ T*|x-y|)
    {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) : |f x-f y| ≤ T*|x-y| := by
  let A := (insert x (D.image Prod.snd)).filter fun t =>
    t ∈ Icc x y ∧ |f x-f t| ≤ T*|x-t|
  have hA : x ∈ A := by simp [A,hxy]
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image A id ⟨x,hA⟩
  obtain ⟨_,⟨hxt,hty⟩,hb⟩ := Finset.mem_filter.mp ht
  rcases hty.eq_or_lt with rfl|hlt
  · exact hb
  obtain ⟨e,he,he'⟩ := hd.covers t ⟨hx.trans hxt,hlt.trans_le hy⟩
  have step (z) (hz : t ≤ z) (hz' : z ≤ e.2) : |f x-f z| ≤ T*|x-z| := by
    have hu := hl e he t (Ico_subset_Icc_self he') z ⟨he'.1.trans hz,hz'⟩
    refine (abs_sub_le _ (f t) _).trans ((add_le_add hb hu).trans_eq ?_)
    rw [abs_of_nonpos (sub_nonpos.mpr hxt),abs_of_nonpos (sub_nonpos.mpr hz),
      abs_of_nonpos (sub_nonpos.mpr (hxt.trans hz))]
    ring
  rcases le_total y e.2 with h|h
  · exact step y hlt.le h
  have hmem : e.2 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨e,he,rfl⟩),⟨hxt.trans he'.2.le,h⟩,step _ he'.2.le le_rfl⟩
  exact (he'.2.not_ge (hmax _ hmem)).elim

theorem model (hf : H1Density f) (P : Conditions f D S b U) :
    ∃ T, MarkedCell.Model (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) b U T := by
  have hlocal : ∀ e ∈ D, ∃ t : ℝ, 0 ≤ t ∧
      ∀ x ∈ Icc e.1 e.2, ∀ y ∈ Icc e.1 e.2, |ext f x-ext f y| ≤ t*|x-y| := by
    intro e he
    by_cases hs : e ∈ S
    · obtain ⟨_,_,t,_,_,_,ht,_,_,h⟩ := P.slope _ hs
      exact ⟨t,ht,h.lip⟩
    exact ⟨0,le_rfl,fun x hx y hy => by rw [P.flat e he hs x hx y hy,sub_self,abs_zero,zero_mul]⟩
  choose! t ht hl using hlocal
  let R := ∑ e ∈ D, t e
  have hbound : ∀ e ∈ D, ∀ x ∈ Icc e.1 e.2, ∀ y ∈ Icc e.1 e.2,
      |ext f x-ext f y| ≤ R*|x-y| := fun e he x hx y hy =>
    (hl e he x hx y hy).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum ht he) (abs_nonneg _))
  refine ⟨R,hf.dens,P.pos,P.lower,P.upper,Finset.sum_nonneg ht,?_⟩
  intro x hx y hy
  rcases le_total x y with h|h
  · exact rightward P.partition hbound hx.1 hy.2 h
  rw [abs_sub_comm,abs_sub_comm x]
  exact rightward P.partition hbound hy.1 hx.2 h

variable {n : ℕ} {X : Fin n → ℝ} {γ d : ℝ} {B : Bins}

/-- Use only the left endpoint to assign a bin to a piece. A bin may
cross a junction or many junctions. Its whole integral goes to one piece. -/
theorem split_loss (hd : FreePartition D) (hb : FreePartition B) :
    loss γ f X B d univ = ∑ e ∈ D, loss γ f X B d (Ico e.1 e.2) := by
  have eq (e : ℝ × ℝ) : bins B d (Ico e.1 e.2) =
      (bins B d univ).filter (fun a => a.1 ∈ Ico e.1 e.2) := by
    ext a
    simp only [Finset.mem_filter,MarkedBase.mem_bins,mem_univ,and_true,and_assoc]
  simp only [loss,eq,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hi := hb.proper _ (MarkedBase.mem_bins.mp ha).1
  obtain ⟨e,he,hx⟩ := hd.covers a.1 ⟨hi.1,hi.2.1.trans_le hi.2.2⟩
  rw [Finset.sum_eq_single e,ite_eq_left hx]
  · exact fun z hz hne => ite_eq_right fun h => disjoint_left.mp (hd.disjoint hz he hne) h hx
  exact fun h => (h he).elim

theorem split_mean {N : ℕ → ℕ} {V H W : ℕ → ℝ} {g : ℝ → ℝ}
    {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    (reg : ScanSampleRate.Regime atTop N V H W) (P : MarkedCell.Model f g b U T)
    (hg : 0 ≤ γ) (hd : FreePartition D)
    (obs : ∀ᶠ i in atTop, EventMeas.Observable (fit i) (ScanPooled.data f (N i)))
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂ScanPooled.data f (N i), Valid (W i) (fit i X)) :
    ∀ᶠ i in atTop, expected γ f (ScanPooled.data f (N i)) (fit i) (H i) (V i) univ =
      ∑ e ∈ D, expected γ f (ScanPooled.data f (N i)) (fit i) (H i) (V i) (Ico e.1 e.2) := by
  obtain ⟨C,_,k,hpoly⟩ := MarkedCrude.polynomial reg P.dens P.positive hg
  have := P.dens.prob
  filter_upwards [hpoly,obs,hfit] with i hp ho hv
  have hi (e : ℝ × ℝ) (_ : e ∈ D) := (MarkedCrude.integrable
    (J := Ico e.1 e.2) (d := H i/V i^6) P.dens.cont hg measurableSet_Ico ho hv
    (fun X B => hp X B _ _)).const_mul (H i*((N i:ℝ)/V i))
  unfold expected
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  filter_upwards [hv] with X hX
  rw [split_loss hd hX.1,Finset.mul_sum]

end OracleCount.Penalised.Extreme.Fast.MarkedPieces
