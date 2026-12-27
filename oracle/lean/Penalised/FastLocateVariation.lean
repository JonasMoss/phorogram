module
public import Penalised.FastLocateProfile
import Mathlib.Tactic

/-! A polynomial inverse modulus for the three factors of the projection profile. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateVariation
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong LocateWeight ScanBlocks LocateProfile
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

def Small (v : ℝ → ℝ) (I : Set ℝ) (k : ℕ) (l : ℝ) :=
  ∀ x ∈ I, ∀ y ∈ I, |x-y| ≤ 1/l^k → (1-1/l)*v x ≤ v y

theorem holder {v : ℝ → ℝ} {I : Set ℝ} {a J β : ℝ}
    (ha : 0 < a) (hj : 0 ≤ J) (hβ : 0 < β)
    (hlo : ∀ x ∈ I, a ≤ v x)
    (hv : ∀ x ∈ I, ∀ y ∈ I, |v x-v y| ≤ J*|x-y|^β) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ l : ℝ in atTop, Small v I k l := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/β))]
    with k hk
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (J/a)] with l hl hj'
  intro x hx y hy hxy
  have hp := zero_lt_one.trans_le hl
  have hpow : l^2 ≤ (l^k)^β := by
    rw [← rpow_natCast_mul hp.le]
    simpa only [rpow_two] using rpow_le_rpow_of_exponent_le hl ((div_le_iff₀ hβ).mp hk)
  have h : |x-y|^β ≤ 1/l^2 := by
    refine (rpow_le_rpow (abs_nonneg _) hxy hβ.le).trans ?_
    rw [div_rpow zero_le_one (by positivity),one_rpow]
    exact one_div_le_one_div_of_le (by positivity) hpow
  have h' := (le_abs_self _).trans ((hv _ hx _ hy).trans (mul_le_mul_of_nonneg_left h hj))
  have hj'' : J ≤ l*v x := ((div_le_iff₀ ha).mp hj').trans (mul_le_mul_of_nonneg_left (hlo x hx) hp.le)
  have h'' : J*(1/l^2) ≤ v x/l := by field_simp; linarith only [hj'']
  simp only [div_eq_mul_inv] at h' h'' ⊢
  linarith only [h',h'']

theorem power (H : MarkedCell.Model f g b U T) (a : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ l : ℝ in atTop,
      Small (fun x => f x ^ a) (Icc 0 1) k l := by
  have hu := H.pos.trans_le H.ordered
  obtain ⟨J,hj,hv⟩ := LocatePenalty.lipschitz H.pos U a
  have hm (x) (hx : x ∈ Icc (0:ℝ) 1) : f x ∈ Icc (b/2) (2*U) :=
    ⟨(half_le_self H.pos.le).trans (H.lower _ hx),(H.upper _ hx).trans (by linarith)⟩
  have hc := H.dens.cont.continuousOn.rpow_const (p := a)
    (fun x hx => Or.inl (H.positive x hx).ne')
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
  refine holder (rpow_pos_of_pos (H.positive x hx) a) (mul_nonneg hj H.nn)
    zero_lt_one (fun _ hy => hmin hy) ?_
  intro x hx y hy
  rw [rpow_one,mul_assoc]
  exact (hv _ (hm x hx) _ (hm y hy)).trans (mul_le_mul_of_nonneg_left (H.lip _ hx _ hy) hj)

theorem square (P : Conditions f D S b U) {e : ℝ × ℝ} (he : e ∈ D) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ l : ℝ in atTop,
      Small (fun x => LocateProfile.slope f x ^ 2) (Ioo e.1 e.2) k l := by
  by_cases hs : e ∈ S
  · obtain ⟨F,s,t,M,β,hs',ht,hM,hβ,hp⟩ := P.slope e hs
    have eq (x) (hx : x ∈ Ioo e.1 e.2) : LocateProfile.slope f x = F x :=
      (LocateProfile.interior (P.partition.proper e he) hx).trans (hp.deriv _ hx).deriv
    refine holder (sq_pos_of_pos hs') (show 0 ≤ 2*t*M by positivity) hβ ?_ ?_
    · intro x hx
      rw [eq x hx,sq_le_sq,abs_of_pos hs']
      exact hp.steep x (Ioo_subset_Icc_self hx)
    intro x hx y hy
    rw [eq x hx,eq y hy,sq_sub_sq,abs_mul,mul_assoc]
    have hx' := Ioo_subset_Icc_self hx
    have hy' := Ioo_subset_Icc_self hy
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith [hp.slope x hx',hp.slope y hy']))
      (hp.holder x hx' y hy') (abs_nonneg _) (by positivity)
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ x hx y hy _ => by
    simp [(on_flat P he hs hx).2,(on_flat P he hs hy).2]

theorem modulus (hf : H1Density f) (P : Conditions f D S b U) (γ : ℝ) :
    ∃ k, Bias.Modulus (ext f) (LocateProfile.slope f) γ (D.image Prod.snd) k := by
  obtain ⟨_,H⟩ := model hf P
  have hsq := (eventually_all_finset D).mpr (fun _ he => square P he)
  obtain ⟨k,hw,ha,hk⟩ := ((power H (γ+γ)).and ((power H (γ-1)).and hsq)).exists
  use k
  filter_upwards [hw,ha,(eventually_all_finset D).mpr hk] with l h₁ h₂ h₃
  intro e he hz hlen
  obtain ⟨a,had,hl,hr⟩ := P.partition.covers e.1 ⟨he.1,he.2.1.trans_le he.2.2⟩
  have hu := (hz a.2 (Finset.mem_image.mpr ⟨a,had,rfl⟩)).resolve_right hr.not_ge
  have ho : Ioo e.1 e.2 ⊆ Ioo a.1 a.2 := Ioo_subset_Ioo hl hu
  have hc : Icc e.1 e.2 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc he.1 he.2.2
  have hd (x) (hx : x ∈ Icc e.1 e.2) (y) (hy : y ∈ Icc e.1 e.2) : |x-y| ≤ 1/l^k :=
    (abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩ : |x-y| ≤ e.2-e.1).trans hlen
  refine ⟨?_,?_,fun x hx y hy => h₂ x (hc hx) y (hc hy) (hd x hx y hy),
    fun x hx y hy => h₃ a had x (ho hx) y (ho hy)
      (hd x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy))⟩
  · intro x hx
    by_cases h : a ∈ S
    · obtain ⟨_,_,_,_,_,_,_,_,_,hp⟩ := P.slope a h
      rw [LocateProfile.interior he hx,(hp.deriv x (ho hx)).deriv]
      exact hp.ext_deriv x (ho hx)
    obtain ⟨hv,heq⟩ := on_flat P had h (ho hx)
    rw [heq]
    exact hv
  intro x hx y hy
  simpa only [rpow_add (H.positive x (hc hx)),rpow_add (H.positive y (hc hy)),sq] using
    h₁ x (hc hx) y (hc hy) (hd x hx y hy)

theorem pieces (hf : H1Density f) (P : Conditions f D S b U) (γ : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∃ Z, Bias.Pieces (ext f) (LocateProfile.slope f) γ (1-1/l) Z := by
  obtain ⟨k,hk⟩ := modulus hf P γ
  filter_upwards [hk,eventually_gt_atTop 0] with l hl hp
  refine ⟨D.image Prod.snd ∪ Bias.grid (l^k),⟨fun e he hz => hl e he
    (fun z hm => hz z (Finset.mem_union_left _ hm)) ?_⟩⟩
  exact Bias.small (by positivity) he (fun z hm => hz z (Finset.mem_union_right _ hm))

end OracleCount.Penalised.Extreme.Fast.LocateVariation
