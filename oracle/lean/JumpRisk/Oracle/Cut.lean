module

public import JumpRisk.Oracle.Average
public import SharpRisk.Joining

/-! # Partitions of an interval with a bound for the risk

`Fits P f z e c`: there are partitions of [z,e], which may depend on the sample, with an integrable
loss and n times its mean at most c. Such partitions can be joined.

`cut_fits`: if a monotone function v bounds the increments of f, then the interval has a partition
into at most 1 + (v(e)-v(z))/τ bins, with f varying by at most τ inside each bin. So a bound for
one bin gives a bound for the interval that is linear in the variation. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot hiding bias
open SharpRisk

variable {f v : ℝ → ℝ} {M τ z s e c d : ℝ} {n J0 J1 : ℕ}

/-- Partitions of [z,e] with scaled risk at most c. -/
def Fits (P : Measure (Fin n → ℝ)) (f : ℝ → ℝ) (z e c : ℝ) : Prop :=
  ∃ C : (Fin n → ℝ) → Bins, (∀ᵐ X ∂P, Patch (fun _ => True) z e (C X)) ∧
    Integrable (fun X => lossOf f X (C X)) P ∧ n * ∫ X, lossOf f X (C X) ∂P ≤ c

theorem Fits.mono {P : Measure (Fin n → ℝ)} (h : Fits P f z e c) (hcd : c ≤ d) :
    Fits P f z e d := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, h2, h3.trans hcd⟩

theorem fits_empty (P : Measure (Fin n → ℝ)) (f : ℝ → ℝ) (z : ℝ) : Fits P f z z 0 :=
  ⟨fun _ => ∅, ae_of_all _ fun _ => patch_empty z, by simp [lossOf], by simp [lossOf]⟩

theorem Fits.join {P : Measure (Fin n → ℝ)} (h : Fits P f z s c) (h' : Fits P f s e d)
    (hzs : z ≤ s) (hse : s ≤ e) : Fits P f z e (c+d) := by
  obtain ⟨C, h1, h2, h3⟩ := h
  obtain ⟨D, g1, g2, g3⟩ := h'
  have he : (fun X => lossOf f X (C X ∪ D X)) =ᵐ[P]
      (fun X => lossOf f X (C X)) + fun X => lossOf f X (D X) := by
    filter_upwards [h1, g1] with X a b using a.lossOf_append b f X
  refine ⟨fun X => C X ∪ D X, ?_, (h2.add g2).congr he.symm, ?_⟩
  · filter_upwards [h1, g1] with X a b using a.append b hzs hse
  · rw [integral_congr_ae he, integral_add' h2 g2]; linarith

theorem fits_blocks {P : Measure (Fin n → ℝ)} {N : ℕ} {c : ℕ → ℝ} (h01 : J0 ≤ J1)
    (h : ∀ J, J0 ≤ J → J < J1 → Fits P f ((J:ℝ)/N) (((J:ℝ)+1)/N) (c J)) :
    Fits P f ((J0:ℝ)/N) ((J1:ℝ)/N) (∑ J ∈ Finset.Ico J0 J1, c J) := by
  induction J1, h01 using Nat.le_induction with
  | base => simpa using fits_empty P f ((J0:ℝ)/N)
  | succ j hj ih =>
    rw [Finset.sum_Ico_succ_top hj]
    have h1 := (ih fun J a b => h J a (b.trans j.lt_succ_self)).join (h j hj j.lt_succ_self)
      (by gcongr) (by gcongr; linarith)
    exact_mod_cast h1

/-- One bin on [0,1], with the noise in terms of the mass. -/
theorem BDens.bin_fit (h : BDens f M) (hn : 0 < n) (hz : 0 ≤ z) (hze : z < e) (he : e ≤ 1)
    (hτ : ∀ x ∈ Ioo z e, ∀ y ∈ Ioo z e, x ≤ y → |f y - f x| ≤ τ) :
    Fits (iidLaw (densLaw f) n) f z e (n*τ^2*(e-z) + (prim f e - prim f z)/(e-z)) := by
  have := h.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw := sub_pos.mpr hze
  obtain ⟨h1, h2⟩ := h.mass_var hn hz hze.le he
  have h3 := (integrable_const (bias f z e) (μ := iidLaw (densLaw f) n)).add (h1.div_const (e-z))
  refine ⟨fun _ => {(z,e)}, ae_of_all _ fun _ => Patch.singleton hze trivial trivial, ?_, ?_⟩
  · simp only [lossOf, Finset.sum_singleton, h.binLoss _ hze]; exact h3
  simp only [lossOf, Finset.sum_singleton, h.binLoss _ hze]
  rw [integral_add (integrable_const _) (h1.div_const _), integral_const, probReal_univ, one_smul,
    integral_div]
  have h4 : bias f z e ≤ τ^2*(e-z) := by
    refine (h.bias_le hze (f ((z+e)/2))).trans ?_
    have h5 := intervalIntegral.integral_mono_on_of_le_Ioo hze.le (h.sq_int (f ((z+e)/2)) z e)
      (intervalIntegrable_const (c := τ^2)) fun x hx => by
        have hm : (z+e)/2 ∈ Ioo z e := ⟨by linarith, by linarith⟩
        have h6 : |f x - f ((z+e)/2)| ≤ τ := by
          rcases le_total x ((z+e)/2) with h7 | h7
          · rw [abs_sub_comm]; exact hτ _ hx _ hm h7
          · exact hτ _ hm _ hx h7
        exact sq_le_sq' (by linarith [(abs_le.mp h6).1]) (abs_le.mp h6).2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (e-z)] at h5
  calc _ ≤ (n:ℝ)*(τ^2*(e-z) + (prim f e - prim f z)/n/(e-z)) := by gcongr
    _ = _ := by field_simp

/-- **Cutting by variation**, from a bound for one bin. -/
theorem cut_fits {P : Measure (Fin n → ℝ)} (hτ : 0 < τ) (hM : 0 ≤ M) (hze : z ≤ e)
    (hv : MonotoneOn v (Icc z e))
    (hf : ∀ x ∈ Icc z e, ∀ y ∈ Icc z e, x ≤ y → |f y - f x| ≤ v y - v x)
    (one : ∀ a b, z ≤ a → a < b → b ≤ e →
      (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → |f y - f x| ≤ τ) → Fits P f a b (d*(b-a) + M)) :
    Fits P f z e (d*(e-z) + M*(1 + (v e - v z)/τ)) := by
  have hin {a b x : ℝ} (ha : z ≤ a) (hb : b ≤ e) (hx : x ∈ Ioo a b) : x ∈ Icc z e :=
    ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  have one' {a b A : ℝ} (ha : z ≤ a) (hab : a ≤ b) (hb : b ≤ e)
      (hA : ∀ x ∈ Ioo a b, A ≤ v x ∧ v x ≤ A + τ) : Fits P f a b (d*(b-a) + M) := by
    rcases hab.eq_or_lt with rfl | hab
    · exact (fits_empty P f a).mono (by simpa using hM)
    · exact one a b ha hab hb fun x hx y hy hxy => (hf x (hin ha hb hx) y (hin ha hb hy) hxy).trans
        (by linarith [(hA x hx).1, (hA y hy).2])
  have key (m : ℕ) : ∀ a A : ℝ, z ≤ a → a ≤ e → (∀ x ∈ Ioo a e, A ≤ v x ∧ v x ≤ A + (m+1)*τ) →
      Fits P f a e (d*(e-a) + M*(m+1)) := by
    induction m with
    | zero =>
      intro a A ha hae hA
      simpa using one' ha hae le_rfl fun x hx => by simpa using hA x hx
    | succ m ih =>
      intro a A ha hae hA
      let S := insert a {x ∈ Ioo a e | v x ≤ A + τ}
      have hSe : ∀ x ∈ S, x ≤ e := by
        rintro x (rfl | hx)
        exacts [hae, hx.1.2.le]
      have hSb : BddAbove S := ⟨e, hSe⟩
      have haS : a ∈ S := mem_insert _ _
      set c := sSup S
      have hac : a ≤ c := le_csSup hSb haS
      have hce : c ≤ e := csSup_le ⟨a, haS⟩ hSe
      have h1 := one' (A := A) ha hac hce fun x hx =>
        ⟨(hA x ⟨hx.1, hx.2.trans_le hce⟩).1, by
          obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ hx.2
          rcases hy with rfl | hy
          · exact absurd hx.1 hxy.not_gt
          · exact (hv (hin ha hce hx) (hin ha le_rfl hy.1) hxy.le).trans hy.2⟩
      have h2 := ih c (A+τ) (ha.trans hac) hce fun x hx => ⟨by
        by_contra! hlt
        exact hx.1.not_ge (le_csSup hSb (Or.inr ⟨⟨hac.trans_lt hx.1, hx.2⟩, hlt.le⟩)), by
          have := (hA x ⟨hac.trans_lt hx.1, hx.2⟩).2
          push_cast at this
          linarith⟩
      refine (h1.join h2 hac hce).mono (le_of_eq ?_)
      push_cast
      ring
  have hz := left_mem_Icc.mpr hze
  have he := right_mem_Icc.mpr hze
  have h0 : 0 ≤ (v e - v z)/τ := div_nonneg (sub_nonneg.mpr (hv hz he hze)) hτ.le
  have h1 := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one ((v e - v z)/τ))
  refine (key ⌊(v e - v z)/τ⌋₊ z (v z) le_rfl hze fun x hx =>
    ⟨hv hz (hin le_rfl le_rfl hx) hx.1.le, by
      linarith [hv (hin le_rfl le_rfl hx) he hx.2.le]⟩).mono ?_
  have := Nat.floor_le h0
  rw [add_comm (1:ℝ)]
  gcongr

end OracleCount.JumpRisk
