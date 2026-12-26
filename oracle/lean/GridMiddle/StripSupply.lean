module

public import GridMiddle.Cover
public import GridMiddle.Transfer
public import GridFine.FineLower

/-! A deterministic deletion via off_strip followed by a fixed-sample
window bound. The auxiliary strip β,W controls which heights are deleted. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle
open GridFine

/-- Uniformly over minimizers, transfer the observations outside a deterministic
cover of rational centers to sites. The cover includes the grid rounding cost. -/
theorem strip_sites : ∃ c D M θ : ℝ, 0 < c ∧ 1 ≤ D ∧ 0 ≤ M ∧ 0 < θ ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (G W b : ℕ) (β a radius : ℝ),
    let T := (n:ℝ)^(1/3:ℝ)
    D*T ≤ G → D ≤ a → a ≤ T → 0 < β → 64 ≤ β*W →
    256*G/(β*W)*(1+log (⌊4/β⌋₊:ℝ)) + 128*((n:ℝ)/G)*(M/T)*G/β^2 + 128*((n:ℝ)/G)/β^2 ≤ θ*G →
    (n:ℝ)*(b/(G:ℝ)) ≤ a → 11*a ≤ radius →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw linearLaw n).real Eᶜ ≤ ε + G*exp (-4*a) ∧
      ∀ X ∈ E, ∀ B, GridMinimizer X G B → ∀ m g, GridSeq B G m g →
        c*T^2*b ≤ 8*(((nearSites X B G m g (fun v => ¬ BadHeight β W v) radius ((M+1)/T)).card:ℝ) + m*b) := by
  obtain ⟨c,D,M,θ,hc,hD,hM,hθ,hs⟩ := off_strip
  refine ⟨c,D,M,θ,hc,hD,hM,hθ,?_⟩
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hs ε hε,ht.eventually_ge_atTop (2*M),eventually_ge_atTop 1]
    with n hs' hT hn G W b β a radius T hG ha haT hβ hw hbudget hb hr
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < T := ha0.trans_le haT
  have hg0 : 0 < G := by exact_mod_cast (lt_of_lt_of_le (mul_pos (by linarith : 0 < D) ht0) hG)
  have hmt : M/T ≤ 1/2 := (div_le_iff₀ ht0).mpr (by change 2*M ≤ T at hT; linarith)
  let I := badCells n G W β M T
  obtain ⟨E,hEm,hEp,hE⟩ := hs' G I hG (Finset.filter_subset _ _)
    ((harmonic_cover hn hg0 hβ hw hM ht0 hmt).trans hbudget)
  obtain ⟨F,hFm,hFp,hF⟩ := window_bound n G b (8*a)
  have hzero : ∀ᵐ X ∂iidLaw linearLaw n,
      (∀ i, X i ∈ Ioo (0:ℝ) 1) ∧ Function.Injective (sampleTimes n X).2 :=
    (linearLaw_pi_interior n).and (sampleTimes_injective n)
  obtain ⟨Z,hZ,hZm,hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp hzero)
  refine ⟨(Eᶜ ∪ Fᶜ ∪ Z)ᶜ,((hEm.compl.union hFm.compl).union hZm).compl,?_,?_⟩
  · rw [compl_compl]
    refine (measureReal_union_le _ _).trans ?_
    rw [show (iidLaw linearLaw n).real Z = 0 by simp [measureReal_def,hZ0],add_zero]
    exact (measureReal_union_le _ _).trans (add_le_add hEp
      (hFp.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _))))
  intro X hx B h m g s
  have hxE : X ∈ E := by by_contra hh; exact hx (.inl (.inl hh))
  have hxF : X ∈ F := by by_contra hh; exact hx (.inl (.inr hh))
  have hxZ := not_not.mp (fun hh => hx (.inr (hZ (show X ∈ _ from hh))))
  have hobs := hE X hxE hxZ.1 hxZ.2 B h a ha haT
  let S := Finset.univ.filter fun i : Fin n =>
    (⌊(G:ℝ)*X i⌋₊ ∉ I ∧ ∃ e ∈ B, X i ∈ Ico e.1 e.2 ∧
      |sampleHeight X e.1 e.2 - density (X i)| ≤ M/T) ∧ |drift X B (X i)| ≤ a
  change c*a*T^2 ≤ (S.card:ℝ) at hobs
  apply le_of_mul_le_mul_left _ ha0
  have h1 : a*(c*T^2*b) ≤ (S.card:ℝ)*b := by
    linarith only [mul_le_mul_of_nonneg_right hobs (Nat.cast_nonneg (α := ℝ) b)]
  rw [← mul_assoc a 8,mul_comm a 8]
  refine h1.trans (transfer_sites h s hxZ.1 hn hg0 (hF X hxF) (by positivity)
    (a := a) (by linarith) S _ ?_)
  intro i hi
  obtain ⟨⟨hI,he⟩,hd⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨e,hem,hxe,hnear⟩ := he
  obtain ⟨j,hj,rfl⟩ := s.all e hem
  refine ⟨hd,j,hj,hxe,?_,good_height hn hg0 h.valid s (hxZ.1 i) hI
    ⟨_,hem,hxe,hnear⟩ hj hxe,?_⟩
  · have hdens := density_bounds (Ioo_subset_Icc_self (hxZ.1 i))
    simp only at hnear
    obtain ⟨hlo,hhi⟩ := abs_le.mp hnear
    exact abs_le.mpr ⟨by linarith [hdens.1],by linarith [hdens.2]⟩

  · rw [h.valid.histogram_eq X hem hxe, add_div]
    refine add_le_add hnear ?_
    have ht1 : 1 ≤ T := hD.trans (ha.trans haT)
    have hnt : (n:ℝ) = T^3 := (cube_scale n).2.1
    have hbt : T^3*(b/(G:ℝ)) ≤ T := by rw [← hnt]; exact hb.trans haT
    rw [le_div_iff₀ ht0]
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht0)).mp
    linarith only [hbt,show T ≤ T^2 from le_self_pow₀ ht1 two_ne_zero]

end OracleCount.GridMiddle
