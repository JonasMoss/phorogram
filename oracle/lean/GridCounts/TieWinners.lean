module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # Simultaneous minima of two families of quadratics

For oracle/notes/ratio-one-general.md, §5, Step 3a(c).
Insert the quadratics in order of increasing leading coefficient.
Each insertion wins on an interval, so it adds at most two changes
of minimizer. An integer rank records the pieces of the envelope.
Adding the two ranks gives a common refinement for the two families.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Before, inside and after an interval. The interval may be empty. -/
private theorem interval_rank (P : ℝ → Prop)
    (hp : ∀ {x y z : ℝ}, x ≤ y → y ≤ z → P x → P z → P y) :
    ∃ r : ℝ → ℕ, Monotone r ∧ (∀ x, r x ≤ 2) ∧ ∀ x, P x ↔ r x = 1 := by
  classical
  let r := fun x => if P x then 1 else if ∃ t ≤ x, P t then 2 else 0
  refine ⟨r, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : P x
    · have hy : ∃ t ≤ y, P t := ⟨x,hxy,hx⟩
      simp [r,hx,hy]
      split <;> decide
    by_cases h : ∃ t ≤ x, P t
    · obtain ⟨t,ht,hp'⟩ := h
      have hy : ¬ P y := fun h' => hx (hp ht hxy hp' h')
      have ht' : ∃ t ≤ y, P t := ⟨t,ht.trans hxy,hp'⟩
      simp [r,hx,hy,ht']
      split <;> decide
    simp [r,hx,h]
  · intro x
    unfold r
    split_ifs <;> decide
  · intro x
    unfold r
    split_ifs <;> simp_all

private theorem split_ranks {r s : ℝ → ℕ} (hr : Monotone r) (hs : Monotone s)
    {x y : ℝ} (h : r x + s x = r y + s y) : r x = r y ∧ s x = s y := by
  rcases le_total x y with h'|h'
  · have := hr h'
    have := hs h'
    omega
  · have := hr h'
    have := hs h'
    omega

/-- One minimizer works on each level set of the rank. There are
at most twice the family size minus one levels. -/
private theorem quadratic_ranks {L : Finset ℝ} (hl : L.Nonempty) (A B C : ℝ → ℝ) :
    ∃ r : ℝ → ℕ, Monotone r ∧ (∀ x, r x + 2 ≤ 2*L.card) ∧
      ∀ x, ∃ i ∈ L, ∀ y, r x = r y → ∀ j ∈ L,
        A i*y^2 + B i*y + C i ≤ A j*y^2 + B j*y + C j := by
  classical
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    obtain ⟨a,ha,hmax⟩ := L.exists_max_image A hl
    by_cases h : (L.erase a).Nonempty
    · obtain ⟨r,hr,hrb,hw⟩ := ih _ (Finset.erase_ssubset ha) h
      let F := fun i z => A i*z^2 + B i*z + C i
      let P := fun z => ∀ j ∈ L, F a z ≤ F j z
      have hp : ∀ {x y z : ℝ}, x ≤ y → y ≤ z → P x → P z → P y := by
        intro x y z hxy hyz hx hz j hj
        rcases hxy.eq_or_lt with rfl|hlt
        · exact hx j hj
        have hxz := hlt.trans_le hyz
        apply sub_nonpos.mp
        apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr hxz)
        have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyz)
          (sub_nonpos.mpr (hx j hj))
        have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy)
          (sub_nonpos.mpr (hz j hj))
        have h₃ := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hmax j hj))
          (sub_nonneg.mpr hxy)) (sub_nonneg.mpr hyz)) (sub_nonneg.mpr hxz.le)
        unfold F at *
        linarith only [h₁,h₂,h₃]
      obtain ⟨s,hs,hsb,hsP⟩ := interval_rank P hp
      refine ⟨fun x => r x + s x, hr.add hs, ?_, ?_⟩
      · intro x
        change r x + s x + 2 ≤ _
        have hb := hrb x
        have := hsb x
        rw [Finset.card_erase_of_mem ha] at hb
        omega
      intro x
      by_cases hx : P x
      · refine ⟨a,ha,?_⟩
        intro y he
        exact (hsP y).mpr ((split_ranks hr hs he).2 ▸ (hsP x).mp hx)
      obtain ⟨i,hi,hmin⟩ := hw x
      refine ⟨i,Finset.mem_of_mem_erase hi,?_⟩
      intro y he j hj
      obtain ⟨her,hes⟩ := split_ranks hr hs he
      by_cases heq : j = a
      · subst j
        by_contra! hia
        apply hx
        apply (hsP x).mpr
        rw [hes, ← hsP y]
        intro k hk
        rcases eq_or_ne k a with rfl|hne
        · exact le_rfl
        exact hia.le.trans (hmin y her k (Finset.mem_erase.mpr ⟨hne,hk⟩))
      exact hmin y her j (Finset.mem_erase.mpr ⟨heq,hj⟩)
    have he : L = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha,
      fun j hj => by_contra fun hne => h ⟨j,Finset.mem_erase.mpr ⟨hne,hj⟩⟩⟩
    subst L
    refine ⟨fun _ => 0,monotone_const,by simp,?_⟩
    simp

/-- A linear number of candidate pairs covers the two envelopes together.
At every height some pair attains both minima, including at ties. -/
theorem tie_winners {L R : Finset ℝ} (hl : L.Nonempty) (hr : R.Nonempty)
    (A B C D E F : ℝ → ℝ) :
    ∃ s : Finset (ℝ × ℝ), s.card ≤ 2*(L.card+R.card) ∧
      (∀ q ∈ s, q.1 ∈ L ∧ q.2 ∈ R) ∧
      ∀ z : ℝ, ∃ q ∈ s,
        (∀ i ∈ L, A q.1*z^2 + B q.1*z + C q.1 ≤ A i*z^2 + B i*z + C i) ∧
        (∀ i ∈ R, D q.2*z^2 + E q.2*z + F q.2 ≤ D i*z^2 + E i*z + F i) := by
  obtain ⟨r,hrm,hrb,hu⟩ := quadratic_ranks hl A B C
  obtain ⟨s,hsm,hsb,hv⟩ := quadratic_ranks hr D E F
  choose u hul hum using hu
  choose v hvr hvm using hv
  let t := fun z => r z + s z
  let pair := fun i => (u (Function.invFun t i), v (Function.invFun t i))
  refine ⟨(Finset.range (2*(L.card+R.card))).image pair,
    Finset.card_image_le.trans (Finset.card_range _).le, ?_, ?_⟩
  · intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨hul _,hvr _⟩
  intro z
  have hz : t z < 2*(L.card+R.card) := by
    unfold t
    have := hrb z
    have := hsb z
    omega
  obtain ⟨h₁,h₂⟩ := split_ranks hrm hsm (Function.invFun_eq (f := t) (b := t z) ⟨z,rfl⟩)
  exact ⟨pair (t z),Finset.mem_image.mpr ⟨t z,Finset.mem_range.mpr hz,rfl⟩,
    hum _ z h₁,hvm _ z h₂⟩

end OracleCount.GridCone
