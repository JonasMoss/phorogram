module

public import PseudoRegular.NetCount
import Mathlib.Tactic

/-! Every nonempty prefix in a sampling test is covered by a distinct code. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

theorem net_cover {D k : ℕ} (hD : 0 < D) {R : Bins} (hr : FreePartition R) (hk : R.card ≤ k)
    {d : ℝ × ℝ → ℝ} {m : ℝ × ℝ → ℕ}
    (hd : ∀ e ∈ R, 1/(D:ℝ) ≤ d e) (hm : ∀ e ∈ R, m e * d e ≤ width e) :
    let active := R.filter fun e => 0 < m e
    let g := fun e : ℝ × ℝ => encode D e.1 (d e) (m e)
    let S := active.image g
    Packed D S ∧ S.card ≤ k ∧ InjOn g (↑active : Set _) ∧
      ∀ e ∈ active, ∀ i ≤ m e, e.1 + i*d e - (g e).knot D i ∈ Ico (0:ℝ) (1/D) := by
  intro active g S
  have ha (e) (he : e ∈ active) := (Finset.mem_filter.mp he).1
  have hp (e) (he : e ∈ active) := (Finset.mem_filter.mp he).2
  have valid (e) (he : e ∈ active) :
      (g e).l < (g e).mark ∧ (g e).mark ≤ (g e).r ∧ (g e).r ≤ D := by
    have hh := ha e he
    obtain ⟨hl,_,hu⟩ := hr.proper _ hh
    refine ⟨Nat.lt_add_of_pos_right (hp _ he),encode_length hD hl (hd _ hh),?_⟩
    have hm' := hm e hh
    unfold width at hm'
    exact Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith))
  have sep (e) (he : e ∈ active) (z) (hz : z ∈ active) :
      e = z ∨ (g e).r ≤ (g z).l ∨ (g z).r ≤ (g e).l := by
    have he' := ha e he
    have hz' := ha z hz
    have h1 := hm e he'
    have h2 := hm z hz'
    unfold width at h1 h2
    rcases hr.sep _ he' _ hz' with a|a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl (encode_order (by linarith) _ _))
    · exact Or.inr (Or.inr (encode_order (by linarith) _ _))
  refine ⟨⟨?_,?_⟩,Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hk),?_,?_⟩
  · intro c hc
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hc
    exact valid _ he
  · intro c hc b hb
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
    exact (sep e he z hz).imp_left (congrArg g)
  · intro e he z hz heq
    have hlt := (valid e he).1.trans_le (valid e he).2.1
    rcases sep e he z hz with a|a|a
    · exact a
    · exact (hlt.not_ge (a.trans_eq (congrArg Code.l heq.symm))).elim
    · exact (hlt.not_ge ((congrArg Code.r heq).trans_le a)).elim
  · intro e he i hi
    exact encode_knot hD (hr.proper _ (ha _ he)).1
      ((by positivity : (0:ℝ) ≤ 1/D).trans (hd _ (ha _ he))) (hp _ he) hi

end OracleCount.PseudoRegular
