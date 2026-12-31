module
public import GridCounts.StableVisitHighEnd
public import GridCounts.StableVisitApart
public import GridCounts.StableBlockDistance
import Mathlib.Tactic

/-! # Disjoint strips from two high vertices on the same side

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Extend the first reference edge as a line. Every reference chord stays
within the squared span of this line. The difference of the rival chord
and the line is affine, so its endpoint bounds persist between the two
high vertices.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem visit_chord_range {W : ℝ → ℝ} {p q t u v : ℝ}
    (hpq : p < q) (hpt : p ≤ t) (htq : t ≤ q) :
    let f := fun z => splitChord W z p q - splitChord W z u v
    (W p - splitChord W p u v ≤ f t ∧ f t ≤ W q - splitChord W q u v) ∨
    (W q - splitChord W q u v ≤ f t ∧ f t ≤ W p - splitChord W p u v) := by
  intro f
  have h₁ : W p - splitChord W p u v = f p := by simp [f,splitChord]
  have h₂ : W q - splitChord W q u v = f q := by
    simp [f,splitChord,(sub_pos.mpr hpq).ne']
  rw [h₁,h₂]
  let s := edgeSlope W p q - edgeSlope W u v
  have step (a b : ℝ) : f b - f a = s*(b-a) := by
    unfold f s edgeSlope splitChord
    ring
  rcases le_total 0 s with hs|hs
  · exact .inl ⟨sub_nonneg.mp ((step p t).symm ▸ mul_nonneg hs (sub_nonneg.mpr hpt)),
      sub_nonneg.mp ((step t q).symm ▸ mul_nonneg hs (sub_nonneg.mpr htq))⟩
  exact .inr ⟨sub_nonpos.mp ((step t q).symm ▸ mul_nonpos_of_nonpos_of_nonneg hs
    (sub_nonneg.mpr htq)),sub_nonpos.mp ((step p t).symm ▸
      mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hpt))⟩

theorem visit_high_tubes {S : Set ℝ} {L D B p q : ℝ} {x : ℕ → ℝ} {W : ℝ → ℝ}
    {j a b i k : ℕ} (hx : Route S 0 L x j) (ox : BestPath S (fee W id 0) x j)
    (hb : b ≤ j) (hD : x b - x a ≤ D) (hpq : p < q)
    (hai : a ≤ i) (hib : i < b) (hak : a ≤ k) (hkb : k < b)
    (hp : x i < p) (hp' : p < x (i+1)) (hq : x k < q) (hq' : q < x (k+1))
    (h₁ : B < |W p - splitChord W p (x i) (x (i+1))|)
    (h₂ : B < |W q - splitChord W q (x k) (x (k+1))|)
    (hprod : 0 < (W p - splitChord W p (x i) (x (i+1))) *
      (W q - splitChord W q (x k) (x (k+1)))) (hB : 8*D^2 ≤ B) :
    ∀ l r, a ≤ l → l < r → r ≤ b →
      Disjoint (visitTube W D (x l) (x r)) (visitTube W D p q) := by
  intro l r hal hlr hrb
  have hdist {n} (hn : n ≤ b) : x n - x a ≤ D :=
    (sub_le_sub (hx.mono.monotoneOn (hn.trans hb) hb hn) le_rfl).trans hD
  have h₃ := ox.chord_distance hai (hib.trans_le hb) (hdist hib) hp.le hp'.le
  have h₄ := ox.chord_distance hak (hkb.trans_le hb) (hdist hkb) hq.le hq'.le
  have hlb := hlr.le.trans hrb
  have hlt := hx.mono (hlb.trans hb) (hrb.trans hb) hlr
  refine Set.disjoint_left.mpr ?_
  rintro ⟨t,z⟩ ⟨⟨hl,hr⟩,hz⟩ ⟨⟨hpt,htq⟩,hz'⟩
  change |z - splitChord W t (x l) (x r)| ≤ 2*D^2 at hz
  change |z - splitChord W t p q| ≤ 2*D^2 at hz'
  have h₅ : |splitChord W t (x l) (x r) - splitChord W t (x a) (x (a+1))| ≤ D^2 := by
    refine chord_between ?_ ?_ hl hr
    · rw [show splitChord W (x l) (x l) (x r) = W (x l) by simp [splitChord]]
      exact ox.knot_distance hal (hlb.trans hb) (hdist hlb)
    rw [show splitChord W (x r) (x l) (x r) = W (x r) by
      simp [splitChord,(sub_pos.mpr hlt).ne']]
    exact ox.knot_distance (hal.trans hlr.le) (hrb.trans hb) (hdist hrb)
  have h₆ : |splitChord W t p q - splitChord W t (x a) (x (a+1))| ≤ 5*D^2 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h₅,abs_le.mp hz,abs_le.mp hz']
  have he := visit_chord_range (W:=W) (u:=x a) (v:=x (a+1)) (t:=t) hpq hpt htq
  rcases mul_pos_iff.mp hprod with ⟨hp₀,hq₀⟩|⟨hp₀,hq₀⟩
  · rw [abs_of_pos hp₀] at h₁
    rw [abs_of_pos hq₀] at h₂
    rcases he with he|he <;>
      linarith only [he,h₁,h₂,hB,abs_le.mp h₃,abs_le.mp h₄,abs_le.mp h₆,sq_nonneg D]
  rw [abs_of_neg hp₀] at h₁
  rw [abs_of_neg hq₀] at h₂
  rcases he with he|he <;>
    linarith only [he,h₁,h₂,hB,abs_le.mp h₃,abs_le.mp h₄,abs_le.mp h₆,sq_nonneg D]

end OracleCount.GridCone
