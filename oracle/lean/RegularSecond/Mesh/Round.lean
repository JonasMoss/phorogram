module
public import RegularSecond.Mesh.Edge

/-! # Rounding inverse widths and phases while preserving the level index -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Mesh
open LineFormula
variable {f v : ℝ → ℝ} {Ω : Set ℝ} {h a w b δ : ℝ} {j : ℤ} {n : ℕ}

variable {B : Set (ℝ × ℝ)} {R : ℝ}

def continuousFamily (Ω : Set ℝ) (B : Set (ℝ × ℝ)) : Prop :=
  (B = freeGrids ∧ Ω = univ) ∨ B = fixedGrids

theorem continuousFamily.mem (H : continuousFamily Ω B) : B ∈ lineFamilies Ω :=
  H.imp_right Or.inl

/-- The phase is normalized to [0,1) before snapping. -/
def fine (B : Set (ℝ × ℝ)) (R : ℝ) : Set (ℝ × ℝ) :=
  {G | G ∈ B ∧ ∃ j k : ℕ, 0 < j ∧ (k:ℝ) < R ∧
    1/G.1 = j/R ∧ G.2/G.1 = k/R}

theorem sub : fine B R ⊆ B := fun _ h => h.1

theorem countable (H : continuousFamily Ω B) : (fine B R).Countable := by
  refine (countable_range fun p : ℕ × ℕ => (1 / (p.1/R), (p.2/R)*(1/(p.1/R)))).mono ?_
  rintro ⟨w,b⟩ ⟨hG,j,k,_,_,hj,hk⟩
  have hw : 0 < w := (fits_of_mem H.mem hG).1
  change 1 / w = _ at hj
  change b / w = _ at hk
  refine ⟨(j,k),?_⟩
  simp only [← hj,← hk,one_div_one_div,div_mul_cancel₀ _ hw.ne']

theorem nonempty (H : continuousFamily Ω B) (hR : 0 < R) : (fine B R).Nonempty := by
  refine ⟨(R,0),?_,1,0,one_pos,by simpa,by simp,by simp⟩
  rcases H with ⟨rfl,_⟩ | rfl
  · exact hR
  · exact ⟨hR,rfl⟩

/-- One of the two neighbouring lattice points lies in the same half-open cell. -/
private theorem snap {x : ℝ} {m : ℕ} (hR : 2 ≤ R) (hm : 1 ≤ m)
    (hx : m ≤ x) (hu : x < m + 1) :
    ∃ j : ℕ, 0 < j ∧ (m:ℝ) ≤ j/R ∧ j/R < m + 1 ∧ |(j:ℝ)/R-x| ≤ 1/R := by
  have hr : 0 < R := by linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ := Nat.floor_le (show 0 ≤ x*R by apply mul_nonneg _ hr.le; linarith)
  have h₂ := Nat.lt_floor_add_one (x*R)
  have h₃ := mul_le_mul_of_nonneg_right hx hr.le
  have h₄ := mul_lt_mul_of_pos_right hu hr
  by_cases h : (m:ℝ)*R ≤ ⌊x*R⌋₊
  · refine ⟨⌊x*R⌋₊,?_, (le_div_iff₀ hr).mpr h, (div_lt_iff₀ hr).mpr (by linarith),?_⟩
    · exact_mod_cast (show (0:ℝ) < ⌊x*R⌋₊ by nlinarith)
    · rw [div_sub' hr.ne', abs_div, abs_of_pos hr, div_le_div_iff_of_pos_right hr,abs_le]
      constructor <;> linarith
  · refine ⟨⌊x*R⌋₊+1,by omega,?_,?_,?_⟩
    · rw [le_div_iff₀ hr]; push_cast; linarith
    · rw [div_lt_iff₀ hr]; push_cast; linarith
    · rw [div_sub' hr.ne', abs_div, abs_of_pos hr, div_le_div_iff_of_pos_right hr,abs_le]
      push_cast; constructor <;> linarith

private theorem cost (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) {K : ℝ}
    (hK : 0 < K) (hs : ∀ x, f x ≠ 0 → |x| ≤ K)
    (hR : 2 * (K+2) < R) (H : Fits Ω h a) (W : Fits Ω w b)
    (hw : w ≤ 1) (hd : |1/w - 1/h| ≤ 1/R) (ha : |b/w - a/h| ≤ 1/R) :
    bias f w b ≤ bias f h a + 32 * ((K+2)/R*h) * h * (∫ t, v t^2) := by
  have hr : 0 < R := by linarith
  have hh := H.1
  have hw0 := W.1
  refine move hΩ hf H W (by positivity) ?_ ?_
  · rw [← mul_assoc,← mul_div_assoc]
    exact mul_lt_of_lt_one_left hh ((div_lt_one hr).mpr hR)
  intro j x hx hne
  have hz := abs_le.mp (hs x hne)
  have e (u : ℝ) (hy : |b + u*w| ≤ K+1) :
      |b + u*w - (a + u*h)| ≤ (K+2)/R*h := by
    let y := b + u*w
    have eq : b + u*w - (a + u*h) = ((b/w - a/h) - y*(1/w-1/h))*h := by
      unfold y; field_simp; ring
    rw [eq,abs_mul,abs_of_pos hh]
    apply mul_le_mul_of_nonneg_right _ hh.le
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    calc
      _ ≤ 1/R + (K+1)*(1/R) := by gcongr
      _ = _ := by ring
  have h1 := hx.1
  have h2 := hx.2
  exact ⟨e j (abs_le.mpr (by constructor <;> linarith)),
    e (j+1) (abs_le.mpr (by constructor <;> linarith))⟩

theorem round_bias (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (H : continuousFamily Ω B)
    {K : ℝ} (hK : 0 < K) (hs : ∀ x, f x ≠ 0 → |x| ≤ K)
    (hR : 2 * (K+2) < R) {m : ℕ} (hm : 1 ≤ m) (hG : (h,a) ∈ B)
    (hl : m ≤ 1/h) (hu : 1/h < m+1) (hn : 0 < n) :
    ∃ G ∈ fine B R, m ≤ 1/G.1 ∧ 1/G.1 < m+1 ∧
      risk f n G.1 G.2 ≤ risk f n h a + 1/R/n +
        (1+1/(n:ℝ)) * (32*((K+2)/R*h)*h*(∫ t, v t^2)) := by
  have hr : 0 < R := by linarith
  have hh : 0 < h := (fits_of_mem H.mem hG).1
  obtain ⟨j,hj,hl',hu',hd⟩ := snap (by linarith : 2 ≤ R) hm hl hu
  let p := Int.fract (a/h)
  let k := ⌊p*R⌋₊
  let w := 1/((j:ℝ)/R)
  let b := k/R*w
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ 1 := (one_div_le_one_div_of_le one_pos
    (le_trans (by exact_mod_cast hm : (1:ℝ) ≤ m) hl')).trans (by norm_num)
  have hp : 0 ≤ p := Int.fract_nonneg _
  have hk : (k:ℝ) ≤ p*R := Nat.floor_le (by positivity)
  have hkr := hk.trans_lt (mul_lt_of_lt_one_left hr (show p < 1 from Int.fract_lt_one _))
  have hz : (w,b) ∈ B ∧ (h,p*h) ∈ B := by
    rcases H with ⟨rfl,_⟩ | rfl
    · exact ⟨hw,hh⟩
    · have he : a = 0 := hG.2
      exact ⟨⟨hw,by simp [b,k,p,he]⟩,hh,by simp [p,he]⟩
  have he : 1/w = j/R := one_div_one_div _
  have hb : b/w = k/R := mul_div_cancel_right₀ _ hw.ne'
  have hp' : |b/w - (p*h)/h| ≤ 1/R := by
    rw [hb,mul_div_cancel_right₀ _ hh.ne',div_sub' hr.ne',abs_div,abs_of_pos hr,
      div_le_div_iff_of_pos_right hr,abs_le]
    have : p * R < (k:ℝ)+1 := Nat.lt_floor_add_one _
    constructor <;> linarith
  have hbnd := cost hΩ hf hK hs hR (fits_of_mem H.mem hz.2) (fits_of_mem H.mem hz.1)
    hw' (by rw [he]; exact hd) hp'
  have eq : risk f n h a = risk f n h (p*h) := by
    have e : p*h = a - ⌊a/h⌋*h := by unfold p Int.fract; field_simp
    simp only [risk,e,LineGap.loss_shift f hh]
  refine ⟨(w,b),⟨hz.1,j,k,hj,hkr,he,hb⟩,hl'.trans_eq he.symm,he.trans_lt hu',?_⟩
  change risk f n w b ≤ _
  rw [eq,hf.risk_bias hΩ hw hn,hf.risk_bias hΩ hh hn,he]
  have hn' : (0:ℝ) < n := by positivity
  have hd' := div_le_div_of_nonneg_right (abs_le.mp hd).2 hn'.le
  rw [sub_div] at hd'
  have hbd := div_le_div_of_nonneg_right hbnd hn'.le
  simp only [div_eq_mul_inv] at hbd hbnd hd' ⊢
  linarith only [hbd,hbnd,hd']

end OracleCount.RegularSecond.Mesh
