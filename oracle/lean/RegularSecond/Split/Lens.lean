module

public import RegularSecond.Split.LensEdges

/-! # A lens for half-integer inverse widths

The fixed origin makes the phase of the grid at 1 equal to the fractional
part of the inverse width. Within a sufficiently narrow relative band about
N, half-integer inverse widths place an edge on the flat part of the lens.
Outside the prescribed phase tolerance all edges miss. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split
open LineValues

namespace Focus

variable {θ θ₁ θ₂ : ℝ → ℝ} {C D L b h η κ ε : ℝ} {N : ℕ} {k : ℤ}

theorem ratio (hw : Win N h) (hN : (0:ℝ) < N) :
    9/10 ≤ 1/h/N ∧ 1/h/N ≤ 11/10 := by
  rw [le_div_iff₀ hN,div_le_iff₀ hN]
  exact ⟨hw.bounds.2.1,hw.bounds.2.2.1⟩

theorem close (hb : band N η h) (hN : (0:ℝ) < N) :
    |1/h/N-1| ≤ η := by
  rw [show 1/h/N-1 = (1/h-N)/N by field_simp,abs_div,abs_of_pos hN,div_le_iff₀ hN]
  exact hb

theorem edge (hw : Win N h) (hN : (0:ℝ) < N) (k : ℤ) :
    (1/h/N) * spot L N h k = L*((k:ℝ) - 1/h - (1/h/N)/2) := by
  have hh := hw.1
  unfold spot coord
  field_simp

theorem peak (P : Prof C (fun _ => 8) θ θ₁ θ₂) (hL : 4 ≤ L)
    (hη : η ≤ 1/(2*L)) (hw : Win N h) (hN : (0:ℝ) < N)
    (hb : band N η h) (hp : phase (1/2) 0 h) : power θ L N h = 8 := by
  obtain ⟨m,hm⟩ := hp
  have hm' := sub_eq_zero.mp (abs_nonpos_iff.mp hm)
  have hq := (ratio hw hN).1
  have hs : |spot L N h ((m:ℤ)+1)| ≤ 1/2 := by
    have he := edge (L := L) hw hN ((m:ℤ)+1)
    push_cast at he
    have he' : 1/h/N * spot L N h ((m:ℤ)+1) = -(L*(1/h/N-1))/2 := by
      rw [he,hm']
      ring
    have hl : 0 < L := by linarith
    have hx := (close hb hN).trans hη
    rw [le_div_iff₀ (by positivity)] at hx
    refine le_of_mul_le_mul_left ?_ (show 0 < 1/h/N by linarith)
    rw [← abs_of_pos (show 0 < 1/h/N by linarith),← abs_mul,he',abs_div,abs_neg,abs_mul,
      abs_of_pos hl,abs_of_pos (show (0:ℝ) < 2 by norm_num),abs_of_pos (show 0 < 1/h/N by linarith)]
    linarith
  rw [hit P hL hw (hs.trans (by norm_num)),P.eq hs]

theorem off (P : Prof C (fun _ => 8) θ θ₁ θ₂) (hL : 4 ≤ L)
    (hκ : 4/κ ≤ L) (hp : 0 < κ) (hη : η ≤ κ)
    (hw : Win N h) (hN : (0:ℝ) < N) (hb : band N η h)
    (hm : ¬ phase (1/2) κ h) : power θ L N h = 0 := by
  refine miss P fun k => lt_of_not_ge fun hk => hm ?_
  have hk' := (loc hL hN hk).1
  have hk0 : 0 < k := by
    have : (0:ℝ) < k*h := lt_of_lt_of_le (by positivity) hk'
    exact_mod_cast pos_of_mul_pos_left this hw.1.le
  obtain ⟨m,hkm⟩ : ∃ m : ℕ, k = (m:ℤ)+1 := ⟨k.toNat-1,by omega⟩
  refine ⟨m,?_⟩
  obtain ⟨hl,hu⟩ := ratio hw hN
  have hs := mul_le_mul_of_nonneg_left hk (show 0 ≤ 1/h/N by linarith)
  have he := edge (L := L) hw hN k
  rw [← abs_of_pos (show 0 < 1/h/N by linarith),← abs_mul,he,
    abs_of_pos (show 0 < 1/h/N by linarith),mul_one,hkm] at hs
  push_cast at hs
  rw [div_le_iff₀ hp] at hκ
  have hq := mul_le_mul_of_nonneg_left ((close hb hN).trans hη) (by linarith : 0 ≤ L)
  rw [← abs_of_pos (show 0 < L by linarith),← abs_mul,abs_of_pos (show 0 < L by linarith)] at hq
  rw [abs_le] at hs hq ⊢
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < L by linarith)
    linarith [hs.2,hq.2]
  · apply le_of_mul_le_mul_left _ (show 0 < L by linarith)
    linarith [hs.1,hq.1]

theorem packet_lens (P : Prof C (fun _ => 8) θ θ₁ θ₂)
    (hD : 0 < D) (hL : 4 ≤ L) (hκ : 4/κ ≤ L) (hp : 0 < κ)
    (hη : η ≤ κ) (hη' : η ≤ 1/(2*L)) (hη'' : η ≤ ε/D) (hN : (0:ℝ) < N)
    (hb : b^2 = D*LineValues.scale N/(16*N)) :
    Lens N D ε η κ (proj (packet (b*(L*N)) L N θ₁)) := by
  have hs := LineValues.scale_nonneg N
  have hi (h : ℝ) (hw : Win N h) :
      proj (packet (b*(L*N)) L N θ₁) h 0 ≤ D*(1/h/N)*LineValues.scale N := by
    rw [response P hL hN hb hw]
    have hq : 0 < 1/h/N := by linarith [(ratio hw hN).1]
    exact (mul_le_mul_of_nonneg_left (cap P hL hw)
      (show 0 ≤ D*LineValues.scale N*(1/h/N)/8 by positivity)).trans (le_of_eq (by ring))
  have hj (h : ℝ) (ha : band N η h) : D-ε ≤ D*(1/h/N) ∧ D*(1/h/N) ≤ D+ε := by
    have hq := (close ha hN).trans hη''
    rw [le_div_iff₀ hD] at hq
    have hq' : |(1/h/N-1)*D| ≤ ε := by rw [abs_mul,abs_of_pos hD]; exact hq
    constructor <;> linarith [(abs_le.mp hq').1,(abs_le.mp hq').2]
  refine ⟨fun h hw => ?_,fun h hw ha => ?_,fun h hw ha hx => ?_,fun h hw ha hm => ?_⟩
  · refine (hi h hw).trans (mul_le_mul_of_nonneg_right ?_ hs)
    nlinarith [(ratio hw hN).2]
  · exact (hi h hw).trans (mul_le_mul_of_nonneg_right (hj h ha).2 hs)
  · rw [response P hL hN hb hw,peak P hL hη' hw hN ha hx]
    exact (mul_le_mul_of_nonneg_right (hj h ha).1 hs).trans (le_of_eq (by ring))
  · rw [response P hL hN hb hw,off P hL hκ hp hη hw hN ha hm,mul_zero]

end Focus

/-- A smooth lens with phase tolerance κ and relative bandwidth η. -/
theorem lens : LensLemma := by
  intro ρ τ D ε κ hρ _ hτ hD hε hκ
  obtain ⟨C,hC,θ,θ₁,θ₂,P⟩ := Focus.profile
  let L := max 4 (4/κ)
  have hL : 4 ≤ L := le_max_left _ _
  have hl : 0 < L := by linarith
  let η := min κ (min (1/(2*L)) (ε/D))
  have hη : η ≤ κ := min_le_left _ _
  have hη' : η ≤ min (1/(2*L)) (ε/D) := min_le_right _ _
  refine ⟨η,by unfold η; positivity,hη,?_⟩
  filter_upwards [Focus.amplitude hτ hD L C,eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2/ρ)] with N ⟨b,hb,hb',he⟩ hn hn'
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h0 : (0:ℝ) < N := by linarith
  have hr : 1/(N:ℝ) ≤ ρ/2 := by
    rw [div_le_iff₀ hρ] at hn'
    rw [div_le_iff₀ h0]
    linarith
  exact ⟨_,_,Focus.piece P hC hτ hL hN hr hb he,Focus.packet_lens P hD hL
    (le_max_right _ _) hκ hη (le_min_iff.mp hη').1 (le_min_iff.mp hη').2 h0 hb'⟩

end OracleCount.RegularSecond.Split
