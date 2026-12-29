module
public import GridCounts.StableScale
import Mathlib.Tactic

/-! # Rounding the endpoint slide to the lattice

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the dyadic depth first. For each fixed depth, the lattice mesh
is eventually small enough that rounding the spacing up costs at most
one unit in the rescaled length of a cell.
-/

open Real Filter
open scoped Topology
namespace OracleCount.GridCone

private theorem slide_depth (c : ℕ) :
    ∀ᶠ d : ℕ in atTop, 1024*(100*(((c*d:ℕ):ℝ)+1))^2 ≤ (2:ℝ)^d := by
  let C : ℝ := 100*(c+1)
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)).eventually
      (ge_mem_nhds (by positivity : (0:ℝ) < 1/(1024*C^2)))] with d hd h
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h₁ : (d:ℝ)^2 ≤ 1/(1024*C^2)*2^d := (div_le_iff₀ (by positivity)).mp h
  push_cast
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 100*(c*(d:ℝ)+1))
    (show 100*(c*(d:ℝ)+1) ≤ C*d by unfold C; linarith only [hd']) 2
  field_simp at h₁
  linarith only [h₁,h₂]

private theorem slide_round {u X Z : ℝ} (hu : 0 < u) (hX : 0 < X)
    (hZ : 0 < Z) (hz : u*Z ≤ 1) :
    ∃ m : ℕ, X ≤ (m:ℝ)*u*Z ∧ (m:ℝ)*u*Z ≤ X+1 := by
  let m := ⌈X/(u*Z)⌉₊
  refine ⟨m,?_,?_⟩
  · rw [mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hm : (m:ℝ) < X/(u*Z)+1 := Nat.ceil_lt_add_one (by positivity)
  have h := mul_lt_mul_of_pos_right hm (mul_pos hu hZ)
  rw [add_mul,div_mul_cancel₀ _ (by positivity)] at h
  linarith only [h,hz]

/-- The shift count and the oscillation depth have independent exponents
`j` and `c`. At any positive step exponent `f`, the number of steps
per cell eventually exceeds the quadratic depth requirement. -/
public theorem slide_scale_general {G : ℝ} (hG : 0 < G)
    {a j e f : ℕ} (ha : 0 < a) (hf : 0 < f) (c : ℕ) (he : 16*a = f+j+e) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let D := (2:ℝ)^(8*a*d)/t^2
      let γ := G/t^6
      let n : ℕ := 2^(j*d)
      let J := c*d
      ∃ m : ℕ,
        let g := (m:ℝ)*u
        let h := n*g
        let L := 2^(f*d)*h
        0 < g ∧ 1024*(100*((J:ℝ)+1))^2*h ≤ L ∧ 8*h ≤ D ∧ 32*γ < D^2*g ∧
          L*2^(2*J) ≤ 1 ∧ 1/(2^(e*d)*t^2) ≤ L ∧ L ≤ (64*G+2)/(2^(e*d)*t^2) := by
  filter_upwards [slide_depth c,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop
      (8*(64*G+2))] with d hd hG'
  have hdepth : 1024*(100*(((c*d:ℕ):ℝ)+1))^2 ≤ (2:ℝ)^(f*d) :=
    hd.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ hf))
  filter_upwards [self_mem_nhdsWithin,stable_large_scale.eventually_ge_atTop 1,
    stable_large_scale.eventually_ge_atTop (2^(16*a*d)),
    stable_large_scale.eventually_ge_atTop ((64*G+2)*2^(2*(c*d)))] with u hu ht ht' ht''
  change 0 < u at hu
  intro t D γ n J
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hmesh : u*(2^(16*a*d)*t^2) ≤ 1 := by
    have h₁ : (2:ℝ)^(16*a*d) ≤ t^3 := ht'.trans (le_self_pow₀ ht (by decide : 3 ≠ 0))
    calc
      _ ≤ u*(t^3*t^2) := by gcongr
      _ = 1 := by rw [← pow_add]; exact (jump_units hu (t := t) rfl).1
  obtain ⟨m,hl,hr⟩ := slide_round hu (by positivity : 0 < 64*G+1) (by positivity) hmesh
  refine ⟨m,?_⟩
  intro g h L
  have hg : 0 < g := pos_of_mul_pos_left ((by positivity : 0 < 64*G+1).trans_le hl)
    (by positivity)
  have hh : 0 < h := by unfold h n; positivity
  have hL : 0 < L := by unfold L; positivity
  have hscale : g*(2^(16*a*d)*t^2) = L*(2^(e*d)*t^2) := by
    unfold L h n
    push_cast
    rw [show 16*a*d = f*d+j*d+e*d by rw [he]; ring,pow_add,pow_add]
    ring
  have hhi : L*(2^(e*d)*t^2) ≤ 64*G+2 := hscale.symm.trans_le (hr.trans_eq (by ring))
  have hlo : 1 ≤ L*(2^(e*d)*t^2) :=
    (show 1 ≤ 64*G+1 by linarith only [hG]).trans (hl.trans_eq hscale)
  have hLt : L*t^2 ≤ 64*G+2 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg t)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) hL.le).trans hhi
  refine ⟨hg,mul_le_mul_of_nonneg_right hdepth hh.le,?_,?_,?_,
    (div_le_iff₀ (by positivity)).mpr hlo,(le_div_iff₀ (by positivity)).mpr hhi⟩
  · have h₁ : h ≤ L := le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
    apply (le_div_iff₀ (show 0 < t^2 by positivity)).mpr
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h₁ (sq_nonneg t)).trans hLt)
      (by norm_num : (0:ℝ) ≤ 8)).trans (hG'.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (by positivity))))
  · have he : D^2*g*t^6 = g*(2^(16*a*d)*t^2) := by
      unfold D
      rw [div_pow,← pow_mul,show 8*a*d*2 = 16*a*d by ring]
      field_simp
    unfold γ
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity),he]
    exact (show 32*G < 64*G+1 by linarith only [hG]).trans_le hl
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht₀)
  rw [one_mul,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hLt (by positivity)).trans
    (ht''.trans (le_self_pow₀ ht (by decide : 2 ≠ 0)))

public theorem slide_scale {G : ℝ} (hG : 0 < G) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let D := (2:ℝ)^(8*d)/t^2
      let γ := G/t^6
      let n : ℕ := 2^(9*d)
      let J := 9*d
      ∃ m : ℕ,
        let g := (m:ℝ)*u
        let h := n*g
        let L := 2^d*h
        0 < g ∧ 1024*(100*((J:ℝ)+1))^2*h ≤ L ∧ 8*h ≤ D ∧ 32*γ < D^2*g ∧
          L*2^(2*J) ≤ 1 ∧ 1/(2^(6*d)*t^2) ≤ L ∧ L ≤ (64*G+2)/(2^(6*d)*t^2) :=
  by simpa only [Nat.mul_one,one_mul] using
    (slide_scale_general (a:=1) (f:=1) (j:=9) (e:=6) hG (by decide) (by decide) 9 (by decide))

end OracleCount.GridCone
