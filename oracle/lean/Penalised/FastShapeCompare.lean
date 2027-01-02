module
public import Penalised.FastShapePatch
public import Penalised.FastShapeCubic
public import Penalised.FastShapeTrend
import Mathlib.Tactic

/-! Translate a comparison with equally spaced bins on the whole patch
to the cubic inequality on the long bins alone. Removing the short lengths
changes only the length argument of the competing cubic cost. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeCompare
open Real Filter Set Topology ShapeReplace

variable {n j m : ℕ} {X : Fin n → ℝ} {D E F S : Bins}
  {w h α z v l r y a L R J A K C H : ℝ}

def spacing (h : ℝ) (e : ℝ × ℝ) := (e.2-e.1)/h
def total (S : Bins) (h : ℝ) := ∑ e ∈ S, spacing h e

def error (m : ℕ) (A J R H L : ℝ) :=
  ((3*(m:ℝ)+1)*R + H)/L + A*(3*J^2*m/L^6)

theorem length_gap {d x : ℝ} (hj : 1 ≤ j) (hA : a^2 ≤ A)
    (hg : x^3 - d^3 ≤ 3*J^2*m/L^6) :
    a^2*x^3/(12*(j:ℝ)^2) ≤ a^2*d^3/(12*(j:ℝ)^2) + A*(3*J^2*m/L^6) := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hk := one_le_pow₀ hj' (n := 2)
  have hp : 0 < 12*(j:ℝ)^2 := by linarith
  have hu := mul_le_mul_of_nonneg_left hg (sq_nonneg a)
  have hh := mul_le_mul_of_nonneg_right hA (show 0 ≤ 3*J^2*m/L^6 by positivity)
  rw [← sub_le_iff_le_add',← sub_div]
  exact (div_le_self (by positivity : 0 ≤ a^2*(3*J^2*m/L^6))
    (by linarith : 1 ≤ 12*(j:ℝ)^2)).trans hh |>.trans' (div_le_div_of_nonneg_right
      (by linarith only [hu]) hp.le)

theorem competition (hfit : NearMax w 1 (criterion α z X) D) (hsub : E ⊆ D)
    (he : Piece l r E) (hf : Feasible w l r F) (hv : 0 < v)
    (hj : 1 ≤ j) (hj' : j ≤ m+1) (hc : F.card = j) (hsize : E.card ≤ 2*m)
    (hL : 0 < L) (hR : 0 ≤ R) (hA : a^2 ≤ A) (hh : 1/v^α ≤ H)
    (hg : ((r-l)/h)^3 - (total S h)^3 ≤ 3*J^2*m/L^6)
    (hu : (∑ e ∈ E, ShapeMerge.cost α z v X e.1 e.2) - (E.card:ℝ)*z ≤
      a^2*L*(((r-y)/h)^3/3-((l-y)/h)^3/3 - (∑ e ∈ S, ((e.2-e.1)/h)^3)/12) -
        (S.card:ℝ)*z + (E.card:ℝ)*R)
    (hl : a^2*L*(((r-y)/h)^3/3-((l-y)/h)^3/3 - ((r-l)/h)^3/(12*(j:ℝ)^2)) -
      (j:ℝ)*R ≤ (∑ e ∈ F, ShapeMerge.cost α z v X e.1 e.2)) :
    ShapeCubic.cost S (spacing h) a (z/L) ≤
      ShapeCubic.equal a (z/L) (total S h) j + error m A J R H L := by
  have hp := ShapePatch.replacement hfit hsub he hf hv
  rw [hc] at hp
  have hcard : (E.card:ℝ)+j ≤ 3*(m:ℝ)+1 := by exact_mod_cast (by omega : E.card+j ≤ 3*m+1)
  have hgap := length_gap hj hA hg
  unfold ShapeCubic.cost ShapeCubic.equal error spacing
  apply le_of_mul_le_mul_right _ hL
  simp only [add_mul, mul_assoc _ (z/L) L,div_mul_cancel₀ _ hL.ne']
  rw [mul_sub (a^2*L),show a^2*L*(((r-l)/h)^3/(12*(j:ℝ)^2)) =
    a^2*((r-l)/h)^3/(12*(j:ℝ)^2)*L by ring] at hl
  linarith only [hp,hu,hl,hh,mul_le_mul_of_nonneg_right hcard hR,
    mul_le_mul_of_nonneg_right hgap hL.le]

def allowance (K C L z : ℝ) := K*√(L*log L) + C*log L + 6 + |z-L|

theorem error_limit {ι : Type*} {u : Filter ι} {V Z : ι → ℝ}
    (hL : Tendsto V u atTop) (hz : Tendsto (fun i => Z i/V i) u (𝓝 1))
    (m : ℕ) (A J K C H : ℝ) :
    Tendsto (fun i => error m A J (allowance K C (V i) (Z i)) H (V i)) u (𝓝 0) := by
  have hr : Tendsto (fun i => |Z i-V i| / V i) u (𝓝 0) := by
    have hh := (hz.sub_const 1).abs
    rw [sub_self,abs_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with i hi
    rw [div_sub_one hi.ne',abs_div,abs_of_pos hi]
  have h₁ := ShapeLinear.normalised_limit hL K
  have h₂ : Tendsto (fun i => C*log (V i)/V i) u (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,mul_zero,← mul_div_assoc] using
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL).const_mul C
  have h₃ := tendsto_const_nhds (x := (6:ℝ)) |>.div_atTop hL
  have h₄ := tendsto_const_nhds (x := H) |>.div_atTop hL
  have h₅ := (tendsto_const_nhds (x := 3*J^2*m)).div_atTop
    ((tendsto_pow_atTop (α := ℝ) (by decide : 6 ≠ 0)).comp hL)
  have ht := (((((h₁.add h₂).add h₃).add hr).const_mul (3*(m:ℝ)+1)).add h₄).add
    (h₅.const_mul A)
  simpa only [error,allowance,Function.comp_def,add_div,mul_div_assoc,mul_zero,add_zero] using ht

theorem triplet (hm : 2 ≤ m) (hc : S.card = m) (hh : 0 < h)
    (he : ∀ e ∈ S, e.1 < e.2)
    (ht : ∀ j : ℕ, 1 ≤ j → j ≤ m+1 →
      ShapeCubic.cost S (spacing h) a (z/L) ≤
        ShapeCubic.equal a (z/L) (total S h) j + R) :
    ShapeCubic.Comparisons S (spacing h) m (total S h/m) a (z/L) R := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have heq := mul_div_cancel₀ (total S h) hp.ne'
  have hb : ShapeCubic.Block S (spacing h) m (total S h/m) :=
    ⟨by rw [hc],by exact_mod_cast hm, fun e h₁ =>
      (div_pos (sub_pos.mpr (he _ h₁)) hh).le, heq.symm⟩
  refine ⟨hb,?_,?_,?_⟩ <;> rw [heq]
  · exact ht m (by omega) (by omega)
  · simpa only [Nat.cast_add,Nat.cast_one] using ht (m+1) (by omega) le_rfl
  simpa only [Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one] using
    ht (m-1) (by omega) (by omega)

theorem min_width {δ : ℝ} (hj : 1 ≤ j) (hj' : j ≤ m+1) (hδ : 0 < δ)
    (hspan : δ*h ≤ r-l) (hh : 0 < h)
    (hw : w ≤ δ*h/((m:ℝ)+1)) : w ≤ (r-l)/(j:ℝ) := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  exact hw.trans (div_le_div₀ ((mul_pos hδ hh).le.trans hspan) hspan hp (by exact_mod_cast hj'))

end OracleCount.Penalised.Extreme.Fast.ShapeCompare
