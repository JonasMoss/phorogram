module
public import Penalised.Mean
import Mathlib.Tactic

/-! Equal-bin reserve and exact count repair for section 5 of
`oracle/notes/count-optimism.md`. The bound is pathwise even if the
missing count was selected using the path on the reserve. -/

open MeasureTheory Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC
open Penalised.Local

/-- Equal steps of width h have a linear, rather than cubic in horizon,
cost bound. The oscillation account telescopes over the new bins. -/
theorem equal_steps {a h p : ℝ} (ha : 0 ≤ a) (hh : 1 ≤ h) (hp : 0 ≤ p)
    (W : Path) (θ : ℝ) (j : ℕ) :
    ∃ l : List Bin, Tiles a (a+j*h) l ∧ l.length = j ∧
      (∀ e ∈ l, e.2-e.1 = h) ∧
      total (cost W θ p 0) l ≤
        (θ^2*h^2/6+p)*(j*h) + 600*(account W (a+j*h) - account W a) := by
  induction j generalizing a with
  | zero => exact ⟨[], by simpa using Tiles.nil a, rfl, by simp, by simp [total]⟩
  | succ j ih =>
    obtain ⟨l,ht,hl,he,hc⟩ := ih (a := a+h) (by linarith)
    rw [Nat.cast_succ, show a+((j:ℝ)+1)*h = a+h+j*h by ring]
    refine ⟨(a,a+h)::l, .cons (by linarith) ht, by simp [hl], ?_, ?_⟩
    · intro e hmem
      rcases List.mem_cons.mp hmem with rfl|hm
      · simp
      exact he e hm
    · have hab : a+1 ≤ a+h := by linarith
      have hu := (bin_coercive W θ ha hab hp (by norm_num : |(0:ℝ)| ≤ 1/2)).2
      simp only [bias,add_sub_cancel_left] at hu
      change cost W θ p 0 (a,a+h) + total _ l ≤ _
      linarith only [hc,hu,charge_le W ha hab,mul_nonneg (sub_nonneg.mpr hh) hp]

/-- Any positive length r with count j between r/u and r can be
covered by j bins of width at most u. -/
theorem equal_reserve {a b u p : ℝ} {j : ℕ} (ha : 0 ≤ a) (hab : a < b)
    (hl : (j:ℝ) ≤ b-a) (hu : b-a ≤ j*u) (hp : 0 ≤ p) (W : Path) (θ : ℝ) :
    ∃ l : List Bin, Tiles a b l ∧ l.length = j ∧
      (∀ e ∈ l, e.2-e.1 ≤ u) ∧
      total (cost W θ p 0) l ≤
        (θ^2*u^2/6+p)*(b-a) + 600*(account W b - account W a) := by
  have hj : j ≠ 0 := by rintro rfl; simp at hu; linarith
  have hpj : (0:ℝ) < j := by positivity
  let h := (b-a)/j
  have hh : 1 ≤ h := (le_div_iff₀ hpj).mpr (by simpa)
  have hhu : h ≤ u := (div_le_iff₀ hpj).mpr (by rwa [mul_comm])
  have he : j*h = b-a := mul_div_cancel₀ _ hpj.ne'
  obtain ⟨l,ht,hn,hw,hc⟩ := equal_steps ha hh hp W θ j
  rw [he,add_sub_cancel] at ht hc
  refine ⟨l,ht,hn,fun e hm => (hw e hm).trans_le hhu,hc.trans ?_⟩
  gcongr

/-- Append a reserve to an existing fit. The discrepancy in count,
including integer rounding, is taken up entirely by the reserve. -/
theorem complete_count {T b u p : ℝ} {k : ℕ} {l : List Bin} (ht : Tiles 0 b l)
    (hb : b < T) (hl : (k:ℝ) - l.length ≤ T-b)
    (hu : T-b ≤ ((k:ℝ)-l.length)*u) (hpos : 0 < u) (hp : 0 ≤ p)
    (W : Path) (θ : ℝ) :
    ∃ r : List Bin, Tiles 0 T (l++r) ∧ (l++r).length = k ∧
      (∀ e ∈ r, e.2-e.1 ≤ u) ∧
      total (cost W θ p 0) (l++r) ≤ total (cost W θ p 0) l +
        ((θ^2*u^2/6+p)*(T-b) + 600*(account W T - account W b)) := by
  have h : l.length ≤ k := by
    have h' : 0 ≤ ((k:ℝ) - l.length) := by
      by_contra! hneg
      linarith [mul_neg_of_neg_of_pos hneg hpos]
    exact_mod_cast sub_nonneg.mp h'
  rw [← Nat.cast_sub h] at hu hl
  obtain ⟨r,hr,hn,hw,hc⟩ := equal_reserve ht.ordered hb hl hu hp W θ
  refine ⟨r,ht.join hr,by simp [hn,Nat.add_sub_of_le h],hw,?_⟩
  simpa only [total,List.map_append,List.sum_append] using
    add_le_add_right hc (total (cost W θ p 0) l)

end OracleCount.HistogramAIC
