module
public import HistogramAIC.LikelihoodVariation
import Mathlib.Tactic

/-! The three local statistics on the same mesh, and their fixed-path test.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
open PoissonGrid

variable {n j K : ℕ}

structure Moves (n j : ℕ) where
  mesh : Finset ℝ
  nonempty : mesh.Nonempty
  step : ℝ
  pos : 0 < step
  B : ℝ
  nonneg : 0 ≤ B
  φ : Fin 2 → Fin (j+1) → (ℝ → ℕ) → Map
  meas : ∀ d i t, Measurable (fun z => φ d i z t ∘ decode n z)

namespace Moves
variable (D : Moves n j)

def moved (K : ℕ) (t p : ℝ) (d : Fin 2) (i : Fin (j+1)) (z : ℝ → ℕ) :=
  max (-D.B) (min D.B (bestValue K p i (D.φ d i z t ∘ decode n z)))

def family (K : ℕ) : Family j where
  mesh := D.mesh
  nonempty := D.nonempty
  step := D.step
  pos := D.pos
  score k p i z := if k = 0 then clipped n K D.B p i z
    else ∑ d, D.moved K (if k = 1 then D.step else -D.step) p d i z
  meas k p i := by
    by_cases hk : k = 0
    · simp only [ite_eq_left hk]; exact clipped_meas n K D.B p i
    simp only [ite_eq_right hk]
    exact Finset.measurable_sum _ fun d _ =>
      measurable_const.max (measurable_const.min ((best_meas K p i).comp (D.meas d i _)))
  bound := 2*D.B
  nonneg := mul_nonneg (by norm_num) D.nonneg
  bounded k p _ i w := by
    split
    · exact (clipped_bound n K D.nonneg p i _).trans (by linarith [D.nonneg])
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h (d : Fin 2) (t : ℝ) : |D.moved K t p d i (record i w)| ≤ D.B :=
      abs_le.mpr ⟨le_max_left _ _,max_le (by linarith [D.nonneg]) (min_le_left _ _)⟩
    exact (Finset.sum_le_sum (fun d _ => h d _)).trans (by simp)

def blocks (K : ℕ) := (D.family K).blocks n

theorem base (K : ℕ) (X : Sample n) (p : ℝ)
    (h : ∀ i : Fin (j+1), |bestValue K p i X| ≤ D.B) :
    (D.blocks K).base X p = (menu X K (start (m:=j)) stop).W p := by
  simpa [blocks,Family.blocks,family,total] using clipped_eq K D.B p X h

def localMap (X : Sample n) (d : Fin 2) (i : Fin (j+1)) :=
  D.φ d i (record i (draw n X))

def both (K : ℕ) (X : Sample n) (p t : ℝ) :=
  ∑ i, ∑ d, D.moved K t p d i (record i (draw n X))

theorem plus (K : ℕ) (X : Sample n) (p : ℝ) :
    (D.blocks K).plus X p = D.both K X p D.step := by
  simp [blocks,Family.blocks,family,total,both]

theorem minus (K : ℕ) (X : Sample n) (p : ℝ) :
    (D.blocks K).minus X p = D.both K X p (-D.step) := by
  simp [blocks,Family.blocks,family,total,both]

variable {X : Sample n} {i : Fin (j+1)} {k : ℕ} {s p t : ℝ}
  {a : List (ℝ × ℝ)} {d : Fin 2}

/-- Only the test path needs to stay below the clipping ceiling. -/
theorem endpoint (h : Chain X K (start i) (stop i) k s a)
    (hm : StrictMono (D.localMap X d i t))
    (hl : D.localMap X d i t (start i) = start i)
    (hr : D.localMap X d i t (stop i) = stop i)
    (hw : ∀ b ∈ a, 1/(n:ℝ) ≤ D.localMap X d i t b.2 - D.localMap X d i t b.1)
    (hb : sumOn a (reward X (D.localMap X d i)) t - p*k ≤ D.B) :
    sumOn a (reward X (D.localMap X d i)) t - p*k ≤
      D.moved K t p d i (record i (draw n X)) := by
  let f := D.localMap X d i t
  let Y := decode n (record i (draw n X))
  have match' : Match i (f ∘ Y) (f ∘ X) := by
    have he (z : ℝ) : f z ∈ Ioc (start i) (stop i) ↔ z ∈ Ioc (start i) (stop i) := by
      have ha : f (start i) = start i := hl
      have hb : f (stop i) = stop i := hr
      simpa only [ha,hb,mem_Ioc] using
        (show f z ∈ Ioc (f (start i)) (f (stop i)) ↔ z ∈ Ioc (start i) (stop i) by
          exact and_congr hm.lt_iff_lt hm.le_iff_le)
    obtain ⟨σ,hσ⟩ := decode_match i X
    exact ⟨σ,fun u hu => congrArg f (hσ u ((or_congr (he _) (he _)).mp hu))⟩
  have path := h.transport hm (by rw [hl]; exact (equal_blocks j).1.lo i)
    (by rw [hr]; exact (equal_blocks j).1.hi i) hw
  rw [hl,hr] at path
  let M := menu (f ∘ X) K (start (m:=j)) stop
  let v := sumOn a (reward X (D.localMap X d i)) t
  have hv : ((k:ℝ),v) ∈ choices (f ∘ X) K (gain (f ∘ X)) (start i) (stop i) :=
    mem_choices.mpr ⟨k,rfl,path⟩
  have hu : ((k:ℝ),v) ∈ M.paths i := by
    simp only [M,menu]
    rw [ite_eq_left (show (choices (f ∘ X) K (gain (f ∘ X)) (start i) (stop i)).Nonempty from ⟨_,hv⟩)]
    exact hv
  refine le_max_of_le_right (le_min hb ?_)
  change v-p*k ≤ bestValue K p i (f ∘ Y)
  rw [match'.best]
  exact (M.wins p i).2 _ hu

def sum (a : Fin (j+1) → List (ℝ × ℝ))
    (F : Fin 2 → Fin (j+1) → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :=
  ∑ i, ∑ d, sumOn (a i) (F d i) t

theorem test [NeZero n] {u : ℕ} {e : ℝ}
    {counts : Fin (j+1) → ℕ} {values : Fin (j+1) → ℝ}
    {cuts : Fin (j+1) → List (ℝ × ℝ)} {v : Fin 2 → Fin (j+1) → Map}
    (paths : ∀ i, Chain X K (start i) (stop i) (counts i) (values i) (cuts i))
    (hz : ∀ d i x, D.localMap X d i 0 x = x)
    (hm : ∀ t ∈ Icc (-D.step) D.step, ∀ d i, StrictMono (D.localMap X d i t))
    (hl : ∀ t ∈ Icc (-D.step) D.step, ∀ d i, D.localMap X d i t (start i) = start i)
    (hr : ∀ t ∈ Icc (-D.step) D.step, ∀ d i, D.localMap X d i t (stop i) = stop i)
    (hd : ∀ t ∈ Icc (-D.step) D.step, ∀ d i, ∀ x ∈ Icc (start i) (stop i),
      HasDerivAt (fun w => D.localMap X d i w x) (v d i t x) t)
    (hw : ∀ t ∈ Icc (-D.step) D.step, ∀ d i, ∀ b ∈ cuts i,
      1/(n:ℝ) ≤ D.localMap X d i t b.2 - D.localMap X d i t b.1)
    (hb : ∀ t ∈ Icc (-D.step) D.step, ∀ d i,
      sumOn (cuts i) (reward X (D.localMap X d i)) t - (D.blocks K).price u*counts i ≤ D.B)
    (he : ∀ t ∈ Icc (-D.step) D.step,
      |sum cuts (fun d i => slope X (D.localMap X d i) (v d i)) t - gap u X| ≤ e) :
    Motion (D.blocks K) X u e (∑ i, values i) (↑(∑ i, counts i : ℕ)) := by
  let p := (D.blocks K).price u
  let F := fun d i => reward X (D.localMap X d i)
  have h (t : ℝ) (ht : t ∈ Icc (-D.step) D.step) :
      sum cuts F t - 2*p*(↑(∑ i, counts i : ℕ)) ≤ D.both K X p t := by
    have hh (i : Fin (j+1)) : (∑ d, sumOn (cuts i) (F d i) t) - 2*p*counts i ≤
        ∑ d, D.moved K t p d i (record i (draw n X)) := by
      have ha (d : Fin 2) := D.endpoint (paths i) (hm t ht d i) (hl t ht d i) (hr t ht d i)
        (hw t ht d i) (hb t ht d i)
      rw [Fin.sum_univ_two,Fin.sum_univ_two]
      unfold F p
      linarith [ha 0,ha 1]
    simpa only [sum,both,Finset.sum_sub_distrib,← Finset.mul_sum,Nat.cast_sum] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)
  refine ⟨sum cuts F,sum cuts (fun d i => slope X (D.localMap X d i) (v d i)),?_,?_,?_,?_,he⟩
  · unfold sum F
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.sum_univ_two,(paths i).zero ((equal_blocks j).1.lo i)
      ((equal_blocks j).1.hi i) (hz _ i),two_mul]
  · rw [D.plus]
    exact h D.step ⟨by linarith [D.pos],le_rfl⟩
  · rw [D.minus]
    exact h (-D.step) ⟨le_rfl,by linarith [D.pos]⟩
  · intro t ht
    unfold sum
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun d _ => ?_
    exact (paths i).deriv (hm t ht d i) (by rw [hl t ht d i]; exact (equal_blocks j).1.lo i)
      (hd t ht d i)

end Moves
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
