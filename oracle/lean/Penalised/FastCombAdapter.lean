module
public import Penalised.FastCombFrame
public import Penalised.FastRigiditySaving
import Mathlib.Tactic

/-! The normalized coarse direction supplies the comb hypothesis for every bridge vector, including shifts across the origin. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombAdapter
open Real Set PressureGrid PressureGaussian CombSignal CombFrame RigidityConcentration RigidityLabels
open scoped Classical

variable {m n q : ℕ} {G : Grid m} {T : Vec n → Vec m} {l r t x y b w v a a' : ℝ}

def move (G : Grid m) (q : ℕ) (x y b w : ℝ) (T : Vec n → Vec m) (a : ℝ) (z : Vec n) :=
  T z + a • CombUnit.direction q G.step x y b w

theorem linear (T : Vec n → Vec m) (z : Vec n) (a u : ℝ) :
    paths G (move G q x y b w T a) t z u =
      paths G T t z u - t*a*pulse m q G.step x y b w u/CombUnit.length m q G.step x y b w := by
  rw [paths,paths,RefreshPrune.path_eq,RefreshPrune.path_eq]
  unfold move
  change √6*u^2/2 + t*signal G.step (T z+a • CombUnit.direction q G.step x y b w) u =
    √6*u^2/2+t*signal G.step (T z) u - _
  rw [CombFine.linear,CombUnit.downward]
  ring

theorem continuous (hf : Family G q T l r) :
    Continuous (fun p : ℝ × Vec n => paths G (move G q x y b w T p.1) t p.2) := by
  apply continuous_pi
  intro u
  have h := continuous_apply u |>.comp (hf.affine_path t).continuous
  simp_rw [linear]
  exact (h.comp continuous_snd).sub (by fun_prop)

theorem comb (h : Window m q G.step x y b) (ht : 0 < t)
    (ha : a ≤ a') (z : Vec n) :
    RigidityComb.Comb x y (CombUnit.rate m q G.step x y b w t * (a'-a)) b w
      (fun u => paths G (move G q x y b w T a) t z u -
        paths G (move G q x y b w T a') t z u) := by
  let M := CombUnit.length m q G.step x y b w
  let U := pulse m q G.step x y b w
  have he (u : ℝ) : paths G (move G q x y b w T a) t z u -
      paths G (move G q x y b w T a') t z u = t*(a'-a)*U u / M := by
    rw [linear,linear]
    unfold M U
    ring
  have hm : 0 < M := CombUnit.length_pos h w
  have h₁ := sub_nonneg.mpr ha
  refine ⟨mul_nonneg (CombUnit.gain h w ht).1.le h₁,?_,?_,?_,?_⟩
  · intro u
    rw [he]
    have hu : 0 ≤ U u := by
      by_cases hi : u ∈ Ioo x y
      · obtain ⟨i,_,hs⟩ := within h w (h.lo.trans hi.1.le) (hi.2.le.trans h.hi)
        exact (CombShape.nonneg h.toSetup w i).trans_eq hs.symm
      exact (outside h w hi).ge
    positivity
  · intro u hu
    rw [he,show U u = 0 from outside h w hu,mul_zero,zero_div]
  · intro u hu hh
    obtain ⟨j,hj⟩ := hh
    have hw := (CombTent.near w u j).trans hj
    rw [he,show U u = b from peak_value h hu hw]
    unfold CombUnit.rate M
    exact le_of_eq (by ring)
  intro u hu hh
  obtain ⟨i,hi,hs⟩ := within h w (h.lo.trans hu.1.le) (hu.2.le.trans h.hi)
  have hn : CombMesh.node (CombTent.tent x y b w) q G.step i ≠ 0 := by
    intro h₀
    exact hh (by rw [he,show U u = 0 from hs.trans h₀,mul_zero,zero_div])
  exact ⟨round (u-w),(CombShape.support h.toSetup hi hn).2.trans (by linarith [h.toSetup.positive])⟩


/-- The combinatorial and analytic hypotheses needed by the conditional
two-winner theorem, with the actual normalized comb substituted. -/
def pair (h : Window m q G.step x y b) (hf : Family G q T l r) (hg : SurvivalMenu.Full G)
    (ha : (RigidityClass.menu G x y b w).Nonempty)
    (hb : (RigidityClass.menu G x y b v).Nonempty)
    (hs : ¬ Near (10*b) v w) (ht : 0 < t) :
    RigidityConditional.Pair G (move G q x y b w T) where
  x := x
  y := y
  b := b
  w := w
  v := v
  l := l
  r := r
  A := CombMesh.step q G.step
  t := t
  c := CombUnit.rate m q G.step x y b w t
  full := hg
  first := ha
  second := hb
  sep := hs
  lo := h.lo
  hi := h.hi
  long := h.long
  pos := (CombUnit.gain h w ht).1
  frame a := (hf.translate (a • CombUnit.direction q G.step x y b w)).frame t
  cont := continuous hf
  comb _ _ haa z := comb h ht haa z

end OracleCount.Penalised.Extreme.Fast.CombAdapter
