module
public import Penalised.FastFlankBasis
import Mathlib.Tactic

/-! The cumulative value of a midpoint contrast vanishes off its open parent. See oracle/notes/response-tubes.md, Dyadic rotation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankSupport
open Real Set RefreshFrame RefreshSupport PressureGrid FlankWave FlankTree FlankBasis
open scoped Classical

variable {n m K s h : ℕ} {v : Space m} {G : Grid m} {R : Rotation m}

theorem normalized (ho : On v s h) : On (NormedSpace.normalize v) s h := by
  intro i hi
  exact ho i fun he => hi (by simp [NormedSpace.normalize,he])

theorem bounds (ho : On v s h) (hd : 0 < G.step) {i : Fin m} (hi : v i ≠ 0) :
    ((i.val:ℝ)+1)*G.step ∈ Ioc (s*G.step) ((↑(s+h):ℝ)*G.step) := by
  obtain ⟨ha,hb⟩ := ho i hi
  exact ⟨mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_of_le ha) hd,
    mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hd.le⟩

theorem visible {i : Fin m} (ho : On (R ((EuclideanSpace.basisFun (Fin m) ℝ) i)) s h)
    (hz : ∑ j : Fin m, R ((EuclideanSpace.basisFun (Fin m) ℝ) i) j = 0)
    {u : ℝ} (hu : column G R i u ≠ 0) :
    u ∈ Ioo (s*G.step) ((↑(s+h):ℝ)*G.step) := by
  simp only [column,RefreshSupport.read,LinearMap.sum_apply,Finset.sum_filter] at hu
  constructor
  · by_contra! he
    apply hu
    refine Finset.sum_eq_zero fun j _ => ?_
    split
    next hj => exact of_not_not fun hn => (bounds ho G.pos hn).1.not_ge (hj.trans he)
    rfl
  by_contra! he
  apply hu
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro j _
  split
  · rfl
  next hj => exact Eq.symm (of_not_not fun hn => hj ((bounds ho G.pos hn).2.trans he))

theorem bridge {c : Fin n} (ho : On v (FlankTree.base K c) (2^K))
    (hz : ∑ j : Fin m, v j = 0) : CombUnit.Bridge (2^K) v.ofLp := by
  have hd (i : Fin m) (hi : v i ≠ 0) : i.val / 2^K = c.val := by
    obtain ⟨ha,hb⟩ := ho i hi
    exact Nat.div_eq_of_lt_le ha (by rw [Nat.succ_mul]; exact hb)
  intro j
  rw [Finset.sum_filter]
  by_cases hj : c.val = j
  · refine Eq.trans (Finset.sum_congr rfl ?_) hz
    intro i _
    split
    · rfl
    next h => exact Eq.symm (of_not_not fun hn => h ((hd i hn).trans hj))
  refine Finset.sum_eq_zero fun i _ => ?_
  split
  next h => exact of_not_not fun hn => hj ((hd i hn).symm.trans h)
  rfl

variable (T : System m n K) (i : Fin m)
local notation "V" => T.R ((EuclideanSpace.basisFun (Fin m) ℝ) i)

theorem cell : On V (FlankTree.base K (T.order i).1) (2^K) := by
  rw [T.column]
  exact normalized (FlankTree.support m _)

theorem zero (hm : m = n*2^K) (hi : (T.order i).2 ≠ none) : ∑ j : Fin m, V j = 0 := by
  rw [T.column]
  generalize he : T.order i = e at *
  rcases e with ⟨c,_|⟨a,b⟩⟩
  · exact (hi rfl).elim
  change ∑ j : Fin m, NormedSpace.normalize (wave m (start c a b) (half a)) j = 0
  simp only [NormedSpace.normalize,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,
    ← Finset.mul_sum,FlankWave.total (inside c a b hm),mul_zero]

theorem parent (hm : m = n*2^K) {c : Fin n} {a : Fin K} {b : Fin (2^a.val)}
    (hi : T.order i = (c,some ⟨a,b⟩)) {u : ℝ} (hu : column G T.R i u ≠ 0) :
    u ∈ Ioo ((start c a b:ℝ)*G.step) (↑(start c a b+width a)*G.step) := by
  refine visible ?_ (zero T i hm (by simp [hi])) hu
  rw [T.column,hi,← two a]
  exact normalized (wave_on m (start c a b) (half a))

end OracleCount.Penalised.Extreme.Fast.FlankSupport
