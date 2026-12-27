module
public import Penalised.FastFlankBlock
public import Penalised.FastSurvivalDiscard
import Mathlib.Tactic

/-! Dyadic node tests use no current or later detail coordinate, including those in neighbouring cells. See oracle/notes/response-tubes.md, Dyadic rotation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankTest
open Real Set RefreshFrame RefreshSupport PressureGrid FlankWave FlankTree FlankBasis RefreshBlind RefreshPilot SurvivalReject
open scoped Classical

variable {m n K : ℕ} {G : Grid m} {t M y : ℝ} (T : System m n K) {i j : Fin m}
  {c : Fin n} {a : Fin K} {b : Fin (2^a.val)}

def At (D : Rule G t M) (c : Fin n) (a : Fin K) (b : Fin (2^a.val)) :=
  D.x = (start c a b:ℝ)*G.step ∧ D.h = (width a:ℝ)*G.step

theorem localTo (hm : m = n*2^K) (hi : T.order i = (c,some ⟨a,b⟩))
    {D : Rule G t M} (hd : At D c a b) : SurvivalDiscard.localTo D T.R i := by
  intro u hu
  by_contra he
  have h := FlankSupport.parent T i hm hi he
  apply hu
  simpa only [Rule.region,hd.1,hd.2,Nat.cast_add,add_mul] using h

theorem grid_zero (hm : m = n*2^K) (hi : T.order i = (c,some ⟨a,b⟩))
    (q : ℤ) : column G T.R i (q*((width a:ℝ)*G.step)) = 0 := by
  by_contra he
  obtain ⟨hl,hr⟩ := FlankSupport.parent T i hm hi he
  obtain ⟨k,hk⟩ := FlankTree.aligned c a b
  have hp : 0 < (width a:ℝ)*G.step :=
    mul_pos (Nat.cast_pos.mpr (by unfold width; positivity)) G.pos
  rw [hk,Nat.cast_mul,mul_comm (width a:ℝ) (k:ℝ),mul_assoc] at hl
  rw [hk,Nat.cast_add,Nat.cast_mul,mul_comm (width a:ℝ) (k:ℝ),← add_one_mul,mul_assoc] at hr
  have h₁ : (k:ℤ) < q := by exact_mod_cast (lt_of_mul_lt_mul_right hl hp.le)
  have h₂ : q < (k:ℤ)+1 := by exact_mod_cast (lt_of_mul_lt_mul_right hr hp.le)
  omega

theorem later (hm : m = n*2^K) (hi : T.order i = (c,some ⟨a,b⟩))
    (hij : i ≤ j) (q : ℤ) : column G T.R j (q*((width a:ℝ)*G.step)) = 0 := by
  have ht := T.sorted hij
  change depth (T.order i) ≤ depth (T.order j) at ht
  rw [hi] at ht
  generalize he : T.order j = e at ht
  rcases e with ⟨d,_|⟨f,g⟩⟩
  · simp [depth] at ht
  simp only [depth,Nat.add_le_add_iff_right] at ht
  have hw : width f ∣ width a := pow_dvd_pow _ (Nat.sub_le_sub_left ht _)
  obtain ⟨k,hk⟩ := hw
  convert grid_zero (G := G) T hm he (q*k) using 2
  rw [hk]
  push_cast
  ring

theorem noise (hm : m = n*2^K) (hi : T.order i = (c,some ⟨a,b⟩))
    (hij : i ≤ j) {x z : Draw m} (hx : ∀ k, k ≠ (j,0) → x k = z k)
    (q : ℤ) :
    RefreshPrune.noise G (SurvivalDiscard.input T.R x) (q*((width a:ℝ)*G.step)) =
    RefreshPrune.noise G (SurvivalDiscard.input T.R z) (q*((width a:ℝ)*G.step)) := by
  rw [SurvivalDiscard.noise,SurvivalDiscard.noise]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases he : k = j
  · rw [he,later T hm hi hij q,mul_zero,mul_zero]
  rw [hx (k,0) (fun h => he (congrArg Prod.fst h))]

theorem predictable (hm : m = n*2^K) (hi : T.order i = (c,some ⟨a,b⟩))
    (hij : i ≤ j) {D : Rule G t M} (hd : At D c a b) :
    Ignores (j,0) {x | SurvivalDiscard.input T.R x ∈ D.keep} := by
  intro x z hx
  have h (u : ℝ) (hu : ∃ q : ℤ, u = q*((width a:ℝ)*G.step)) :
      RefreshPrune.noise G (SurvivalDiscard.input T.R x) u =
      RefreshPrune.noise G (SurvivalDiscard.input T.R z) u := by
    obtain ⟨q,rfl⟩ := hu
    exact noise T hm hi hij hx q
  obtain ⟨k,hk⟩ := FlankTree.aligned c a b
  have he : D.x = (k:ℝ)*((width a:ℝ)*G.step) := by
    rw [hd.1,hk,Nat.cast_mul]; ring
  refine and_congr_right fun _ => ?_
  simp only [SurvivalGrid.pass,mem_ofPred_eq]
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  have hu := h D.x ⟨k,by simpa using he⟩
  have hl := h (D.x-r*D.h) ⟨k-(r:ℤ),by rw [he,hd.2]; push_cast; ring⟩
  have hr := h (D.x+r*D.h) ⟨k+(r:ℤ),by rw [he,hd.2]; push_cast; ring⟩
  rw [show D.P.h = D.h from rfl,hl,hr,hu]

end OracleCount.Penalised.Extreme.Fast.FlankTest
