module
public import Penalised.FastCombCover
public import Penalised.FastRefreshSupport
import Mathlib.Tactic

/-! Use the third Gaussian copy for the pilot and redraw just the columns in unselected cells. See oracle/notes/response-tubes.md, Prediction for coupled Gaussian grids. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombRefresh
open Real Set MeasureTheory Filter Topology PressureGrid PressureGaussian RefreshPilot RefreshFrame RefreshNormal RefreshGrid RefreshSupport RefreshSwap RefreshTies CombCover
open scoped Classical

variable {m q N : ℕ} {G : Grid m} {l r A t : ℝ} (R : Rotation m) (U : Set (Fin m))
  (slot : Fin m → Fin N) (S : Vec m → Finset (Fin N))

def fresh : Fin m ↪ Axis m :=
  ⟨fun i => (i,if i ∈ U then 2 else 0),fun _ _ h => congrArg Prod.fst h⟩

def sample := (frame (fresh U) R).input

theorem standard (e : Fin m ↪ Axis m) :
    MeasurePreserving (frame e R).input (joint (Axis m)) (CombMix.gaussian m) :=
  ⟨(frame e R).meas,(frame e R).law.map_eq⟩

/-- The assumptions concern the rotation columns only. Slot assignments outside U are unused. -/
structure Supported (G : Grid m) (q : ℕ) (l r A : ℝ) : Prop where
  localize : ∀ i ∈ U, R ((EuclideanSpace.basisFun (Fin m) ℝ) i) ∈ CombSpace.fine m q G.step l r
  cell : ∀ i ∈ U, ∀ u, column G R i u ≠ 0 →
    u ∈ Icc l r ∧ u ∈ Icc (l+((slot i).val:ℝ)*A) (l+(slot i).val*A+A)

theorem shared (h : Supported R U slot G q l r A) (x : Draw m) :
    CombFine.Local q G.step l r (sample R U x - (frame (original m) R).input x) := by
  let v := WithLp.toLp 2 (project (fresh U) x) - WithLp.toLp 2 (project (original m) x)
  suffices h' : R v ∈ CombSpace.fine m q G.step l r by
    unfold v at h'
    rw [map_sub] at h'
    exact h'
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  rw [← b.sum_repr v,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  by_cases hi : i ∈ U
  · exact Submodule.smul_mem _ _ (h.localize i hi)
  have hz : (b.repr v).ofLp i = 0 := by
    rw [show (b.repr v).ofLp i = v i from EuclideanSpace.basisFun_repr ..]
    change x (i,if i ∈ U then 2 else 0) - x (i,0) = 0
    simp [hi]
  rw [hz,zero_smul]
  exact Submodule.zero_mem _

def policy (hs : ∀ i, MeasurableSet {z | i ∈ S z}) : Pilot m where
  allowed := U
  chosen x := {i | i ∈ U ∧ slot i ∉ S (sample R U x)}
  sub _ _ hi := hi.1
  meas i := (MeasurableSet.const _).inter (((frame (fresh U) R).meas (hs (slot i))).compl)
  external x y h := by
    have he : project (fresh U) x = project (fresh U) y := by
      funext i
      apply h
      by_cases hi : i ∈ U
      · exact Or.inr (by simp [hi])
      exact Or.inl hi
    have he' : sample R U x = sample R U y := congrArg (rotate R) he
    rw [he']

theorem safe (h : Supported R U slot G q l r A) (hg : SurvivalMenu.Full G)
    (hs : ∀ i, MeasurableSet {z | i ∈ S z}) (x : Draw m)
    (hc : Guards (S (sample R U x)) l r A (select G (inputs R t x))) :
    Avoids (patch G R (policy R U slot S hs) x) (select G (inputs R t x)) := by
  have H : ∀ u, IsKnot (select G (inputs R t x)) u → u ∉ patch G R (policy R U slot S hs) x := by
    rintro u hu ⟨i,hi,hi'⟩
    obtain ⟨hb,hc'⟩ := h.cell i hi.1 u hi'
    exact hi.2 ((hc u hb hu).2 _ hc')
  intro e he
  have hk := RigidityShift.endpoints ((hg _).mp ((winner G).mem _)) he
  exact ⟨H _ hk.1,H _ hk.2⟩


variable (G : Grid m) (P : Pilot m) (t : ℝ)

def miss := {x | ¬ Avoids (patch G R P x) (select G (inputs R t x))}

def changes := {x | (select G (inputs R t x)).card ≠
  (select G (inputs R t (moved (shuffle P) x))).card}

theorem stable :
    (joint (Axis m)).real (changes R G P t) ≤ 2 * (joint (Axis m)).real (miss R G P t) := by
  let E := miss R G P t
  let T := moved (shuffle P)
  have hi : changes R G P t ⊆ E ∪ T ⁻¹' E := by
    intro x hx
    by_contra hn
    have h₁ : Avoids (patch G R P x) (select G (inputs R t x)) :=
      of_not_not (fun h => hn (Or.inl h))
    have h₂ : Avoids (patch G R P (T x)) (select G (inputs R t (T x))) :=
      of_not_not (fun h => hn (Or.inr h))
    rw [show patch G R P (T x) = patch G R P x from patch_fixed G R P x] at h₂
    have he := RefreshTies.unchanged G (fun u hu => path_fixed G R P x u t hu) h₁ h₂
    unfold PressureGrid.rate at he
    have hh : 0 < (m:ℝ)*G.step := mul_pos (Nat.cast_pos.mpr G.size) G.pos
    have hc := congrArg (fun a => a * ((m:ℝ)*G.step)) he
    simp only [div_mul_cancel₀ _ hh.ne'] at hc
    exact hx (Nat.cast_injective hc)
  refine (measureReal_mono hi).trans ((measureReal_union_le _ _).trans ?_)
  have he : MeasurableSet E := miss_meas G R P t
  rw [show (joint (Axis m)).real (T ⁻¹' E) = (joint (Axis m)).real E from
    (preserves (shuffle P)).measureReal_preimage he.nullMeasurableSet,two_mul]

open PressureSlope RigidityTheorem RigidityRates CombCoupled

/-- Under deterministic column support, the unselected redraw has a polynomial
miss bound and preserves the total bin count off the two miss events. -/
theorem unselected {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ p : ℝ in atTop, ∀ {m q N : ℕ} {G : Grid m} {l r t : ℝ}
      (R : Rotation m) (U : Set (Fin m)) (slot : Fin m → Fin N),
      Experiment G p → Block G q t p B l r → t ∈ Icc (pos (p+2)) (pos (p-1)) →
      (RigidityScale.length p:ℝ) ≤ N*CombMesh.step q G.step →
      Supported R U slot G q l r (CombMesh.step q G.step) →
      ∃ (S : Vec m → Finset (Fin N)) (hs : ∀ i, MeasurableSet {z | i ∈ S z}),
        (∀ z, ((S z).card:ℝ) ≤ (12*√(band p))^2 * Fintype.card (Fin N)) ∧
        (joint (Axis m)).real (miss R G (policy R U slot S hs) t) ≤ p ^ (-(1:ℝ)/60) ∧
        (joint (Axis m)).real (changes R G (policy R U slot S hs) t) ≤ 2*p ^ (-(1:ℝ)/60) := by
  filter_upwards [sparse hB] with p hsparse m q N G l r t R U slot hg h ht hn hc
  obtain ⟨S,hs,hn',hs'⟩ := hsparse (joint (Axis m)) hg h ht hn
  obtain ⟨E,_,he,he'⟩ := hs' _ _ (standard R (fresh U)) (standard R (original m))
    (shared R U slot hc)
  have hmiss : (joint (Axis m)).real (miss R G (policy R U slot S hs) t) ≤ p ^ (-(1:ℝ)/60) := by
    refine le_trans (measureReal_mono ?_) he
    intro x hx
    by_contra hne
    exact hx (safe R U slot S hc hg.full hs x (he' x hne))
  exact ⟨S,hs,hn',hmiss,(stable ..).trans (mul_le_mul_of_nonneg_left hmiss (by norm_num))⟩

end OracleCount.Penalised.Extreme.Fast.CombRefresh
