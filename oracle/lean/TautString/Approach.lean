module

public import TautString.Majorant
public import TautString.Crossing
public import TautString.Osc

/-! # From the two suprema to the maxima on a mesh

`sandwich`: if a function V is close to a sequence H at the points of a mesh and moves little
inside the cells, then the events of `Majorant.lean` for V lie between events for H.
`mesh_close`: this applies to the scaled empirical distribution function, with the Gaussian model
in place of H in the limit. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk MeshExcess

variable {f g : ℝ → ℝ} {x θ lam : ℝ} {K l m n : ℕ} {u η : ℝ}

theorem find_cell {z : ℕ → ℝ} {a b : ℕ} (hab : a < b) {y : ℝ} (hy : y ∈ Icc (z a) (z b)) :
    ∃ j, a ≤ j ∧ j < b ∧ y ∈ Icc (z j) (z (j+1)) := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, Nat.lt_succ_self a, hy⟩
  | succ b hb ih =>
    rcases le_total y (z b) with h | h
    · obtain ⟨j, h1, h2, h3⟩ := ih ⟨hy.1, h⟩
      exact ⟨j, h1, h2.trans (Nat.lt_succ_self b), h3⟩
    · exact ⟨b, by omega, Nat.lt_succ_self b, h, hy.2⟩

/-- **The events on the mesh and on the window.** -/
theorem sandwich {V : ℝ → ℝ} {H : ℕ → ℝ} {z : ℕ → ℝ} {c : ℝ} (hz : StrictMono z) (hm : 0 < m)
    (h1 : ∀ j ≤ 2*m, |V (z j) - H j - c| ≤ η)
    (h2 : ∀ j < 2*m, ∀ y ∈ Icc (z j) (z (j+1)), |V y - V (z j)| ≤ 2*η) :
    ((∃ p ∈ Ioc (z m) (z (2*m)), ∀ y ∈ Icc (z 0) (z m), V y < V p) → BeatEq (-(7*η)) H m) ∧
    (Beat (7*η) H m → ∃ p ∈ Ioc (z m) (z (2*m)), ∀ y ∈ Icc (z 0) (z m), V y < V p) ∧
    ((∃ y ∈ Ico (z 0) (z m), ∀ p ∈ Icc (z m) (z (2*m)), V p < V y) → ¬ Beat (7*η) H m) ∧
    (¬ BeatEq (-(7*η)) H m → (∃ j ∈ Finset.Ioc m (2*m), H m + 7*η < H j) →
      ∃ y ∈ Ico (z 0) (z m), ∀ p ∈ Icc (z m) (z (2*m)), V p < V y) := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (h1 0 (Nat.zero_le _))
  have a1 (j : ℕ) (hj : j ≤ 2*m) := (abs_le.mp (h1 j hj)).1
  have a2 (j : ℕ) (hj : j ≤ 2*m) := (abs_le.mp (h1 j hj)).2
  have hle {i j : ℕ} (h : i ≤ j) : z i ≤ z j := hz.monotone h
  -- the values left of x are close to those at the mesh
  have left (y : ℝ) (hy : y ∈ Icc (z 0) (z m)) : ∃ i < m, V y ≤ H i + c + 3*η := by
    obtain ⟨i, -, hi, h3⟩ := find_cell hm hy
    exact ⟨i, hi, by linarith [(abs_le.mp (h2 i (by omega) y h3)).2, a2 i (by omega)]⟩
  have right (y : ℝ) (hy : y ∈ Icc (z m) (z (2*m))) : ∃ i, m ≤ i ∧ i < 2*m ∧
      V y ≤ H i + c + 3*η ∧ V y ≤ H (i+1) + c + 5*η := by
    obtain ⟨i, hi, hi', h3⟩ := find_cell (by omega : m < 2*m) hy
    have h4 := (abs_le.mp (h2 i hi' y h3)).2
    have h5 := (abs_le.mp (h2 i hi' (z (i+1)) ⟨hle (Nat.le_succ i), le_rfl⟩)).1
    exact ⟨i, hi, hi', by linarith [a2 i (by omega)], by linarith [a2 (i+1) (by omega)]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨p, hp, h3⟩
    obtain ⟨i, hi, hi', -, h4⟩ := right p ⟨hp.1.le, hp.2⟩
    refine ⟨i+1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, fun j hj => ?_⟩
    rw [Finset.mem_range] at hj
    linarith [h3 (z j) ⟨hle (Nat.zero_le j), hle (by omega)⟩, a1 j (by omega)]
  · rintro ⟨j, hj, h3⟩
    rw [Finset.mem_Ioc] at hj
    refine ⟨z j, ⟨hz hj.1, hle hj.2⟩, fun y hy => ?_⟩
    obtain ⟨i, hi, h4⟩ := left y hy
    linarith [h3 i (Finset.mem_range.mpr (by omega)), a1 j hj.2]
  · rintro ⟨y, hy, h3⟩ ⟨j, hj, h4⟩
    rw [Finset.mem_Ioc] at hj
    obtain ⟨i, hi, h5⟩ := left y ⟨hy.1, hy.2.le⟩
    linarith [h3 (z j) ⟨hle hj.1.le, hle hj.2⟩, h4 i (Finset.mem_range.mpr (by omega)), a1 j hj.2]
  · rintro h3 ⟨j, hj, h4⟩
    simp only [BeatEq, not_exists, not_and, not_forall, not_le] at h3
    obtain ⟨i, hi, h5⟩ := Finset.exists_max_image (Finset.range (m+1)) H ⟨0, by simp⟩
    rw [Finset.mem_range] at hi
    have h6 (p : ℕ) (hp : p ∈ Finset.Ioc m (2*m)) : H p < H i - 7*η := by
      obtain ⟨q, hq, h7⟩ := h3 p hp
      linarith [h5 q hq]
    have h7 := h6 j hj
    have him : i ≠ m := fun h => by rw [h] at h7; linarith
    refine ⟨z i, ⟨hle (Nat.zero_le i), hz (by omega)⟩, fun p hp => ?_⟩
    obtain ⟨q, hq, hq', h8, -⟩ := right p hp
    have h9 := a1 i (by omega)
    rcases hq.eq_or_lt with rfl | hq
    · linarith
    · linarith [h6 q (Finset.mem_Ioc.mpr ⟨hq, hq'.le⟩)]

/-- The model as a function of the vector of increments. -/
def hillVec (m l : ℕ) (u : ℝ) (v : EuclideanSpace ℝ (Fin (2*m))) (j : ℕ) : ℝ :=
  (√(l:ℝ))⁻¹ * ∑ i ∈ Finset.range j, vecExt v i - (((j:ℝ) - m)/l + u)^2

theorem hillVec_continuous (m l : ℕ) (u : ℝ) (j : ℕ) : Continuous fun v => hillVec m l u v j := by
  have := fun i => vecExt_continuous (m := 2*m) i
  unfold hillVec; fun_prop

theorem hillVec_limit (m l : ℕ) (u : ℝ) (g : ℕ → ℝ) {j : ℕ} (hj : j ≤ 2*m) :
    hillVec m l u (limitVec 1 (2*m) g) j = hill m l u g j := by
  rw [hillVec, hill, psum]
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i < 2*m := (Finset.mem_range.mp hi).trans_le hj
  simp [vecExt, this, limitVec]

theorem Beat.congr {Y Y' : ℕ → ℝ} (h : ∀ j ≤ 2*m, Y j = Y' j) (t : ℝ) :
    (Beat t Y m ↔ Beat t Y' m) ∧ (BeatEq t Y m ↔ BeatEq t Y' m) := by
  constructor <;>
  · refine exists_congr fun j => and_congr_right fun hj => forall₂_congr fun i hi => ?_
    rw [Finset.mem_Ioc] at hj
    rw [Finset.mem_range] at hi
    rw [h i (by omega), h j hj.2]

theorem beat_open (m l : ℕ) (u t : ℝ) : IsOpen {v | Beat t (hillVec m l u v) m} := by
  have e : {v | Beat t (hillVec m l u v) m} = ⋃ j ∈ Finset.Ioc m (2*m),
      ⋂ i ∈ Finset.range (m+1), {v | hillVec m l u v i + t < hillVec m l u v j} := by
    ext g; simp [Beat]
  rw [e]
  exact isOpen_biUnion fun j _ => isOpen_biInter_finset fun i _ =>
    isOpen_lt ((hillVec_continuous m l u i).add_const t) (hillVec_continuous m l u j)

theorem beatEq_closed (m l : ℕ) (u t : ℝ) : IsClosed {v | BeatEq t (hillVec m l u v) m} := by
  have e : {v | BeatEq t (hillVec m l u v) m} = ⋃ j ∈ Finset.Ioc m (2*m),
      ⋂ i ∈ Finset.range (m+1), {v | hillVec m l u v i + t ≤ hillVec m l u v j} := by
    ext g; simp [BeatEq]
  rw [e]
  exact (Finset.finite_toSet _).isClosed_biUnion fun j _ => isClosed_biInter fun i _ =>
    isClosed_le ((hillVec_continuous m l u i).add_const t) (hillVec_continuous m l u j)

/-- The scaled empirical distribution function on the mesh, without observations at the mesh. -/
theorem mesh_close (h : Falls f g x θ lam) (hn : 0 < n) (hl : 0 < l) {X : Fin n → ℝ}
    (hX : ∀ j ≤ 2*m, ∀ i, X i ≠ mesh x lam m l n j)
    (hd : ∀ j ≤ 2*m, |rho θ lam n * (prim f (mesh x lam m l n j) - prim f x -
      line f x θ lam u n * (mesh x lam m l n j - x)) +
        ((((j:ℝ)-m)/l)^2 + 2*u*(((j:ℝ)-m)/l))| ≤ η) :
    ∃ c, ∀ j ≤ 2*m, |rho θ lam n * (upCdf X (mesh x lam m l n j) -
        line f x θ lam u n * mesh x lam m l n j) -
      hillVec m l u (errVec f (√l*(rho θ lam n/n)) (mesh x lam m l n) (2*m) X) j - c| ≤ η := by
  set z := mesh x lam m l n
  set ρ := rho θ lam n
  set a := line f x θ lam u n
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hs : 0 < √(l:ℝ) := Real.sqrt_pos.mpr hl'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hz : Monotone z := h.mesh_mono m l n
  refine ⟨ρ*(upCdf X (z 0) - prim f (z 0)) + ρ*(prim f x - a*x) + u^2, fun j hj => ?_⟩
  have e : (√(l:ℝ))⁻¹ * ∑ i ∈ Finset.range j, vecExt (errVec f (√l*(ρ/n)) z (2*m) X) i =
      ρ * (upCdf X (z j) - upCdf X (z 0) - (prim f (z j) - prim f (z 0))) := by
    have h1 : ∑ i ∈ Finset.range j, vecExt (errVec f (√l*(ρ/n)) z (2*m) X) i =
        ∑ i ∈ Finset.range j, √l*(ρ/n)*(n*massErr f X (z i) (z (i+1))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i < 2*m := (Finset.mem_range.mp hi).trans_le hj
      simp [vecExt, this, errVec]
    have h2 : ∑ i ∈ Finset.range j, massErr f X (z i) (z (i+1)) =
        upCdf X (z j) - upCdf X (z 0) - (prim f (z j) - prim f (z 0)) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · rw [Finset.range_eq_Ico, massErr_sum f X hz hj0, massErr,
          sampleMass_eq X (hz (Nat.zero_le j)), left_eq (hX j hj), left_eq (hX 0 (Nat.zero_le _))]
    rw [h1, ← h2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [hillVec, e]
  refine le_of_eq_of_le ?_ (hd j hj)
  congr 1; ring

end OracleCount.TautString
