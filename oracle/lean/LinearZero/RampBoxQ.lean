module

public import LinearZero.RampBoxScan

/-!
# An executable rational decoder for the real scan table

The input sample consists of rationals in arbitrary label order. The
output is the same finite collection of records as in the real scan
theorem, before pruning. The decoder requires no algebraic numbers.
-/

@[expose] public section
namespace LinearZero.Scan.Q

variable {n : ℕ}

def below (X : Fin n → ℚ) (t : ℚ) := (Finset.univ.filter fun i => X i < t).card
def upto (X : Fin n → ℚ) (t : ℚ) := (Finset.univ.filter fun i => X i ≤ t).card

def mesh (n : ℕ) : ℚ := (1 / (n : ℚ))^2 / 16
def tick (n : ℕ) : ℚ := mesh n / (512 * (n : ℚ))
def share (n i j : ℕ) : ℚ := j / (n:ℚ) - i / (n:ℚ)
def grid (n k : ℕ) : ℚ := k * (mesh n / 2)

def width (n : ℕ) (U q : ℚ) : ℚ :=
  if 0 ≤ q ∧ 2*q ≤ U then
    (Nat.sqrt ⌊(q/tick n)^2/(U-2*q)⌋₊ : ℚ) * tick n
  else 0

def passes (X : Fin n → ℚ) (j : ℕ) (R U : ℚ) (i : ℕ) : Prop :=
  let q := share n i j
  let y := R - width n U q
  ∃ z ∈ insert y (Finset.univ.image X), (below X z ≤ i ∧ i ≤ upto X z) ∧ z ≤ y ∧
    (U-2*q)*(y-z) ≤ mesh n

instance (X : Fin n → ℚ) (j : ℕ) (R U : ℚ) : DecidablePred (passes X j R U) :=
  fun i => by unfold passes; dsimp; infer_instance

def pick (X : Fin n → ℚ) (j : ℕ) (R U : ℚ) : ℕ :=
  Nat.findGreatest (passes X j R U) (j-1)

def decode (X : Fin n → ℚ) : ℕ → ℕ → ℚ → ℚ → List ℕ
  | 0, _, _, _ => []
  | k+1, j, R, U =>
    let i := pick X j R U
    let q := share n i j
    i :: decode X k i (R-width n U q) (U-4*q)

def ends (X : Fin n → ℚ) : Finset (ℚ × ℕ) :=
  insert (1,n) ((Finset.univ.image fun i => (X i, below X (X i))) ∪
    (Finset.univ.image fun i => (X i, upto X (X i))))

def records (X : Fin n → ℚ) : Finset ((ℚ × ℕ) × List ℕ) :=
  ((ends X) ×ˢ (Finset.range (864*n^2+1) ×ˢ Finset.range (n+1))).image
    fun e => (e.1,decode X e.2.2 e.1.2 e.1.1 (grid n e.2.1))

noncomputable section
open FreeCuts Rigid

def real (X : Fin n → ℚ) : Fin n → ℝ := fun i => X i

def knot (a : ℚ × ℕ) : Knot := (a.1,a.2)

@[simp] theorem below_real (X : Fin n → ℚ) (t : ℚ) :
    FreeCuts.below (real X) t = below X t := by
  simp [FreeCuts.below,real,below]

@[simp] theorem upto_real (X : Fin n → ℚ) (t : ℚ) :
    FreeCuts.upto (real X) t = upto X t := by
  simp [FreeCuts.upto,real,upto]

@[simp] theorem mesh_real (n : ℕ) : (mesh n : ℝ) = Scan.mesh n := by
  simp [mesh,Scan.mesh]

@[simp] theorem tick_real (n : ℕ) : (tick n : ℝ) = Scan.tick n := by
  simp [tick,Scan.tick]

@[simp] theorem share_real (n i j : ℕ) : (share n i j : ℝ) = Scan.share n i j := by
  simp [share,Scan.share]

@[simp] theorem grid_real (n k : ℕ) : (grid n k : ℝ) = Scan.grid n k := by
  simp [grid,Scan.grid]

private theorem floor_real (q : ℚ) : ⌊(q:ℝ)⌋₊ = ⌊q⌋₊ := by
  rw [← Int.floor_toNat, Rat.floor_cast, Int.floor_toNat]

@[simp] theorem width_real (n : ℕ) (U q : ℚ) :
    (width n U q : ℝ) = Scan.width n U q := by
  have h : 0 ≤ (q:ℝ) ∧ 2*(q:ℝ) ≤ U ↔ 0 ≤ q ∧ 2*q ≤ U := by norm_cast
  have e : (((q/tick n)^2 / (U-2*q) : ℚ):ℝ) =
      ((q:ℝ)/Scan.tick n)^2 / ((U:ℝ)-2*q) := by simp
  rw [width_finite,← e,floor_real,width]
  simp only [h]
  split <;> simp

private theorem cast_test (X : Fin n → ℚ) (i : ℕ) (U q y z : ℚ) :
    ((↑z,i) ∈ allowed (real X) ∧ (z:ℝ) ≤ y ∧
      ((U:ℝ)-2*q)*(y-z:ℝ) ≤ Scan.mesh n) ↔
      (below X z ≤ i ∧ i ≤ upto X z) ∧ z ≤ y ∧ (U-2*q)*(y-z) ≤ mesh n := by
  rw [← mesh_real]
  simp only [allowed,Set.mem_ofPred_eq,below_real,upto_real]
  norm_cast

theorem passes_real (X : Fin n → ℚ) (j : ℕ) (R U : ℚ) (i : ℕ) :
    Scan.passes (real X) j R U i ↔ passes X j R U i := by
  rw [passes_finite,passes]
  let q := share n i j
  let y := R - width n U q
  have e : (y : ℝ) = (R:ℝ) - Scan.width n U (Scan.share n i j) := by simp [y,q]
  dsimp only
  rw [← e, ← share_real]
  simp only [Finset.exists_mem_insert,Finset.exists_mem_image]
  exact or_congr (cast_test X i U q y y) (exists_congr fun k =>
    and_congr_right fun _ => cast_test X i U q y (X k))

theorem pick_real (X : Fin n → ℚ) (j : ℕ) (R U : ℚ) :
    Scan.pick (real X) j R U = pick X j R U := by
  classical
  exact le_antisymm
    (Nat.findGreatest_mono (fun i => (passes_real X j R U i).mp) le_rfl)
    (Nat.findGreatest_mono (fun i => (passes_real X j R U i).mpr) le_rfl)

theorem decode_real (X : Fin n → ℚ) (k j : ℕ) (R U : ℚ) :
    Scan.decode (real X) k j R U = decode X k j R U := by
  induction k generalizing j R U with
  | zero => rfl
  | succ k ih =>
    rw [Scan.decode,decode,pick_real]
    dsimp only
    rw [← ih]
    simp

theorem ends_real (X : Fin n → ℚ) :
    Scan.ends (real X) = (ends X).image knot := by
  classical
  simp only [Scan.ends,ends,Finset.image_insert,Finset.image_union,Finset.image_image,knot,
    Function.comp_def,Rat.cast_one]
  have h (i) := below_real X (X i)
  have h' (i) := upto_real X (X i)
  simp only [real] at h h' ⊢
  simp only [h,h']

/-- Every record in the real scan is computed by the rational decoder.
No distribution or distinctness hypothesis is needed for this identity. -/
theorem records_real (X : Fin n → ℚ) :
    Scan.records (real X) = (records X).image (fun p => (knot p.1,p.2)) := by
  classical
  ext z
  simp only [Scan.records,records,ends_real,Finset.image_image,Finset.mem_image,
    Finset.mem_product,Function.comp_apply]
  constructor
  · rintro ⟨⟨b,i,j⟩,⟨⟨a,ha,hb⟩,hi,hj⟩,rfl⟩
    dsimp only at hb
    subst b
    refine ⟨(a,i,j),⟨ha,hi,hj⟩,?_⟩
    dsimp only [knot]
    rw [← grid_real,decode_real]
  · rintro ⟨⟨a,i,j⟩,⟨ha,hi,hj⟩,rfl⟩
    refine ⟨(knot a,i,j),⟨⟨a,ha,rfl⟩,hi,hj⟩,?_⟩
    dsimp only [knot]
    rw [← grid_real,decode_real]

end
end LinearZero.Scan.Q
