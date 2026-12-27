module

public import LinearZero.RampMeterPath

/-!
# Metered graph construction and rational loss calls

Charge one local kernel per record, key, edge, or arc. Finite images,
unions and sorting additionally reserve pairwise comparison and copying
space in the schedule. The scan decodes every requested prefix independently.
-/

@[expose] public section
namespace LinearZero.GridPath.Meter
open Scan.Q Adaptive
open Scan.Q.Bits (starts common)

variable {n : ℕ} {Y : Fin n → ℚ}

/-- Materializing r items with a linear duplicate search per insertion,
or sorting by insertion. Includes the empty batch. -/
def batchUnits (r : ℕ) := (r+1)^2

def graph (Y : Fin n → ℚ) : Run (Finset Key) :=
  let V := vertices Y
  let S := starts Y
  let R := S.image fun e => (e.1,decode Y e.2.2 e.1.2 e.1.1 (grid n e.2.1))
  let pairs := V ×ˢ R
  let K := (pairs.image fun z => (z.1,z.2.1,z.2.2.reverse.tail)) ∪
    (V.image fun b => ((0,0),b,[]))
  let E := K.filter fun z => z.1 ∈ V ∧ z.2.1 ∈ V ∧
    z.1.2 < z.2.1.2 ∧ valid Y z.1 z.2.1 z.2.2
  ⟨E, batchUnits (2*n+2) + batchUnits S.card +
    2*batchUnits (pairs.card + V.card) + (K.card+1)⟩

theorem graph_eq (Y : Fin n → ℚ) : (graph Y).out = edges Y := rfl

def prepare (hn : 0 < n) (b : ℕ) (Y : Fin n → ℚ) : Run (List Arc) :=
  let g := graph Y
  letI := edgeOrder Y
  let attached : Finset ↥(edges Y) := g.out.attach
  let es := attached.sort (@LE.le _ (edgeOrder Y).toLE)
  let raw := es.flatMap (proposals hn b Y)
  let good := raw.filter fun a => decide (legal Y (scale b Y) a)
  ⟨good,g.units + batchUnits g.out.card + (es.length+1) + (raw.length+1)⟩

theorem prepare_eq (hn : 0 < n) (b : ℕ) (Y : Fin n → ℚ) :
    (prepare hn b Y).out = arcs (generate hn) b Y := rfl

def lossCall (hn : 0 < n) (b : ℕ) (Y : Fin n → ℚ) : Run (ℚ × List ℕ) :=
  if spaced Y 0 then
    let A := prepare hn b Y
    let r := finish n (scale b Y) A.out
    ⟨r.out,1+A.units+r.units⟩
  else ⟨(0,[]),1⟩

theorem lossCall_eq (hn : 0 < n) (b : ℕ) (Y : Fin n → ℚ) :
    (lossCall hn b Y).out = solver (generate hn) b Y := by
  unfold lossCall solver
  split
  · exact (finish_spec n (scale b Y) (arcs (generate hn) b Y)).1
  rfl

theorem start_count (Y : Fin n → ℚ) : (starts Y).card ≤
    (2*n+1)*((864*n^2+1)*(n+1)) := by
  have h : (ends Y).card ≤ 2*n+1 := by
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (Finset.card_union_le _ _).trans
    rw [two_mul]
    exact Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
  rw [starts,Finset.card_product,Finset.card_product,Finset.card_range,Finset.card_range]
  exact Nat.mul_le_mul_right _ h

def candidates (Y : Fin n → ℚ) := (vertices Y).card * (records Y).card + (vertices Y).card

theorem key_count (Y : Fin n → ℚ) : (keys Y).card ≤ candidates Y := by
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add (Finset.card_image_le.trans_eq (Finset.card_product ..))
    Finset.card_image_le

theorem candidate_count (Y : Fin n → ℚ) :
    candidates Y ≤ (2*n+2)*(starts Y).card + (2*n+2) := by
  have hv : (vertices Y).card ≤ 2*n+2 := by
    have h := Cone.Graph.Table.vertex_bound (real Y)
    rw [Fintype.card_coe,vertices_real,Finset.card_image_of_injective _ knot_injective] at h
    exact h
  have hr : (records Y).card ≤ (starts Y).card := Finset.card_image_le
  exact Nat.add_le_add (Nat.mul_le_mul hv hr) hv

theorem graph_units (Y : Fin n → ℚ) : (graph Y).units =
    batchUnits (2*n+2) + batchUnits (starts Y).card +
      2*batchUnits (candidates Y) + ((keys Y).card+1) := by
  unfold candidates
  rw [← Finset.card_product]
  rfl

theorem prepare_units (hn : 0 < n) (b : ℕ) (Y : Fin n → ℚ) :
    (prepare hn b Y).units = (graph Y).units + batchUnits (edges Y).card +
      ((edges Y).card+1) + ((generate hn b Y).length+1) := by
  conv_rhs => arg 1; arg 2; rw [← edgeList_length]
  rfl

/-- A common bound for the inputs of the batches, before deduplication
or filtering. The final factor of three allows all initial placements. -/
theorem sizes (hn : 0 < n) {D : ℕ} (hy : Query Y D) (b : ℕ) {z : ℕ} (hz : n+1 ≤ z) :
    let B := 11000*z^5
    2*n+2+1 ≤ B ∧ (starts Y).card+1 ≤ B ∧ candidates Y+1 ≤ B ∧
      (keys Y).card+1 ≤ B ∧ (edges Y).card+1 ≤ B ∧
      (generate hn b Y).length+1 ≤ B ∧ (prepare hn b Y).out.length+1 ≤ B := by
  have h1 : 1 ≤ z := by omega
  have h2 : 1 ≤ z^2 := one_le_pow₀ h1
  have hg : 864*n^2+1 ≤ 865*z^2 := by
    have := Nat.pow_le_pow_left (show n ≤ z by omega) 2
    omega
  have hv : 2*n+2 ≤ 2*z := by omega
  have ht : 2*n+1 ≤ 2*z := by omega
  have hs : (starts Y).card ≤ 1730*z^4 := by
    apply (start_count Y).trans
    calc
      _ ≤ 2*z*(865*z^2*z) := by gcongr
      _ = _ := by ring
  have hc : candidates Y ≤ 3462*z^5 := by
    apply (candidate_count Y).trans
    calc
      _ ≤ 2*z*(1730*z^4)+2*z := by gcongr
      _ ≤ _ := by nlinarith [show z ≤ z^5 from le_self_pow₀ h1 (by decide)]
  have hk := key_count Y
  have he : (edges Y).card ≤ (keys Y).card := Finset.card_filter_le _ _
  have hr := sparse hn b Y D hy
  have hf : (prepare hn b Y).out.length ≤ (generate hn b Y).length := by
    rw [prepare_eq,arcs]
    exact List.length_filter_le _ _
  have h4 : z^4 ≤ z^5 := Nat.pow_le_pow_right h1 (by decide)
  have h5 : z ≤ z^5 := le_self_pow₀ h1 (by decide)
  generalize (prepare hn b Y).out.length = f at *
  generalize (generate hn b Y).length = g at *
  generalize (edges Y).card = e at *
  generalize (keys Y).card = k at *
  generalize candidates Y = c at *
  generalize (starts Y).card = r at *
  dsimp only
  omega

end LinearZero.GridPath.Meter
