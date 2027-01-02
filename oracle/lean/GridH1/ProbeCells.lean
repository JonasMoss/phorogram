module
public import GridH1.LocalOffset
public import GridH1.SparseRuns

/-! From stopped local scans to fine probability cells.
The last incomplete probe window is paid for once per parent. -/
open Set Real MeasureTheory OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk

variable {n G N D Q c a : ℕ} {X : Fin n → ℝ} {P : Bins} {f g v : ℝ → ℝ}
  {w H R A B M lam E : ℝ} {O : Set ℝ} {S : Finset ℕ}

def probeIndices (τ : ℕ → ℝ) (G Q N a : ℕ) : Finset ℕ :=
  (Finset.range (G+1)).filter fun i => i+2*Q ≤ G ∧
    τ i ∈ Ioc (left N a) (right N a) ∧ τ (i+2*Q) ≤ right N a

theorem probeIndices_mem {τ : ℕ → ℝ} {i : ℕ} :
    i ∈ probeIndices τ G Q N a ↔ i+2*Q ≤ G ∧
    τ i ∈ Ioc (left N a) (right N a) ∧ τ (i+2*Q) ≤ right N a := by
  simp only [probeIndices,Finset.mem_filter,Finset.mem_range]
  exact and_iff_right_of_imp fun h => by omega

private theorem clock_short {τ : ℕ → ℝ} (clock : Clock τ n G lam M)
    (mp : 0 ≤ M) (scale : M*(2*Q/G) ≤ c*width D)
    {i u : ℕ} (ui : u ≤ i) (ig : i ≤ G) (gap : i ≤ u+2*Q) :
    τ i-τ u ≤ c*width D := by
  have np : (0:ℝ) < n := by exact_mod_cast clock.npos
  have le : (i:ℝ) ≤ u+2*(Q:ℝ) := by exact_mod_cast gap
  apply le_of_mul_le_mul_left _ np
  refine (clock.high u i ui ig).trans (le_trans ?_ (mul_le_mul_of_nonneg_left scale np.le))
  rw [show (n:ℝ)*(M*(2*Q/G)) = M*((n:ℝ)/G*(2*Q)) by ring]
  gcongr
  linarith

theorem probe_cells {τ : ℕ → ℝ} (clock : Clock τ n G lam M) (last : τ G = 1)
    (mp : 0 ≤ M) (scale : M*(2*Q/G) ≤ c*width D) (ha : a < 2^N)
    (inside : ∀ i ∈ S, i ≤ G ∧ τ i ∈ Ioc (left N a) (right N a))
    {U : Finset ℕ} (sub : U ⊆ probeIndices τ G Q N a)
    (cover : ∀ i ∈ S, i ∈ probeIndices τ G Q N a → ∃ u ∈ U, u ≤ i ∧ i < u+2*Q) :
    (S.image fun i => cellOf D (τ i)).card ≤ (2*c+1)*(U.card+1) := by
  let Y := insert (right N a) (U.image τ)
  have card : Y.card ≤ U.card+1 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add Finset.card_image_le le_rfl)
  have lp := left_nonneg N a
  refine (nearby_cells (Y := Y) (y := id)
    (fun i hi => lp.trans_lt (inside i hi).2.1) ?_).trans (Nat.mul_le_mul_left _ card)
  intro i hi
  obtain ⟨ig,mem⟩ := inside i hi
  by_cases h : i ∈ probeIndices τ G Q N a
  · obtain ⟨u,hu,ui,iu⟩ := cover i hi h
    refine ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu),
      lp.trans_lt (probeIndices_mem.mp (sub hu)).2.1.1,?_⟩
    rw [id,abs_of_nonneg (sub_nonneg.mpr (clock.mono ui))]
    exact clock_short clock mp scale ui ig iu.le
  refine ⟨_,Finset.mem_insert_self _ _,lp.trans_lt (left_lt_right _ _),?_⟩
  rw [id,abs_of_nonpos (sub_nonpos.mpr mem.2),neg_sub]
  by_cases e : i+2*Q ≤ G
  · have b : right N a ≤ τ (i+2*Q) := le_of_not_gt fun lt =>
      h (probeIndices_mem.mpr ⟨e,mem,lt.le⟩)
    exact (sub_le_sub b le_rfl).trans (clock_short clock mp scale (by omega) e le_rfl)
  have b : right N a ≤ τ G := (right_le ha).trans_eq last.symm
  exact (sub_le_sub b le_rfl).trans (clock_short clock mp scale ig le_rfl (by omega))

/-- Use one interior witness for the parent. Other sites can come from
different runs and only need drift at most H. -/
theorem InteriorSite.cells {k : ℕ} (inside : InteriorSite g A B O X P G w R k)
    (hf : PosDens f g lam) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (fit : GridFit f X G P) (hx : ∀ i, 0 ≤ X i)
    (hn : 0 < n) (hg : 0 < G) (hq : 0 < Q) (hr : 0 < R) (hw : 0 < w)
    (ha : a < 2^N) (anchor : gridTime f G k ∈ Ioc (left N a) (right N a))
    (short : width N ≤ lam*w)
    (en : HasEnergyOn v (left N a) (right N a) E) (low : n*(E*width N) ≤ (R/2)^2)
    (curve : ∀ x ∈ Icc (0:ℝ) 1,
      before (times f X) (prim f x) - n*prim f x - √(n:ℝ)*v (prim f x) = drift X P x)
    (scale : M*(2*Q/G) ≤ c*width D) (le : H ≤ R)
    (mem : ∀ i ∈ S, i ≤ G ∧ gridTime f G i ∈ Ioc (left N a) (right N a))
    (hit : ∀ i ∈ S, |drift X P ((i:ℝ)/G)| ≤ H) :
    ∃ j : ℤ, (S.image fun i => cellOf D (gridTime f G i)).card ≤
      (2*c+1)*(scanCount (gridTime f G) n Q (left N a) R
        (probeIndices (gridTime f G) G Q N a) j (times f X)+1) := by
  obtain ⟨V,hk,sel⟩ := inside
  obtain ⟨j,_,_,U,sub,card,cover⟩ := sel.local_offset
    (S := probeIndices (gridTime f G) G Q N a) hf fit hx hn hg hq hr hw hk anchor
    (by rwa [right_sub_left]) en (by rwa [right_sub_left]) curve
    (fun _ hi => probeIndices_mem.mp hi)
  have last : gridTime f G G = 1 := by
    simp [gridTime,div_self (by positivity : (G:ℝ) ≠ 0),hf.prim_one]
  have mp := (hf.fpos 0).le.trans (bound 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨j,?_⟩
  rw [← card]
  exact probe_cells (gridClock hf bound hn hg) last mp scale ha mem sub
    (fun i hi e => cover i e ((hit i hi).trans le))

end OracleCount.GridH1
