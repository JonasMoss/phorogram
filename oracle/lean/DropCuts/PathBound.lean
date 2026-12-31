module
public import DropCuts.Site
public import DropCuts.Mesh
import Mathlib.Tactic

/-! An upper bound for the best sub-partition of a fit, for one path: the best chain on the mesh in
the good blocks, and one bin over each run of bad ones. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.DropCuts
open Penalised.Local BestWidth SharpRisk
open Penalised.Extreme.Fast.WienerClock (amp point)

variable {W : Path} {w d D h ω θ p L : ℝ} {m K : ℕ} {l : List Bin}

/-- A crude bound for the risk of a bin that starts in block j and ends s blocks later. -/
def crude (h : ℝ) (m j s : ℕ) (W : Path) : ℝ :=
  ((s+2)*(m*h))^3/12+8*amp (j*(m*h)) ((s+2)*(m*h)) W^2/h

theorem risk_crude {u E x y : ℝ} (hE : 0 < E) (hh : 0 < h) (h1 : u ≤ x) (h2 : x+h/2 ≤ y) (h3 : y ≤ u+E) :
    risk W 1 (x,y) ≤ E^3/12+8*amp u E W^2/h := by
  have a1 := point W hE (x := x) ⟨h1,by linarith⟩
  have a2 := point W hE (x := y) ⟨by linarith,h3⟩
  have a3 : |W y-W x| ≤ 2*amp u E W := by
    calc |W y-W x| = |(W y-W u)-(W x-W u)| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have a4 : (W y-W x)^2 ≤ 4*amp u E W^2 := by
    calc (W y-W x)^2 = |W y-W x|^2 := (sq_abs _).symm
      _ ≤ (2*amp u E W)^2 := pow_le_pow_left₀ (abs_nonneg _) a3 2
      _ = _ := by ring
  have a5 : (y-x)^3 ≤ E^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have a6 : (W y-W x)^2/(y-x) ≤ 4*amp u E W^2/(h/2) := by gcongr; linarith
  have a7 : 4*amp u E W^2/(h/2) = 8*amp u E W^2/h := by field_simp; ring
  simp only [risk,Penalised.Local.bias,noise,one_pow,one_mul]
  linarith

/-- k = 0: some site of block j is bad. k > 0: the first sites of the k next blocks are bad. -/
def Bad (A : Set Path) (h : ℝ) (m j : ℕ) : ℕ → Set Path
  | 0 => {W | ∃ a ≤ m, piece h (j*m+a) W ∉ A}
  | k+1 => {W | ∀ a, 1 ≤ a → a ≤ k+1 → piece h ((j+a)*m) W ∉ A}

/-- The charge for block j. -/
def charge (A : Set Path) (θ h : ℝ) (m K j : ℕ) (W : Path) : ℝ :=
  if j < K then (1+4*θ)*opt (meshRisk W h (j*(m*h))) m+m*θ+
    ∑ k ∈ Finset.range (K+1), (Bad A h m j k).indicator (crude h m j (k+1)) W
  else crude h m j 1 W

theorem crude_nonneg (hh : 0 < h) (m j s : ℕ) (W : Path) : 0 ≤ crude h m j s W := by unfold crude; positivity

theorem risk_nonneg {a b : ℝ} (h : a ≤ b) : 0 ≤ risk W 1 (a,b) := by
  have : 0 ≤ b-a := sub_nonneg.mpr h
  simp only [risk,Penalised.Local.bias,noise]; positivity

theorem mesh_nonneg (hh : 0 < h) (a₀ : ℝ) : 0 ≤ opt (meshRisk W h a₀) m := by
  refine opt_nonneg (fun i j hij => risk_nonneg ?_) m
  have : (i:ℝ)*h ≤ j*h := by gcongr
  linarith

theorem charge_nonneg (A : Set Path) (hθ : 0 < θ) (hh : 0 < h) (m K j : ℕ) (W : Path) : 0 ≤ charge A θ h m K j W := by
  unfold charge
  split
  · have := mesh_nonneg (W := W) (m := m) hh (j*(m*h))
    have : 0 ≤ ∑ k ∈ Finset.range (K+1), (Bad A h m j k).indicator (crude h m j (k+1)) W :=
      Finset.sum_nonneg fun k _ => indicator_nonneg (fun W _ => crude_nonneg hh m j (k+1) W) W
    positivity
  · exact crude_nonneg hh m j 1 W

/-- **The bound for one path.** -/
theorem path_bound (hf : IsFit d p L W l) (hd : 0 < d) (hp : 0 ≤ p) (hD : 0 < D) (hθ : 0 < θ) (hθ' : θ ≤ 1/4)
    (hh : 0 < h) (hDh : D ≤ θ*h) (hω : 4*ω^2*(1+1/θ) ≤ θ*((1-θ)*h)) (hω0 : 0 ≤ ω)
    (hw : √(2*p)+√(2*d)*D ≤ w) (hm : 0 < m) (hK : K*(m*h)+2*h ≤ L) (hK' : L ≤ (K+1)*(m*h)+2*h) :
    ∃ l', Drops L l l' ∧ total (risk W 1) l' ≤ ∑ j ∈ Finset.range (K+1), charge (Good ω w d D) θ h m K j W := by
  classical
  set A := Good ω w d D
  have hDh' : D ≤ h/4 := hDh.trans (by nlinarith)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hT : h ≤ m*h := by nlinarith
  have hT0 : 0 < m*h := by linarith
  have hKT : 0 ≤ (K:ℝ)*(m*h) := by positivity
  have hLS : L ∈ ends l := by
    obtain ⟨u,x,y,v,hl,g1,g2,g3,g4,g5⟩ := wide_over (t := L-d/2) hd hf.1 (by
      have := (hf.1.le hd.le)
      by_contra hc
      obtain ⟨u,x,y,v,hl,g1,g2,g3,g4,g5⟩ := wide_over (t := 0) hd hf.1 le_rfl (by linarith)
      linarith [g1.le hd.le,g3.le hd.le]) (by linarith)
    refine ⟨(x,y),by simp [hl],?_⟩
    have := g3.le hd.le
    cases g3 with
    | nil => rfl
    | cons hab ht => linarith [ht.le hd.le]
  -- the cuts near good sites
  have cut (k : ℕ) (hk : k ≤ K*m) (hg : piece h k W ∈ A) : ∃ x ∈ ends l, k*h < x ∧ x ≤ k*h+D := by
    refine good_cut hf hd hp hD (by linarith) ?_ hw hg
    have : (k:ℝ)*h ≤ (K*m:ℕ)*h := by gcongr
    push_cast at this; linarith
  let τ (k : ℕ) : ℝ := if k = 0 then 0 else if hx : ∃ x ∈ ends l, k*h < x ∧ x ≤ k*h+D then hx.choose else 0
  have τ0 : τ 0 = 0 := by simp [τ]
  have τ1 (k : ℕ) (hk0 : k ≠ 0) (hk : k ≤ K*m) (hg : piece h k W ∈ A) : τ k ∈ ends l ∧ k*h < τ k ∧ τ k ≤ k*h+D := by
    have hx := cut k hk hg
    simp only [τ,ite_eq_right hk0,dite_eq_left hx]
    exact hx.choose_spec
  have τ2 (k : ℕ) (hk : k ≤ K*m) (hg : k ≠ 0 → piece h k W ∈ A) : k*h ≤ τ k ∧ τ k ≤ k*h+D := by
    rcases eq_or_ne k 0 with rfl|hk0
    · rw [τ0]; constructor <;> simp [hD.le]
    · obtain ⟨_,h1,h2⟩ := τ1 k hk0 hk (hg hk0); exact ⟨h1.le,h2⟩
  let P (i : ℕ) : Prop := i = 0 ∨ i = K+1 ∨ (i ≤ K ∧ piece h (i*m) W ∈ A)
  let pos (i : ℕ) : ℝ := if i = K+1 then L else τ (i*m)
  have cast_T (i : ℕ) : ((i*m:ℕ):ℝ)*h = i*(m*h) := by push_cast; ring
  have pos1 (i : ℕ) (hi : i ≤ K) (hP : P i) : i*(m*h) ≤ pos i ∧ pos i ≤ i*(m*h)+D ∧ (i ≠ 0 → pos i ∈ ends l) := by
    have hi' : i ≠ K+1 := by omega
    have hg (h0 : i*m ≠ 0) : piece h (i*m) W ∈ A := by
      rcases hP with rfl|h|h
      · simp at h0
      · exact absurd h hi'
      · exact h.2
    have hle : i*m ≤ K*m := Nat.mul_le_mul_right _ hi
    obtain ⟨h1,h2⟩ := τ2 (i*m) hle hg
    rw [cast_T] at h1 h2
    simp only [pos,ite_eq_right hi']
    exact ⟨h1,h2,fun h0 => (τ1 _ (Nat.mul_ne_zero h0 hm.ne') hle (hg (Nat.mul_ne_zero h0 hm.ne'))).1⟩
  have key := stitch (S := ends l) (F := risk W 1) (pos := pos) (Z := fun j => charge A θ h m K j W) (P := P)
    (.inl rfl) (fun j => charge_nonneg A hθ hh m K j W) (K+1) ?_ (K+1) le_rfl (.inr (.inl rfl))
  · obtain ⟨l',g1,g2⟩ := key
    refine ⟨l',?_,g2⟩
    have e0 : pos 0 = 0 := by simp [pos,τ0]
    have e1 : pos (K+1) = L := by simp [pos]
    rwa [e0,e1] at g1
  intro j i hji hi hj hPi hno
  have hjK : j ≤ K := by omega
  obtain ⟨j1,j2,_⟩ := pos1 j hjK hj
  have hsum (k : ℕ) (hk : k ≤ K) : (Bad A h m j k).indicator (crude h m j (k+1)) W ≤
      ∑ k ∈ Finset.range (K+1), (Bad A h m j k).indicator (crude h m j (k+1)) W :=
    Finset.single_le_sum (f := fun k => (Bad A h m j k).indicator (crude h m j (k+1)) W)
      (fun k _ => indicator_nonneg (fun W _ => crude_nonneg hh m j (k+1) W) W) (Finset.mem_range.mpr (by omega))
  have hblock := mesh_nonneg (W := W) (m := m) hh (j*(m*h))
  by_cases hgood : j < K ∧ i = j+1 ∧ W ∉ Bad A h m j 0
  · obtain ⟨c1,rfl,c3⟩ := hgood
    have c4 (a : ℕ) (ha : a ≤ m) : piece h (j*m+a) W ∈ A := by
      by_contra hc; exact c3 ⟨a,ha,hc⟩
    have c5 (a : ℕ) (ha : a ≤ m) : j*m+a ≤ K*m := by
      calc j*m+a ≤ (j+1)*m := by rw [add_mul]; omega
        _ ≤ K*m := Nat.mul_le_mul_right _ c1
    have c6 (a : ℕ) : ((j*m+a:ℕ):ℝ)*h = j*(m*h)+a*h := by push_cast; ring
    obtain ⟨l',g1,g2⟩ := good_block (W := W) (S := ends l) (a₀ := j*(m*h)) (m := m) (σ := fun a => τ (j*m+a))
      hθ hθ' hh hDh hω hω0 (fun a ha => by
        obtain ⟨h1,h2⟩ := τ2 (j*m+a) (c5 a ha) fun _ => c4 a ha
        have h3 := good_flat (by linarith) (c4 a ha) h1 h2
        rw [c6] at h1 h2 h3
        exact ⟨h1,h2,h3⟩) (fun a ha ha' => (τ1 (j*m+a) (by omega) (c5 a ha') (c4 a ha')).1)
    refine ⟨l',?_,g2.trans ?_⟩
    · have e1 : pos j = τ (j*m+0) := by simp [pos,show j ≠ K+1 by omega]
      have e2 : pos (j+1) = τ (j*m+m) := by simp [pos,show j ≠ K by omega,add_mul]
      rw [e1,e2]; exact g1
    · simp only [charge,ite_eq_left c1]
      have : 0 ≤ ∑ k ∈ Finset.range (K+1), (Bad A h m j k).indicator (crude h m j (k+1)) W :=
        (indicator_nonneg (fun W _ => crude_nonneg hh m j (0+1) W) W).trans (hsum 0 (Nat.zero_le _))
      linarith
  -- one bin
  obtain ⟨k,rfl⟩ : ∃ k, i = j+(k+1) := ⟨i-j-1,by omega⟩
  have hij : (j:ℝ)*(m*h)+m*h ≤ (j+(k+1):ℕ)*(m*h) := by
    push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hT0.le]
  have hpos : pos j+h/2 ≤ pos (j+(k+1)) ∧ pos (j+(k+1)) ≤ (j+(k+1):ℕ)*(m*h)+2*h ∧ pos (j+(k+1)) ∈ ends l := by
    by_cases hc : j+(k+1) = K+1
    · have : pos (j+(k+1)) = L := by simp only [pos,ite_eq_left hc]
      rw [this,hc]
      have : (j:ℝ)*(m*h) ≤ K*(m*h) := by gcongr
      exact ⟨by linarith,by push_cast; linarith,hLS⟩
    · obtain ⟨i1,i2,i3⟩ := pos1 (j+(k+1)) (by omega) hPi
      exact ⟨by linarith,by linarith,i3 (by omega)⟩
  refine ⟨[(pos j,pos (j+(k+1)))],.single (by linarith [hpos.1]) hpos.2.2,?_⟩
  have hcr : risk W 1 (pos j,pos (j+(k+1))) ≤ crude h m j (k+1) W := by
    refine risk_crude (by positivity) hh j1 hpos.1 (hpos.2.1.trans ?_)
    push_cast; nlinarith
  have e : total (risk W 1) [(pos j,pos (j+(k+1)))] = risk W 1 (pos j,pos (j+(k+1))) := by simp [total]
  rw [e]
  refine hcr.trans ?_
  by_cases hjK' : j < K
  · have hB : W ∈ Bad A h m j k := by
      cases k with
      | zero => by_contra hc; exact hgood ⟨hjK',by omega,hc⟩
      | succ k =>
        intro a a1 a2 hc
        exact hno (j+a) (by omega) (by omega) (.inr (.inr ⟨by omega,hc⟩))
    have := hsum k (by omega)
    rw [indicator_of_mem hB] at this
    simp only [charge,ite_eq_left hjK']
    have : 0 ≤ (1+4*θ)*opt (meshRisk W h (j*(m*h))) m+m*θ := by positivity
    linarith
  · have hk : k = 0 := by omega
    subst hk
    simp only [charge,ite_eq_right hjK',zero_add,le_refl]

end OracleCount.DropCuts
