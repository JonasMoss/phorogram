module
public import BestWidth.Forced
public import BestWidth.MidTent
import Mathlib.Tactic

/-! In a block shaped like two outer tents and a middle one, the gains from many small steps in the
least width add up to a fixed amount, although the slope changes a little from step to step. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {v P s t u θ θ' M ε p K : ℝ} {l m : List Bin} {y z : ℝ → ℝ}

/-- The largest energy minus price between s and t. -/
def top (v : ℝ) (y : ℝ → ℝ) (P s t : ℝ) : ℝ :=
  sSup {E | ∃ l, Wide v s t l ∧ total (Local.energy y) l-P*l.length = E}

def move (u : ℝ) (e : Bin) : Bin := (e.1+u,e.2+u)

theorem move_wide (h : Wide v s t l) (u : ℝ) : Wide v (s+u) (t+u) (l.map (move u)) := by
  induction h with
  | nil => exact .nil _
  | cons hab _ ih => exact .cons (by linarith) ih

theorem move_energy (y : ℝ → ℝ) (u : ℝ) (l : List Bin) :
    total (Local.energy y) (l.map (move u)) = total (Local.energy fun x => y (x+u)) l := by
  simp only [total,List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp [Local.energy,move]

theorem unmove (u : ℝ) (l : List Bin) : (l.map (move (-u))).map (move u) = l := by
  rw [List.map_map]
  refine (List.map_congr_left fun e _ => ?_).trans (List.map_id l)
  simp [move]

/-- The path between two peaks, seen from u, is within η of the shape. -/
structure Shaped (y : ℝ → ℝ) (u s t ε η : ℝ) : Prop where
  hε : 0 ≤ ε ∧ ε ≤ 1/64
  left : |s-u-6| ≤ 2*ε
  right : |t-u-30| ≤ 2*ε
  close : ∀ x, s ≤ x → x ≤ t → |y x-shape (x-u)| ≤ η

variable {η : ℝ}

theorem Shaped.bounded (h : Shaped y u s t ε η) (hη : η ≤ 1/2) (x : ℝ) (h1 : s ≤ x) (h2 : x ≤ t) : |y x| ≤ 2 := by
  have h3 := abs_le.mp (h.close x h1 h2)
  have h4 := shape_range (x-u)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Shaped.length (h : Shaped y u s t ε η) : t-s ≤ 25 := by
  have := h.hε
  linarith [(abs_le.mp h.left).1,(abs_le.mp h.right).2]

theorem Shaped.nonneg (h : Shaped y u s t ε η) : 0 ≤ η := by
  have := h.hε
  exact (abs_nonneg _).trans (h.close s le_rfl (by linarith [(abs_le.mp h.left).2,(abs_le.mp h.right).1]))

theorem Shaped.error (h : Shaped y u s t ε η) (hη : η ≤ 1/2) (hv : 1 ≤ v) (hl : Wide v s t l) :
    |total (Local.energy y) l-total (Local.energy fun x => shape (x-u)) l| ≤ 400*η := by
  refine (energy_close h.nonneg hl hv (h.bounded hη) (fun x _ _ => ?_) h.close).trans ?_
  · have := shape_range (x-u); exact abs_le.mpr ⟨by linarith,by linarith⟩
  · nlinarith [h.length,h.nonneg]

theorem Shaped.upper (h : Shaped y u s t ε η) (hη : η ≤ 1/2) (hv : 1 ≤ v) (hv2 : v ≤ 2) (hl : Wide v s t l) :
    total (Local.energy y) l ≤ 3+4*ε+2/v+400*η := by
  have h1 := abs_le.mp (h.error hη hv hl)
  have a := abs_le.mp h.left
  have b := abs_le.mp h.right
  have := h.hε
  have h2 := shape_upper hv hv2 (move_wide hl (-u)) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [move_energy] at h2
  change total (Local.energy fun x => shape (x-u)) l ≤ _ at h2
  linarith

theorem Shaped.lower (h : Shaped y u s t ε η) (hη : η ≤ 1/2) :
    ∃ l, Wide 1 s t l ∧ l.length = 6 ∧ 5-16*ε-400*η ≤ total (Local.energy y) l := by
  have := h.hε
  obtain ⟨l,h1,h2,h3⟩ := shape_lower (s := s-u) (t := t-u) (σ := 2*ε) (by linarith) h.left h.right
  have h4 := move_wide h1 u
  rw [sub_add_cancel,sub_add_cancel] at h4
  refine ⟨_,h4,by rw [List.length_map,h2],?_⟩
  have h5 := abs_le.mp (h.error hη le_rfl h4)
  have e : total (Local.energy fun x => shape (x-u)) (l.map (move u)) = total (Local.energy shape) l := by
    rw [move_energy]; simp only [add_sub_cancel_right]
  rw [e] at h5
  linarith

theorem Shaped.bdd (h : Shaped y u s t ε η) (hη : η ≤ 1/2) (hv : 1 ≤ v) (hv2 : v ≤ 2) (hP : 0 ≤ P) :
    BddAbove {E | ∃ l, Wide v s t l ∧ total (Local.energy y) l-P*l.length = E} := by
  refine ⟨3+4*ε+2/v+400*η,?_⟩
  rintro _ ⟨l,hl,rfl⟩
  have := h.upper hη hv hv2 hl
  have : 0 ≤ P*l.length := by positivity
  linarith

theorem Shaped.nonempty (h : Shaped y u s t ε η) (hv2 : v ≤ 2) (P : ℝ) :
    {E | ∃ l, Wide v s t l ∧ total (Local.energy y) l-P*l.length = E}.Nonempty := by
  have := h.hε
  refine ⟨_,[(s,t)],.cons ?_ (.nil _),rfl⟩
  linarith [(abs_le.mp h.left).2,(abs_le.mp h.right).1]

theorem Shaped.top_upper (h : Shaped y u s t ε η) (hη : η ≤ 1/2) (hv : 1 ≤ v) (hv2 : v ≤ 2) (hP : 0 ≤ P) :
    top v y P s t ≤ 3+4*ε+2/v+400*η := by
  refine csSup_le (h.nonempty hv2 P) ?_
  rintro _ ⟨l,hl,rfl⟩
  have := h.upper hη hv hv2 hl
  have : 0 ≤ P*l.length := by positivity
  linarith

theorem Shaped.top_lower (h : Shaped y u s t ε η) (hη : η ≤ 1/2) (hP : 0 ≤ P) :
    5-16*ε-400*η-6*P ≤ top 1 y P s t := by
  obtain ⟨l,h1,h2,h3⟩ := h.lower hη
  refine le_trans ?_ (le_csSup (h.bdd hη le_rfl one_le_two hP) ⟨l,h1,rfl⟩)
  rw [h2]; push_cast; linarith

/-- A small change of the slope changes the largest energy a little. -/
theorem Shaped.top_drift {κ : ℝ} (h : Shaped y u s t ε η) (h' : Shaped z u s t ε η) (hη : η ≤ 1/2) (hv : 1 ≤ v) (hv2 : v ≤ 2)
    (hP : 0 ≤ P) (hκ : ∀ x, s ≤ x → x ≤ t → |y x-z x| ≤ κ) : top v y P s t ≤ top v z P s t+400*κ := by
  have hst : s ≤ t := by have := h.hε; linarith [(abs_le.mp h.left).2,(abs_le.mp h.right).1]
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ s le_rfl hst)
  refine csSup_le (h.nonempty hv2 P) ?_
  rintro _ ⟨l,hl,rfl⟩
  have h1 := (abs_le.mp (energy_close hκ0 hl hv (h.bounded hη) (h'.bounded hη) hκ)).2
  have h2 := le_csSup (h'.bdd hη hv hv2 hP) ⟨l,hl,rfl⟩
  have h3 : 16*κ*(t-s) ≤ 400*κ := by nlinarith [h.length]
  change _ ≤ top v z P s t at h2
  linarith

theorem recentered_drift (W : Path) (θ θ' u K : ℝ) (hM : 0 < M) {x : ℝ} (h1 : u ≤ x) (h2 : x ≤ u+36) :
    |recentered W θ M u K x-recentered W θ' M u K x| ≤ 648*|θ-θ'|/M := by
  have e : recentered W θ M u K x-recentered W θ' M u K x = (θ-θ')/(2*M)*(x-u)^2 := by unfold recentered; ring
  have h3 : (x-u)^2 ≤ 1296 := by nlinarith
  rw [e,abs_mul,abs_of_nonneg (sq_nonneg (x-u)),abs_div,abs_of_pos (by positivity : 0 < 2*M),div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) hM]
  have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (θ-θ'))
  nlinarith [mul_le_mul_of_nonneg_right h4 hM.le]

/-- **The gains telescope.** The widths rise from 1 to v n and the slopes fall. -/
theorem telescope {v θ : ℕ → ℝ} {n : ℕ} (W : Path) (hM : 0 < M) (hP : 0 ≤ P)
    (hv : ∀ k ≤ n, 1 ≤ v k ∧ v k ≤ 2) (h0 : v 0 = 1) (hθ : ∀ k < n, θ (k+1) ≤ θ k)
    (hs : u ≤ s) (ht : t ≤ u+36) (hη : η ≤ 1/2)
    (h : ∀ k ≤ n, Shaped (recentered W (θ k) M u K) u s t ε η) :
    2-2/v n-20*ε-800*η-6*P-259200*(θ 0-θ n)/M ≤
      ∑ k ∈ Finset.range n, (top (v k) (recentered W (θ k) M u K) P s t-top (v (k+1)) (recentered W (θ k) M u K) P s t) := by
  have key : ∀ j ≤ n, top (v 0) (recentered W (θ 0) M u K) P s t-top (v j) (recentered W (θ j) M u K) P s t-259200*(θ 0-θ j)/M ≤
      ∑ k ∈ Finset.range j, (top (v k) (recentered W (θ k) M u K) P s t-top (v (k+1)) (recentered W (θ k) M u K) P s t) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := (h j (by omega)).top_drift (h (j+1) hj) hη (hv _ hj).1 (hv _ hj).2 hP (κ := 648*(θ j-θ (j+1))/M)
        fun x g1 g2 => by
          have := recentered_drift W (θ j) (θ (j+1)) u K hM (hs.trans g1) (g2.trans ht)
          rwa [abs_of_nonneg (sub_nonneg.mpr (hθ j (by omega)))] at this
      rw [Finset.sum_range_succ]
      have e : 259200*(θ 0-θ (j+1))/M = 259200*(θ 0-θ j)/M+400*(648*(θ j-θ (j+1))/M) := by ring
      rw [e]; linarith
  have h1 := key n le_rfl
  have h2 := (h 0 (by omega)).top_lower hη hP
  have h3 := (h n le_rfl).top_upper hη (hv n le_rfl).1 (hv n le_rfl).2 hP
  rw [h0] at h1
  linarith

end OracleCount.BestWidth
