module

public import Intrinsic.Cuts
public import Intrinsic.ScaleLimits
import Mathlib.Tactic

/-! Deterministic dyadic supersets of the data-dependent mandatory cuts. -/

open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Cuts
open GeneralPilot Budget SharpRisk SharpCount AlmostSure OracleCount.Intrinsic.Dyadic

def points (j : ℕ) : Finset ℝ :=
  (Finset.range (2^j)).image fun i : ℕ => (i:ℝ) / 2^j

theorem points_card (j : ℕ) : (points j).card ≤ 2^j :=
  Finset.card_image_le.trans (Finset.card_range _).le

theorem points_nested {i j : ℕ} (h : i ≤ j) : points i ⊆ points j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr ⟨a * 2^k,Finset.mem_range.mpr ?_,?_⟩
  · rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp ha) (by positivity)
  · push_cast
    rw [pow_add]
    field_simp

def OnGrid (n : ℕ) (D : Bins) :=
  ∀ e ∈ D, (e.1 ∈ points (level n + extra n) ∨ e.1 = 1) ∧
    (e.2 ∈ points (level n + extra n) ∨ e.2 = 1)

theorem OnGrid.enlarge {n j : ℕ} {D : Bins} (hd : OnGrid n D) (hj : j ≤ level n) :
    OnGrid n (enlarged D (points j)) := by
  intro e he
  rcases Finset.mem_union.mp he with h | h
  · exact hd e h
  obtain ⟨x,hx,hf⟩ := Finset.mem_biUnion.mp h
  have hpx := points_nested (hj.trans (Nat.le_add_right _ (extra n))) hx
  obtain ⟨b,hb,he⟩ := Finset.mem_biUnion.mp hf
  have hh := hd b (Finset.mem_filter.mp hb).1
  rcases Finset.mem_insert.mp he with rfl | h
  · exact ⟨hh.1,Or.inl hpx⟩
  · rw [Finset.mem_singleton.mp h]
    exact ⟨Or.inl hpx,hh.2⟩

theorem spaced {D : Bins} {j : ℕ} (hw : ∀ e ∈ D, (e.2-e.1)*2^j ≤ (1:ℝ)) :
    Sparse D (points j) := by
  intro e he x hx y hy h1 h2 h3 h4
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
  have hp : 0 < (2:ℝ)^j := by positivity
  rw [lt_div_iff₀ hp] at h1 h3
  rw [div_lt_iff₀ hp] at h2 h4
  have hab : (a:ℝ) < b+1 := by linarith [hw e he]
  have hba : (b:ℝ) < a+1 := by linarith [hw e he]
  norm_cast at hab hba
  rw [show a = b by omega]

abbrev Selector := ∀ n, (Fin n → ℝ) → Scale n

def mandatoryMenu (s : Selector) : Menu := fun n X B =>
  OnGrid n B ∧ Pinned (points (depth (s n X))) B

/-- Before imposing pins, the block construction uses a deterministic
pool of short bins with bounded local complexity for each fixed mesh. -/
def Rounded (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ q : ℕ, 0 < q → ∀ ε : ℝ, 0 < ε →
    ∃ (D : ℕ → Bins) (m : ℕ) (L : ℝ), 0 < L ∧
      (∀ᶠ n : ℕ in atTop, OnGrid n (D n) ∧
        (∀ e ∈ D n, 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1 ∧
          (e.2-e.1)*(n:ℝ)^(1/3:ℝ) ≤ L) ∧
        ∀ x, (crossing (D n) x).card ≤ m) ∧
      WHP f fun n X => ∃ B, FreePartition B ∧ B ⊆ D n ∧
        n * histLoss f X B + t * B.card ≤ meshCost f t q n X + ε * (n:ℝ)^(1/3:ℝ)

def Few (f : ℝ → ℝ) (s : Selector) : Prop :=
  ∀ c : ℝ, 0 < c → WHP f fun n X => dim (s n X) ≤ c*(n:ℝ)^(1/3:ℝ)

def cover (c : ℝ) (n : ℕ) := min (level n) (Nat.log 2 ⌊c*(n:ℝ)^(1/3:ℝ)⌋₊)

theorem covered {c : ℝ} {n : ℕ} {i : Scale n}
    (hi : dim i ≤ c*(n:ℝ)^(1/3:ℝ)) : depth i ≤ cover c n := by
  refine le_min (Intrinsic.Dyadic.depth_le i) (Nat.le_log_of_pow_le (by decide) (Nat.le_floor ?_))
  push_cast
  exact hi

theorem cover_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^cover c n ≤ c*(n:ℝ)^(1/3:ℝ) := by
  filter_upwards [Budget.cube_tendsto.eventually_ge_atTop (1/c)] with n hn
  rw [div_le_iff₀ hc,mul_comm] at hn
  have hp := (Nat.floor_pos.mpr hn).ne'
  have h := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (min_le_right (level n) (Nat.log 2 _))).trans (Nat.pow_log_le_self 2 hp)
  exact (show (2:ℝ)^cover c n ≤ (⌊c*(n:ℝ)^(1/3:ℝ)⌋₊:ℝ) by exact_mod_cast h).trans
    (Nat.floor_le (by positivity))

/-- For each tolerance and failure probability, preselect a deterministic
dyadic level. On one event every candidate path can be repaired. -/
theorem cheap {f : ℝ → ℝ} (h : H1Density f) {D : ℕ → Bins} {m : ℕ} {L t ε δ : ℝ}
    (hL : 0 < L) (ht : 0 < t) (he : 0 < ε) (hd : 0 < δ)
    (hp : ∀ᶠ n : ℕ in atTop, OnGrid n (D n) ∧
        (∀ e ∈ D n, 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1 ∧
          (e.2-e.1)*(n:ℝ)^(1/3:ℝ) ≤ L) ∧
        ∀ x, (crossing (D n) x).card ≤ m) :
    ∃ c : ℝ, 0 < c ∧ Mostly f δ fun n X =>
      ∀ B, FreePartition B → B ⊆ D n → ∃ P, FreePartition P ∧ OnGrid n P ∧
        Pinned (points (cover c n)) P ∧
        n * histLoss f X P + t * P.card ≤
          n * histLoss f X B + t * B.card + ε*(n:ℝ)^(1/3:ℝ) := by
  let g := (Set.Ioc (0:ℝ) 1).indicator (deriv f)
  let M := t + ((m*2:ℕ):ℝ) * bound g
  have hM : 0 < M := by have := bound_pos g; unfold M; positivity
  let c := min (1/L) (δ*ε/M)
  have hc : 0 < c := by unfold c; positivity
  have hcl : L*c ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hL]
    exact min_le_left _ _
  have hcm : c*M ≤ δ*ε := (le_div_iff₀ hM).mp (min_le_right _ _)
  refine ⟨c,hc,Mostly.of_bad ?_⟩
  filter_upwards [hp,cover_small hc,eventually_gt_atTop 0] with n hn hj hn'
  obtain ⟨hgrid,hb,hm⟩ := hn
  let j := cover c n
  let T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by unfold T; positivity
  have hs : Sparse (D n) (points j) := by
    apply spaced
    intro e he'
    obtain ⟨_,hl,_,hw⟩ := hb e he'
    calc
      _ ≤ (e.2-e.1)*(c*T) := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hl.le)
      _ = (e.2-e.1)*T*c := by ring
      _ ≤ 1 := (mul_le_mul_of_nonneg_right hw hc.le).trans hcl
  have p := sparse_plan (fun e he' => ⟨(hb e he').1,(hb e he').2.2.1⟩) hs
  obtain ⟨hi,hi'⟩ := p.mean h.dens hn' t (m := m*2) fun x _ =>
    (fragments_card _ _).trans (Nat.mul_le_mul_right _ (hm x))
  have hmean : (∫ X, charge (ext f) t (points j) (fragments (D n)) X
      ∂iidLaw (densLaw (ext f)) n) ≤ δ*ε*T := by
    refine hi'.trans ?_
    have hcard : ((points j).card:ℝ) ≤ c*T :=
      (show ((points j).card:ℝ) ≤ 2^j by exact_mod_cast points_card j).trans hj
    exact (mul_le_mul_of_nonneg_right hcard hM.le).trans
      (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hcm hT.le)
  have hn0 (X : Fin n → ℝ) : 0 ≤ charge (ext f) t (points j) (fragments (D n)) X :=
    Finset.sum_nonneg fun _ hx => p.fee_nonneg ht.le X hx
  have hm' := markov_scale (ae_of_all _ hn0) hi hmean hT he
  rw [mul_div_cancel_right₀ _ he.ne'] at hm'
  have := h.dens.prob
  rw [sampleLaw,← h.law_ext]
  refine (measureReal_mono ?_).trans hm'
  intro X hx
  by_contra hbig
  have hfee : charge (ext f) t (points j) (fragments (D n)) X ≤ ε*T := (not_le.mp hbig).le
  apply hx
  intro B hB hD
  obtain ⟨P,hP,hsub,hpin,hcost⟩ := p.insert_all h.dens.cont hn' ht.le X hB
    (Finset.Subset.trans hD (Finset.subset_union_left))
  rw [histLoss_ext,histLoss_ext] at hcost
  exact ⟨P,hP,fun e he' => hgrid.enlarge (min_le_left _ _) e (hsub he'),
    hpin,hcost.trans (add_le_add le_rfl hfee)⟩

theorem Rounded.repairs {f : ℝ → ℝ} {s : Selector}
    (hr : Rounded f) (h : H1Density f) (hs : Few f s) :
    Repairs f (mandatoryMenu s) := by
  intro t ht q hq ε he δ hd
  obtain ⟨D,m,L,hL,hp,hw⟩ := hr t ht q hq (ε/2) (half_pos he)
  have hd' : 0 < δ/3 := by positivity
  obtain ⟨c,hc,hgood⟩ := cheap h hL ht (half_pos he) hd' hp
  refine ((hgood.and ((hs c hc).mostly hd')).and (hw.mostly hd')).transfer (by linarith) ?_
  filter_upwards with n X hx
  obtain ⟨⟨hcut,hsmall⟩,B,hB,hD,hcost⟩ := hx
  obtain ⟨P,hP,hgrid,hpin,hfee⟩ := hcut B hB hD
  exact ⟨P,hP,⟨hgrid,fun x hx => hpin x (points_nested (covered hsmall) hx)⟩,by linarith⟩

end OracleCount.Intrinsic.Cuts
