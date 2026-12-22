module

public import Count.Knots
public import Count.UniformTime

/-! Competitors on all sufficiently fine regular grids. Each bin is
contained in a fixed window in probability time, chosen before the grid. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount

theorem PartitionOn.occupied_grid_le {G n : ℕ} {B : Bins}
    (h : PartitionOn (OnGrid G) B) (X : Fin n → ℝ) : occupied X B ≤ G := by
  let A := (Finset.range G).image fun j : ℕ => (j:ℝ)/G
  have hm : MapsTo Prod.fst (↑B : Set (ℝ × ℝ)) A := by
    intro e he
    obtain ⟨⟨j,_,hj⟩,k,hk,hk'⟩ := h.knots _ he
    have hlt : j < k := by
      by_contra! hle
      have hh := (h.proper e he).2.1
      rw [hj,hk'] at hh
      exact hh.not_ge (div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity))
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (hlt.trans_le hk), hj.symm⟩
  have hi : InjOn Prod.fst (↑B : Set (ℝ × ℝ)) := by
    intro e he f hf hleft
    rcases h.sep _ he _ hf with h' | h' | h'
    · exact h'
    · exact ((h.proper _ he).2.1.not_ge (h'.trans_eq hleft.symm)).elim
    · exact ((h.proper _ hf).2.1.not_ge (h'.trans_eq hleft)).elim
  exact (Finset.card_filter_le _ _).trans ((Finset.card_le_card_of_injOn _ hm hi).trans
    (Finset.card_image_le.trans_eq (Finset.card_range G)))

private theorem consecutive_partition {m G : ℕ} {x : ℕ → ℝ}
    (h : StrictMono x) (h₀ : x 0 = 0) (h₁ : x m = 1)
    (hg : ∀ i ≤ m, OnGrid G (x i)) :
    PartitionOn (OnGrid G) (Finset.univ.image fun i : Fin m => (x i, x (i.val+1))) := by
  have hp (i : Fin m) : 0 ≤ x i ∧ x i < x (i.val+1) ∧ x (i.val+1) ≤ 1 :=
    ⟨h₀.symm.trans_le (h.monotone (Nat.zero_le _)), h (Nat.lt_succ_self _),
      (h.monotone i.isLt).trans_eq h₁⟩
  constructor
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact hp i
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨hg i i.isLt.le, hg _ i.isLt⟩
  · intro e he f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    rcases lt_trichotomy i j with h' | h' | h'
    · exact Or.inr (Or.inl (h.monotone h'))
    · exact Or.inl (by rw [h'])
    · exact Or.inr (Or.inr (h.monotone h'))
  · intro t ht
    have hm := ht.2.trans_eq h₁.symm
    have ex : ∃ i, t < x i := ⟨m, hm⟩
    have hmin := Nat.find_spec ex
    have hle := Nat.find_min' ex hm
    have hpos : 0 < Nat.find ex := h.lt_iff_lt.mp (h₀.trans_le ht.1 |>.trans_lt hmin)
    let i : Fin m := ⟨Nat.find ex - 1, by omega⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i),
      le_of_not_gt (Nat.find_min ex (show i.val < Nat.find ex from Nat.sub_lt hpos Nat.one_pos)), ?_⟩
    change t < x (Nat.find ex - 1 + 1)
    rwa [Nat.sub_add_cancel hpos]

private theorem snapped_knots {m G : ℕ} {T : ℝ} (hT : 0 < T) (hm : T ≤ (m:ℝ))
    (hm' : (m:ℝ) ≤ 2*T) (hG : 4*T ≤ (G:ℝ)) :
    ∃ x : ℕ → ℝ, StrictMono x ∧ x 0 = 0 ∧ x m = 1 ∧ (∀ i ≤ m, OnGrid G (x i)) ∧
      ∀ i : ℕ, (i:ℝ)/m - 1/(4*T) ≤ x i ∧ x i ≤ (i:ℝ)/m ∧
        1/4 ≤ T * (x (i+1) - x i) ∧ T * (x (i+1) - x i) ≤ 2 := by
  let y (i : ℕ) := (i:ℝ)/m
  let x (i : ℕ) := (⌊y i * G⌋₊:ℝ)/G
  have hm₀ := hT.trans_le hm
  have hG₀ : 0 < (G:ℝ) := by linarith
  have hxy (i : ℕ) : y i - 1/(4*T) ≤ x i ∧ x i ≤ y i := by
    have h₀ : 0 ≤ y i := by unfold y; positivity
    constructor
    · have hlt := Nat.lt_floor_add_one (y i * G)
      have h₁ : y i - 1/G ≤ x i := by
        apply (le_div_iff₀ hG₀).mpr
        rw [sub_mul, div_mul_cancel₀ _ hG₀.ne']
        linarith
      exact (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hG) _).trans h₁
    · exact (div_le_iff₀ hG₀).mpr (Nat.floor_le (by positivity))
  have hw (i : ℕ) : 1/4 ≤ T * (x (i+1) - x i) ∧ T * (x (i+1) - x i) ≤ 2 := by
    have hy : y (i+1) - y i = 1/m := by simp [y,add_div]
    have ha := one_div_le_one_div_of_le hm₀ hm'
    have hb := one_div_le_one_div_of_le hT hm
    have hc : 1/(4*T) ≤ x (i+1) - x i ∧ x (i+1) - x i ≤ 2/T := by
      rw [show 1/(2*T) = 2*(1/(4*T)) by field_simp; norm_num] at ha
      rw [show 1/T = 4*(1/(4*T)) by field_simp] at hb
      rw [show 2/T = 8*(1/(4*T)) by field_simp; norm_num]
      constructor <;> linarith [hxy i, hxy (i+1)]
    rw [← div_le_iff₀' hT, ← le_div_iff₀' hT, show 1 / 4 / T = 1 / (4*T) by ring]
    exact hc
  have hmono : StrictMono x := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact sub_pos.mp (pos_of_mul_pos_right (by linarith [(hw i).1]) hT.le)
  have hx : x m = 1 := by simp [x, y, div_self hm₀.ne', div_self hG₀.ne']
  refine ⟨x, hmono, by simp [x,y], hx, ?_, fun i => ⟨(hxy i).1, (hxy i).2, hw i⟩⟩
  intro i hi
  have hle := (div_le_one hG₀).mp (show x i ≤ 1 from (hmono.monotone hi).trans_eq hx)
  exact ⟨⌊y i * G⌋₊, by exact_mod_cast hle, rfl⟩

private theorem cdf_snap_bound {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) :
    cdf y - cdf x ≤ 3 / 2 * (y - x) := by
  unfold cdf
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2 - x - y by linarith)]

/-- The same probability windows work for every admissible grid. -/
theorem snap_windows {T : ℝ} (hT : 16 ≤ T) :
    ∃ (m : ℕ) (a : Fin m → ℝ), (m:ℝ) ≤ 2*T ∧
      (∀ i, 0 ≤ a i ∧ a i + 4/T ≤ 1) ∧
      ∀ G : ℕ, 4*T ≤ (G:ℝ) → ∃ (B : Bins) (e : Fin m → ℝ × ℝ),
        PartitionOn (OnGrid G) B ∧ B = Finset.univ.image e ∧ Function.Injective e ∧
        ∀ i, 1/4 ≤ T*((e i).2-(e i).1) ∧ T*((e i).2-(e i).1) ≤ 2 ∧
          a i ≤ cdf (e i).1 ∧ cdf (e i).2 ≤ a i + 4/T := by
  let m := ⌈T⌉₊
  have hT₀ : 0 < T := by linarith
  have hm : T ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 2*T := (Nat.ceil_lt_add_one hT₀.le).le.trans (by linarith)
  have hm₀ := hT₀.trans_le hm
  let y (i : ℕ) := (i:ℝ)/m
  let a (i : Fin m) := min (max 0 (cdf (y i) - 1/T)) (1-4/T)
  refine ⟨m, a, hm', ?_, ?_⟩
  · intro i
    have h : 4/T ≤ 1 := (div_le_one hT₀).mpr (by linarith)
    exact ⟨le_min (le_max_left _ _) (sub_nonneg.mpr h),
      le_sub_iff_add_le.mp (min_le_right _ _)⟩
  intro G hG
  obtain ⟨x,hx,h₀,h₁,hg,hw⟩ := snapped_knots hT₀ hm hm' hG
  refine ⟨_, _, consecutive_partition hx h₀ h₁ hg, rfl, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hx.injective (congrArg Prod.fst hij))
  intro i
  obtain ⟨hl,hr,hw₁,hw₂⟩ := hw i
  refine ⟨hw₁,hw₂,?_,?_⟩
  · have hx₀ : 0 ≤ x i := h₀.symm.trans_le (hx.monotone (Nat.zero_le _))
    have hy : y i ≤ 1 := (div_le_one hm₀).mpr (by exact_mod_cast i.isLt.le)
    refine le_trans (min_le_left _ _) (max_le ?_ ?_)
    · unfold cdf
      change 0 ≤ (x i + x i ^ 2) / 2
      positivity
    · change cdf (y i) - 1/T ≤ cdf (x i)
      change y i - 1/(4*T) ≤ x i at hl
      rw [show 1/T = 4*(1/(4*T)) by field_simp]
      linarith [cdf_snap_bound hr hy, show 0 < 1/(4*T) by positivity]
  · have hy : y (i.val+1) ≤ 1 := (div_le_one hm₀).mpr (by exact_mod_cast i.isLt)
    have hdiff : y (i.val+1) - y i = 1/m := by simp [y,add_div]
    have hym : y i ≤ y (i.val+1) := sub_nonneg.mp (hdiff.symm ▸ (by positivity : 0 ≤ 1/(m:ℝ)))
    have hxy : x (i.val+1) ≤ y (i.val+1) := (hw _).2.1
    have hx₀ : 0 ≤ x (i.val+1) := h₀.symm.trans_le (hx.monotone (Nat.zero_le _))
    have hc := strictMonoOn_cdf.monotoneOn ⟨hx₀, hxy.trans hy⟩ ⟨hx₀.trans hxy, hy⟩ hxy
    change cdf (x (i.val+1)) ≤ a i + 4/T
    rw [← sub_le_iff_le_add]
    apply le_min
    · apply le_trans _ (le_max_right _ _)
      have hbd := cdf_snap_bound hym hy
      rw [hdiff] at hbd
      rw [show 4/T = 4*(1/T) by ring]
      linarith [one_div_le_one_div_of_le hT₀ hm, show 0 < 1/T by positivity]
    · have h1 : cdf 1 = 1 := by norm_num [cdf]
      exact sub_le_sub ((strictMonoOn_cdf.monotoneOn ⟨hx₀,hxy.trans hy⟩
        ⟨zero_le_one,le_rfl⟩ (hxy.trans hy)).trans_eq h1) le_rfl

end OracleCount
