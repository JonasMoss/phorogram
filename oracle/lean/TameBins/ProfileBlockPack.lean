module

public import TameBins.ProfileBlockTools
import Mathlib.Tactic

/-!
# Knots after isolated points: the finite problem and bins on the line

`S` is the inverse of the scale `V`, and `S (x 0) < ... < S (x N)` are observations. A packing of
the finite problem can be made by bins on the line up to a small error (`Match.run_bins`,
`Match.tendsto_bins`). Conversely the bins of a fit between two isolated observations, with a new
last bin, are a packing (`Match.exists_pack`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Blk
open OracleCount (Bins)
open TameBins.Sparse.Det

variable {n : ℕ} {X : Fin n → ℝ} {V S : ℝ → ℝ} {F : Bins} {p x : ℕ → ℝ} {N K K' c : ℕ}
  {a s t l r R η : ℝ} {Q : List (ℕ × ℝ × ℝ)}

/-- The points `p 0, ..., p N` are the observations from `p 0` up to `R`. -/
structure Pts (X : Fin n → ℝ) (p : ℕ → ℝ) (N : ℕ) (R : ℝ) : Prop where
  strict : StrictMonoOn p (Iic N)
  real : ∀ j ≤ N, ∃ i, X i = p j
  all : ∀ i, p 0 ≤ X i → X i < R → ∃ j ≤ N, X i = p j
  last : p N < R

/-- The points to the left of `t` are the first ones up to number `K`. -/
def Cut (p : ℕ → ℝ) (N K : ℕ) (t : ℝ) : Prop := ∀ j ≤ N, p j < t ↔ j ≤ K

theorem exists_cut (hp : StrictMonoOn p (Iic N)) (h0 : p 0 < t) (hN : t ≤ p N) :
    ∃ K < N, Cut p N K t := by
  classical
  have h1 : ∃ j, t ≤ p j := ⟨N, hN⟩
  have h2 := Nat.find_spec h1
  have h3 : Nat.find h1 ≤ N := Nat.find_min' h1 hN
  have h4 : Nat.find h1 ≠ 0 := fun h => by rw [h] at h2; exact h0.not_ge h2
  refine ⟨Nat.find h1 - 1, by omega, fun j hj => ⟨fun h5 => ?_, fun h5 => ?_⟩⟩
  · by_contra h6
    exact h5.not_ge (h2.trans (hp.monotoneOn (mem_Iic.2 h3) (mem_Iic.2 hj) (by omega)))
  · exact not_le.1 (Nat.find_min h1 (by omega))

/-- The number of observations between two cuts. -/
theorem Pts.obs_cut (h : Pts X p N R) (hX : Function.Injective X) (h1 : Cut p N K s)
    (h2 : Cut p N K' t) (hN : K' ≤ N) (ht : t ≤ R) : obs X s t = K' - K := by
  classical
  have : Nonempty (Fin n) := ⟨(h.real 0 (Nat.zero_le _)).choose⟩
  choose! g hg using h.real
  have h3 : (Finset.univ.filter fun i => X i ∈ Ico s t) = (Finset.Ioc K K').image g := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Ioc]
    constructor
    · intro hi
      have h0 := (h1 0 (Nat.zero_le _)).2 (Nat.zero_le _)
      obtain ⟨j, hj, hij⟩ := h.all i (h0.le.trans hi.1) (hi.2.trans_le ht)
      refine ⟨j, ⟨not_le.1 fun h4 => ?_, (h2 j hj).1 (hij ▸ hi.2)⟩, hX ((hg j hj).trans hij.symm)⟩
      exact ((h1 j hj).2 h4).not_ge (hij ▸ hi.1)
    · rintro ⟨j, ⟨h4, h5⟩, rfl⟩
      rw [hg j (h5.trans hN)]
      exact ⟨not_lt.1 fun h6 => h4.not_ge ((h1 j (h5.trans hN)).1 h6), (h2 j (h5.trans hN)).2 h5⟩
  rw [obs, h3, Finset.card_image_of_injOn, Nat.card_Ioc]
  intro j hj k hk hjk
  have hj' := (Finset.mem_Ioc.1 (Finset.mem_coe.1 hj)).2.trans hN
  have hk' := (Finset.mem_Ioc.1 (Finset.mem_coe.1 hk)).2.trans hN
  have h4 : p j = p k := by rw [← hg j hj', ← hg k hk', hjk]
  exact h.strict.injOn (mem_Iic.2 hj') (mem_Iic.2 hk') h4

/-- `S` is the inverse of `V` between the observations `S (x 0)` and `S (x N)`. -/
structure Match (V : ℝ → ℝ) (X : Fin n → ℝ) (S : ℝ → ℝ) (x : ℕ → ℝ) (N : ℕ) (R : ℝ) : Prop where
  pts : Pts X (fun j => S (x j)) N R
  strict : StrictMonoOn x (Iic N)
  mono : StrictMonoOn S (Icc (x 0) (x N))
  right : ∀ t ∈ Icc (x 0) (x N), V (S t) = t
  left : ∀ a ∈ Icc (S (x 0)) (S (x N)), S (V a) = a
  cont : Continuous V
  vmono : Monotone V
  inj : Function.Injective X

theorem pack_le (h : Pack x N s K t Q) : t ≤ s := by
  induction Q generalizing K t with
  | nil => exact h.2
  | cons e Q ih =>
    obtain ⟨c, l, r⟩ := e
    obtain ⟨-, -, h1, h2, -, -, -, h3⟩ := h
    exact (h1.trans h2.le).trans (ih h3)

theorem pack_mono (hst : s ≤ t) (h : Pack x N a K t Q) : Pack x N a K s Q := by
  cases Q with
  | nil => exact ⟨h.1, hst.trans h.2⟩
  | cons e Q =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, h2, hst.trans h3, h4⟩

/-- The place of the end `t` of a bin. It is moved a little if the point number `K` is there. -/
def bump (S : ℝ → ℝ) (x : ℕ → ℝ) (η : ℝ) (K : ℕ) (t : ℝ) : ℝ := max (S t) (S (x K) + η)

/-- The bins on the line that belong to a packing. -/
def bins (S : ℝ → ℝ) (x : ℕ → ℝ) (η : ℝ) : ℕ → List (ℕ × ℝ × ℝ) → List (ℝ × ℝ)
  | _, [] => []
  | K, (c, l, r) :: Q => (bump S x η K l, bump S x η (K + c) r) :: bins S x η (K + c) Q

/-- `η` is smaller than all gaps between the points. -/
def Small (S : ℝ → ℝ) (x : ℕ → ℝ) (N : ℕ) (R η : ℝ) : Prop :=
  0 < η ∧ S (x N) + η ≤ R ∧ ∀ K ∈ Finset.range N, S (x K) + η ≤ S (x (K + 1))

/-- The end `t` can follow the point number `K`. -/
def Fits (x : ℕ → ℝ) (N K : ℕ) (t : ℝ) : Prop :=
  K ≤ N ∧ x K ≤ t ∧ t ≤ x N ∧ (K < N → t ≤ x (K + 1))

namespace Match

variable (h : Match V X S x N R)
include h

theorem mem (hK : K ≤ N) : x K ∈ Icc (x 0) (x N) :=
  ⟨h.strict.monotoneOn (mem_Iic.2 (Nat.zero_le _)) (mem_Iic.2 hK) (Nat.zero_le _),
    h.strict.monotoneOn (mem_Iic.2 hK) (mem_Iic.2 le_rfl) hK⟩

theorem fmem (hf : Fits x N K t) :
    t ∈ Icc (x 0) (x N) := ⟨(h.mem hf.1).1.trans hf.2.1, hf.2.2.1⟩

theorem ev_small : ∀ᶠ η in 𝓝[>] (0 : ℝ), Small S x N R η := by
  have h1 : ∀ a b : ℝ, a < b → ∀ᶠ η in 𝓝[>] (0 : ℝ), a + η ≤ b := fun a b hab => by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hab)] with η hη
    linarith [hη.2]
  refine Filter.Eventually.and self_mem_nhdsWithin ((h1 _ _ h.pts.last).and ?_)
  refine (Filter.eventually_all_finset _).2 fun K hK => h1 _ _ ?_
  have := Finset.mem_range.1 hK
  exact h.pts.strict (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega)

theorem bump_cut (hη : Small S x N R η) (hf : Fits x N K t) :
    Cut (fun j => S (x j)) N K (bump S x η K t) := by
  intro j hj
  obtain ⟨h1, h2, h3, h4⟩ := hf
  constructor
  · intro h5
    by_contra! h6
    refine h5.not_ge (max_le ?_ ((hη.2.2 K (Finset.mem_range.2 (by omega))).trans ?_))
    · exact h.mono.monotoneOn (h.fmem ⟨h1, h2, h3, h4⟩) (h.mem hj) ((h4 (by omega)).trans
        (h.strict.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 hj) (by omega)))
    · exact h.pts.strict.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 hj) (by omega)
  · intro h5
    have h6 : S (x j) ≤ S (x K) := h.pts.strict.monotoneOn (mem_Iic.2 hj) (mem_Iic.2 h1) h5
    exact lt_max_of_lt_right (by linarith [hη.1])

theorem bump_le (hη : Small S x N R η) (hf : Fits x N K t) : bump S x η K t ≤ R := by
  refine (max_le ?_ ?_).trans hη.2.1
  · linarith [hη.1, h.mono.monotoneOn (h.fmem hf) (h.mem le_rfl) hf.2.2.1]
  · linarith [h.mono.monotoneOn (h.mem hf.1) (h.mem le_rfl) (h.mem hf.1).2]

theorem fits (hK : x K ≤ t) (hP : Pack x N (x N) K t ((c, l, r) :: Q)) :
    Fits x N K l ∧ Fits x N (K + c) r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hP
  exact ⟨⟨by omega, hK.trans h3, h5.trans (h.mem (by omega)).2, fun _ => h5⟩,
    h2, h6, pack_le h8, h7⟩

/-- The bins of a packing cover what they should. -/
theorem run_bins (hη : Small S x N R η) (hf : Fits x N K t) (hP : Pack x N (x N) K t Q) :
    Run X R (bump S x η K t) (bins S x η K Q) := by
  induction Q generalizing K t with
  | nil =>
    refine ⟨h.bump_le hη hf, fun i hi => ?_⟩
    have h1 := h.bump_cut hη hf
    have h0 := (h1 0 (Nat.zero_le _)).2 (Nat.zero_le _)
    obtain ⟨j, hj, hij⟩ := h.pts.all i (h0.le.trans hi.1) hi.2
    exact ((h1 j hj).2 (by rw [hP.1]; exact hj)).not_ge (hi.1.trans hij.le)
  | cons e Q ih =>
    obtain ⟨c, l, r⟩ := e
    obtain ⟨f1, f2⟩ := h.fits hf.2.1 hP
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hP
    have c0 := h.bump_cut hη hf
    have c1 := h.bump_cut hη f1
    have c2 := h.bump_cut hη f2
    refine ⟨max_le_max (h.mono.monotoneOn (h.fmem hf) (h.fmem f1) h3) le_rfl, ?_, fun i hi => ?_,
      ih f2 h8⟩
    · have h9 : ¬S (x (K + 1)) < bump S x η K l := fun h => by have := (c1 _ (by omega)).1 h; omega
      exact (not_lt.1 h9).trans_lt ((c2 (K + 1) (by omega)).2 (by omega))
    · have h0 := (c0 0 (Nat.zero_le _)).2 (Nat.zero_le _)
      obtain ⟨j, hj, hij⟩ := h.pts.all i (h0.le.trans hi.1) (hi.2.trans_le (h.bump_le hη f1))
      exact ((c0 j hj).2 ((c1 j hj).1 (hij.symm.le.trans_lt hi.2))).not_ge (hi.1.trans hij.le)

theorem tendsto_bump (hf : Fits x N K t) :
    Tendsto (fun η => bump S x η K t) (𝓝[>] 0) (𝓝 (S t)) := by
  have h1 : Tendsto (fun η => bump S x η K t) (𝓝 0) (𝓝 (bump S x 0 K t)) := by
    have : Continuous fun η => bump S x η K t := by unfold bump; fun_prop
    exact this.tendsto 0
  have h2 : bump S x 0 K t = S t := by
    rw [bump, add_zero]
    exact max_eq_left (h.mono.monotoneOn (h.mem hf.1) (h.fmem hf) hf.2.1)
  rw [h2] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- The bins of a packing have about the right cost. -/
theorem tendsto_bins (hf : Fits x N K t) (hP : Pack x N (x N) K t Q) :
    Tendsto (fun η => ((bins S x η K Q).map fun e => cost V X e.1 e.2).sum) (𝓝[>] 0)
      (𝓝 (packCost S Q)) := by
  induction Q generalizing K t with
  | nil => simp [bins, packCost]
  | cons e Q ih =>
    obtain ⟨c, l, r⟩ := e
    obtain ⟨f1, f2⟩ := h.fits hf.2.1 hP
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hP
    have h9 : S l < S r := h.mono (h.fmem f1) (h.fmem f2) h4
    have t1 := h.tendsto_bump f1
    have t2 := h.tendsto_bump f2
    have t3 : Tendsto (fun η => (c : ℝ) * (c - 2 * (V (bump S x η (K + c) r) - V
      (bump S x η K l))) /
        (bump S x η (K + c) r - bump S x η K l)) (𝓝[>] 0)
        (𝓝 (c * (c - 2 * (V (S r) - V (S l))) / (S r - S l))) := by
      refine Tendsto.div ?_ (t2.sub t1) (sub_pos.2 h9).ne'
      exact ((((h.cont.tendsto _).comp t2).sub ((h.cont.tendsto _).comp t1)).const_mul 2
        |>.const_sub _).const_mul _
    rw [h.right _ (h.fmem f1), h.right _ (h.fmem f2)] at t3
    have t4 := t3.add (ih f2 h8)
    refine (t4.congr' ?_).trans_eq (by simp [packCost])
    filter_upwards [h.ev_small] with η hη
    have h10 := h.pts.obs_cut h.inj (h.bump_cut hη f1) (h.bump_cut hη f2) h2 (h.bump_le hη f2)
    simp only [bins, List.map_cons, List.sum_cons, cost, h10, Nat.add_sub_cancel_left]

theorem vlt (hs : S (x 0) ≤ s) (hst : s < t) (ht : t ≤ S (x N)) : V s < V t := by
  refine (h.vmono hst.le).lt_of_ne fun h1 => hst.ne ?_
  rw [← h.left s ⟨hs, hst.le.trans ht⟩, ← h.left t ⟨hs.trans hst.le, ht⟩, h1]

/-- The occupied bins `F` of a fit between `t` and `a`, and the closed bin from `a` to the last
point, are a packing. -/
theorem exists_pack (hK : K < N) (hc : Cut (fun j => S (x j)) N K t) (hta : t ≤ a)
    (ha : a < S (x N)) (hlast : ∀ i, a ≤ X i → ¬X i < S (x N))
    (hF : ∀ e ∈ F, t ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ a) (hocc : ∀ e ∈ F, 1 ≤ obs X e.1 e.2)
    (hsep : ∀ e ∈ F, ∀ d ∈ F, e = d ∨ e.2 ≤ d.1 ∨ d.2 ≤ e.1)
    (hcov : ∀ i, t ≤ X i → X i < a → ∃ e ∈ F, X i ∈ Ico e.1 e.2) :
    ∃ Q, Pack x N (x N) K (V t) Q ∧
      (∀ k, (counts Q).count k = (∑ e ∈ F, if obs X e.1 e.2 = k then 1 else 0) +
        if 1 = k then 1 else 0) ∧
      packCost S Q = ∑ e ∈ F, cost V X e.1 e.2 +
        (1 - 2 * (V (S (x N)) - V a)) / (S (x N) - a) := by
  classical
  induction hm : F.card generalizing F K t with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hm
    have h0 := (hc 0 (Nat.zero_le _)).2 (Nat.zero_le _)
    have hKN : K + 1 = N := by
      by_contra h1
      obtain ⟨i, hi⟩ := h.pts.real (K + 1) hK
      have h2 : t ≤ X i := by
        rw [hi]; exact not_lt.1 fun h3 => by have := (hc _ hK).1 h3; omega
      have h3 : X i < S (x N) := by
        rw [hi]; exact h.pts.strict (mem_Iic.2 hK) (mem_Iic.2 le_rfl) (by omega)
      rcases lt_or_ge (X i) a with h4 | h4
      · obtain ⟨e, he, -⟩ := hcov i h2 h4; exact Finset.notMem_empty e he
      · exact hlast i h4 h3
    have hr := h.right _ (h.mem le_rfl)
    have hlt := h.vlt (h0.le.trans hta) ha le_rfl
    refine ⟨[(1, V a, V (S (x N)))], ⟨le_rfl, hKN.le, h.vmono hta, hlt, ?_, ?_, fun h1 => by omega,
      hKN, hr.le⟩, fun k => ?_, ?_⟩
    · rw [hKN]; exact hlt.le.trans hr.le
    · rw [hKN]; exact hr.ge
    · simp [counts, List.count_singleton]
    · simp [packCost, h.left _ ⟨h0.le.trans hta, ha.le⟩, hr]
  | succ m ih =>
    obtain ⟨e, he, hmin⟩ := Finset.exists_min_image F Prod.fst
      (Finset.card_pos.1 (by omega))
    obtain ⟨h1, h2, h3⟩ := hF e he
    have h0 := (hc 0 (Nat.zero_le _)).2 (Nat.zero_le _)
    dsimp only at h0
    have hce : Cut (fun j => S (x j)) N K e.1 := fun j hj => by
      refine ⟨fun h4 => ?_, fun h4 => ((hc j hj).2 h4).trans_le h1⟩
      by_contra h5
      obtain ⟨i, hi⟩ := h.pts.real j hj
      dsimp only at hi h4
      have h6 : t ≤ X i := by rw [hi]; exact not_lt.1 fun h7 => h5 ((hc j hj).1 h7)
      obtain ⟨d, hd, h7⟩ := hcov i h6 (by linarith)
      linarith [hmin d hd, h7.1]
    obtain ⟨K', hK', hc'⟩ := exists_cut h.pts.strict (t := e.2) (by linarith) (by linarith)
    have ho := h.pts.obs_cut h.inj hce hc' hK'.le (by linarith [h.pts.last])
    have ho1 := hocc e he
    obtain ⟨c, rfl⟩ : ∃ c, K' = K + c := ⟨K' - K, by omega⟩
    rw [Nat.add_sub_cancel_left] at ho
    have hsub : ∀ d ∈ F.erase e, d ∈ F ∧ e.2 ≤ d.1 := fun d hd => by
      obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hd
      refine ⟨h5, ((hsep e he d h5).resolve_left (Ne.symm h4)).resolve_right fun h6 => ?_⟩
      linarith [hmin d h5, (hF d h5).2.1]
    obtain ⟨Q, hQ1, hQ2, hQ3⟩ := ih (F := F.erase e) hK' hc' h3
      (fun d hd => ⟨(hsub d hd).2, (hF d (hsub d hd).1).2⟩) (fun d hd => hocc d (hsub d hd).1)
      (fun d hd g hg => hsep d (hsub d hd).1 g (hsub g hg).1)
      (fun i hi hia => by
        obtain ⟨d, hd, h4⟩ := hcov i ((h1.trans h2.le).trans hi) hia
        exact ⟨d, Finset.mem_erase.2 ⟨fun h5 => (h5 ▸ h4.2).not_ge hi, hd⟩, h4⟩)
      (by rw [Finset.card_erase_of_mem he]; omega)
    have hv : ∀ j ≤ N, V (S (x j)) = x j := fun j hj => h.right _ (h.mem hj)
    refine ⟨(c, V e.1, V e.2) :: Q, ⟨by omega, hK'.le, h.vmono h1,
      h.vlt (by linarith) h2 (by linarith), ?_, ?_, fun h4 => ?_, hQ1⟩, fun k => ?_, ?_⟩
    · rw [← hv _ hK]
      exact h.vmono (not_lt.1 fun h4 => by have := (hce _ hK).1 h4; omega)
    · rw [← hv _ hK'.le]
      exact h.vmono ((hc' _ hK'.le).2 le_rfl).le
    · rw [← hv _ h4]
      exact h.vmono (not_lt.1 fun h5 => by have := (hc' _ h4).1 h5; omega)
    · have h4 := hQ2 k
      rw [← Finset.add_sum_erase F _ he, ho]
      simp only [counts, List.map_cons, List.count_cons, beq_iff_eq] at h4 ⊢
      omega
    · have h4 : packCost S ((c, V e.1, V e.2) :: Q) = cost V X e.1 e.2 + packCost S Q := by
        simp only [packCost, List.map_cons, List.sum_cons, cost, ho]
        rw [h.left e.1 ⟨by linarith, by linarith⟩, h.left e.2 ⟨by linarith, by linarith⟩]
      rw [h4, hQ3, ← Finset.add_sum_erase F _ he, add_assoc]

end Match
end TameBins.Profile.Blk
