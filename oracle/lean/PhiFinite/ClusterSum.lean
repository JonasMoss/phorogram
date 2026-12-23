module

public import PhiFinite.ClusterCount
public import PhiFinite.KnotMean
import Mathlib.Tactic

/-! # The mean number of flat clusters

(7.0) in `oracle/notes/phi-law-finite.md`. A flat cluster with a steep outer bin is paid by the
cost of this bin (`steep_card`), and the mean of the least cost is known. The other ones are counted
in blocks, where at most one cluster has room (`Here`). So a bound for the probability of one block
gives a bound for the mean number of clusters (`site_of_here`). -/

open MeasureTheory Set
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {c : ℕ → ℕ → ℝ} {δ e ρ d σ Y η : ℝ} {b : ℕ → ℝ} {g : ℕ → ℝ} {P : Finset ℕ}

/-- A cluster in [X+n, X+2n] with both outer slopes at most Y. -/
def Here (δ ρ d σ Y : ℝ) (X n : ℕ) (g : ℕ → ℝ) (P : Finset ℕ) : Prop :=
  ∃ p q, FlatCluster δ ρ d σ g P p q ∧ X + n ≤ p ∧ q ≤ X + 2*n ∧
    (∀ i, Next P i p → |MeshExcess.slope g i p| ≤ Y * √δ) ∧
    (∀ j, Next P q j → |MeshExcess.slope g q j| ≤ Y * √δ)

theorem here_measurable (δ e ρ d σ Y : ℝ) (b : ℕ → ℝ) (X n M : ℕ) :
    MeasurableSet {g | Here δ ρ d σ Y X n g (pts (finCost δ e b g) M)} := by
  have hs (Q : ℕ → Prop) (i j : ℕ → ℕ) :
      MeasurableSet {g : ℕ → ℝ | ∀ k, Q k → |MeshExcess.slope g (i k) (j k)| ≤ Y * √δ} := by
    have e : {g : ℕ → ℝ | ∀ k, Q k → |MeshExcess.slope g (i k) (j k)| ≤ Y * √δ} =
        ⋂ k, ⋂ _ : Q k, {g | |MeshExcess.slope g (i k) (j k)| ≤ Y * √δ} := by ext g; simp
    rw [e]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (slope_measurable _ _).norm measurable_const
  have hP (P : Finset ℕ) : MeasurableSet {g | Here δ ρ d σ Y X n g P} := by
    have e : {g | Here δ ρ d σ Y X n g P} = ⋃ p, ⋃ q, {g | FlatCluster δ ρ d σ g P p q} ∩
        ({_g | X + n ≤ p ∧ q ≤ X + 2*n} ∩
          ({g | ∀ i, Next P i p → |MeshExcess.slope g i p| ≤ Y * √δ} ∩
            {g | ∀ j, Next P q j → |MeshExcess.slope g q j| ≤ Y * √δ})) := by
      ext g; simp only [Here, mem_iUnion, mem_inter_iff, mem_ofPred_eq, and_assoc]
    rw [e]
    exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
      (cluster_measurable _ _ _ _ _ _ _).inter ((MeasurableSet.const _).inter
        ((hs (fun i => Next P i p) (fun i => i) fun _ => p).inter
          (hs (fun j => Next P q j) (fun _ => q) fun j => j)))
  exact measurableSet_setOfPred.2 (of_pts_measurable (F := fun g P => Here δ ρ d σ Y X n g P)
    (finCost_measurable δ e (b := fun _ => b) fun _ => measurable_const) M
    fun P => measurableSet_setOfPred.1 (hP P))

/-! ### Steep bins -/

open scoped Classical in
/-- The right ends of the bins of cost at least κ. -/
def dear (c : ℕ → ℕ → ℝ) (κ : ℝ) (m : ℕ) : Finset ℕ :=
  (pts c m).filter fun t => 0 < t ∧ κ ≤ c (prev c t) t

/-- The number of bins of cost at least κ. -/
theorem dear_card {κ : ℝ} (hκ : 0 ≤ κ) {m : ℕ} (hc : ∀ i j, i < j → j ≤ m → 0 ≤ c i j) :
    (dear c κ m).card * κ ≤ opt c m := by
  classical
  revert hc
  induction m using chain_ind c with
  | h0 => intro _; simp [dear, pts_zero, opt_zero, Finset.filter_singleton]
  | hs m hm ih =>
    intro hc
    have h1 := prev_lt c hm
    have h2 := ih fun i j h h' => hc i j h (h'.trans h1.le)
    have h3 := hc _ m h1 le_rfl
    rw [opt_prev c hm]
    unfold dear at h2 ⊢
    rw [pts_pos c hm, Finset.filter_insert]
    split_ifs with h
    · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_insert_le _ _)) hκ).trans ?_
      push_cast
      linarith [h.2]
    · linarith

/-- The first knot determines the cluster. -/
theorem cluster_fst {p q q' : ℕ} (h : FlatCluster δ ρ d σ g P p q)
    (h' : FlatCluster δ ρ d σ g P p q') : q = q' := by
  have key {q q' : ℕ} (h : FlatCluster δ ρ d σ g P p q) (h' : FlatCluster δ ρ d σ g P p q') :
      q' ≤ q := by
    obtain ⟨h1, -, -, i, j, -, h3, -, h5, -⟩ := h
    obtain ⟨-, -, h2', i', j', -, h3', -⟩ := h'
    by_contra! hlt
    have h6 : j ≤ q' := (h3.2.2.2 q' h3'.1).resolve_left (by omega)
    exact absurd (h2' q j h3 h1 h6) (not_lt.2 h5)
  exact le_antisymm (key h' h) (key h h')

/-- The last knot determines the cluster. -/
theorem cluster_snd {p p' q : ℕ} (h : FlatCluster δ ρ d σ g P p q)
    (h' : FlatCluster δ ρ d σ g P p' q) : p = p' := by
  have key {p p' : ℕ} (h : FlatCluster δ ρ d σ g P p q) (h' : FlatCluster δ ρ d σ g P p' q) :
      p ≤ p' := by
    obtain ⟨h1, -, -, i, j, h3, -, h5, -⟩ := h
    obtain ⟨-, -, h2', i', j', h3', -⟩ := h'
    by_contra! hlt
    have h6 : p' ≤ i := (h3.2.2.2 p' h3'.2.1).resolve_right (by omega)
    exact absurd (h2' i p h3 h6 h1) (not_lt.2 h5)
  exact le_antisymm (key h h') (key h' h)

/-- A steep long bin is dear. -/
theorem steep_cost (hδ : 0 < δ) (he : 0 < e) (hY : 0 < Y) (hb : Site b) (g : ℕ → ℝ) {i j : ℕ}
    (hij : i < j) (hL : ρ ≤ δ * ((j:ℝ) - i)) (h : Y * √δ < |MeshExcess.slope g i j|) :
    ρ * Y^2 ≤ finCost δ e b g i j := by
  have hn := len_pos hij
  have h1 : (Y*√δ)^2 ≤ MeshExcess.slope g i j ^ 2 := by
    rw [← sq_abs (MeshExcess.slope g i j)]; gcongr
  rw [mul_pow, Real.sq_sqrt hδ.le] at h1
  have h2 : MeshExcess.slope g i j ^ 2 * ((j:ℝ) - i) = (psum g j - psum g i)^2/((j:ℝ) - i) := by
    unfold MeshExcess.slope; field_simp
  have f1 := flagF_nonneg g i
  have f2 := flagF_nonneg g j
  have f3 := hb.1 j
  calc ρ*Y^2 ≤ δ*((j:ℝ) - i)*Y^2 := by gcongr
    _ = Y^2*δ*((j:ℝ) - i) := by ring
    _ ≤ (psum g j - psum g i)^2/((j:ℝ) - i) := by rw [← h2]; gcongr
    _ ≤ _ := by
      have h3 : 0 ≤ (δ*√δ)^2*((j:ℝ) - i)^3/12 := by positivity
      have h4 : 0 ≤ e/((j:ℝ) - i) := by positivity
      have h5 : 0 ≤ √e*(δ*√δ)*((j:ℝ) - i)*(flagF g i + flagF g j) := by positivity
      unfold finCost baseCost; linarith

/-! ### The count -/

open scoped Classical in
/-- The blocks of length ν with a cluster, behind w. -/
def blocks (δ ρ d σ Y : ℝ) (w ν M : ℕ) (g : ℕ → ℝ) (P : Finset ℕ) : Finset ℕ :=
  (Finset.range (M/ν)).filter fun r => w ≤ ν*r ∧ Here δ ρ d σ Y (ν*r) (2*ν) g P

/-- The number of clusters of one path. -/
theorem count_le {M w ν : ℕ} (hδ : 0 < δ) (he : 0 < e) (hY : 0 < Y) (hb : Site b)
    (hν : 0 < ν) (hd : d ≤ δ*ν) (hr : δ*(4*ν + w + 2) ≤ ρ) (g : ℕ → ℝ) :
    flatCount δ ρ d σ g (pts (finCost δ e b g) M) ≤ 2 * (dear (finCost δ e b g) (ρ*Y^2) M).card +
      (blocks δ ρ d σ Y w ν M g (pts (finCost δ e b g) M)).card := by
  classical
  set c := finCost δ e b g
  set P := pts c M with hP
  let F := (P ×ˢ P).filter fun x => FlatCluster δ ρ d σ g P x.1 x.2
  let L (x : ℕ × ℕ) : Prop := ∀ i, Next P i x.1 → |MeshExcess.slope g i x.1| ≤ Y * √δ
  let R (x : ℕ × ℕ) : Prop := ∀ j, Next P x.2 j → |MeshExcess.slope g x.2 j| ≤ Y * √δ
  have hF {x : ℕ × ℕ} (hx : x ∈ F) : FlatCluster δ ρ d σ g P x.1 x.2 := (Finset.mem_filter.1 hx).2
  have hsub : F ⊆ (F.filter fun x => ¬L x) ∪ (F.filter fun x => ¬R x) ∪
      F.filter fun x => L x ∧ R x := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, hx, true_and]
    tauto
  have hdear {i j : ℕ} (h : Next P i j) (hL : ρ ≤ δ * ((j:ℝ) - i))
      (hs : Y * √δ < |MeshExcess.slope g i j|) : j ∈ dear c (ρ*Y^2) M := by
    have h1 := next_prev h
    refine Finset.mem_filter.2 ⟨h.2.1, by have := h.2.2.1; omega, ?_⟩
    rw [← h1]; exact steep_cost hδ he hY hb g h.2.2.1 hL hs
  have c1 : (F.filter fun x => ¬L x).card ≤ (dear c (ρ*Y^2) M).card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun x hx => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      simp only [L] at h2
      push Not at h2
      obtain ⟨i, h3, h4⟩ := h2
      obtain ⟨-, -, -, i', j', h5, -, h6, -⟩ := hF h1
      have h7 : i' = i := (next_prev h5).trans (next_prev h3).symm
      subst h7
      exact hdear h3 h6 h4
    · have h1 := hF (Finset.mem_filter.1 hx).1
      have h2 := hF (Finset.mem_filter.1 hy).1
      have h3 : x.1 = y.1 := hxy
      rw [h3] at h1
      exact Prod.ext h3 (cluster_fst h1 h2)
  have c2 : (F.filter fun x => ¬R x).card ≤ (dear c (ρ*Y^2) M).card := by
    refine le_trans ?_ (Finset.card_image_le (s := dear c (ρ*Y^2) M) (f := prev c))
    refine Finset.card_le_card_of_injOn Prod.snd (fun x hx => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      simp only [R] at h2
      push Not at h2
      obtain ⟨j, h3, h4⟩ := h2
      obtain ⟨-, -, -, i', j', -, h5, -, h6, -⟩ := hF h1
      have h7 : j' = j := le_antisymm
        ((h5.2.2.2 j h3.2.1).resolve_left (by have := h3.2.2.1; omega))
        ((h3.2.2.2 j' h5.2.1).resolve_left (by have := h5.2.2.1; omega))
      subst h7
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨j', hdear h3 h6 h4, (next_prev h3).symm⟩)
    · have h1 := hF (Finset.mem_filter.1 hx).1
      have h2 := hF (Finset.mem_filter.1 hy).1
      have h3 : x.2 = y.2 := hxy
      rw [h3] at h1
      exact Prod.ext (cluster_snd h1 h2) h3
  -- where a cluster is
  have place {x : ℕ × ℕ} (hx : x ∈ F) : ∃ r, x.1/ν = r+2 ∧ r < M/ν ∧ w ≤ ν*r ∧
      ν*r + 2*ν ≤ x.1 ∧ x.2 ≤ ν*r + 2*(2*ν) := by
    obtain ⟨h1, h2, -, i, j, h3, h4, h5, -⟩ := hF hx
    have h6 : i + (4*ν+w+1) < x.1 := by
      refine cluster_len hδ (ρ := ρ) ?_ h5
      refine lt_of_lt_of_le ?_ hr
      push_cast
      exact mul_lt_mul_of_pos_left (by linarith) hδ
    have h7 : x.2 ≤ x.1 + ν := by
      have h8 := le_of_mul_le_mul_left (h2.trans hd) hδ
      have : (x.2:ℝ) ≤ (x.1 + ν : ℕ) := by push_cast; linarith
      exact_mod_cast this
    have h9 : x.1 ≤ M := h1.trans (h4.2.2.1.le.trans (pts_le h4.2.1))
    have a1 := Nat.mul_div_le x.1 ν
    have a2 := Nat.lt_mul_div_succ x.1 hν
    have a3 : x.1/ν ≤ M/ν := Nat.div_le_div_right h9
    have a4 : 2 ≤ x.1/ν := (Nat.le_div_iff_mul_le hν).2 (by omega)
    obtain ⟨r, hr'⟩ := Nat.exists_eq_add_of_le' a4
    rw [hr'] at a1 a2 a3
    have a5 : ν*(r+2) = ν*r + 2*ν := by ring
    have a6 : ν*(r+2+1) = ν*r + 3*ν := by ring
    exact ⟨r, hr', by omega, by omega, by omega, by omega⟩
  have c3 : (F.filter fun x => L x ∧ R x).card ≤ (blocks δ ρ d σ Y w ν M g P).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1/ν - 2) (fun x hx => ?_)
      fun x hx y hy hxy => ?_
    · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hx
      obtain ⟨r, r1, r2, r3, r4, r5⟩ := place h1
      have e : x.1/ν - 2 = r := by omega
      simp only [e]
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 r2, r3, x.1, x.2, hF h1,
        r4, r5, h2, h3⟩)
    · have h1 := (Finset.mem_filter.1 hx).1
      have h2 := (Finset.mem_filter.1 hy).1
      obtain ⟨r, r1, -, -, r4, r5⟩ := place h1
      obtain ⟨r', r1', -, -, r4', r5'⟩ := place h2
      have h3 : x.1/ν - 2 = y.1/ν - 2 := hxy
      have e : r' = r := by omega
      subst e
      have h4 : δ*((2*ν:ℕ):ℝ) < ρ := by
        refine lt_of_lt_of_le ?_ hr
        push_cast
        refine mul_lt_mul_of_pos_left ?_ hδ
        have : (0:ℝ) ≤ ν := ν.cast_nonneg
        have : (0:ℝ) ≤ w := w.cast_nonneg
        linarith
      obtain ⟨h5, h6⟩ := cluster_unique hδ (x := ν*r'+2*ν) (n := 2*ν) h4 (hF h1) (hF h2) r4
        (by omega) r4' (by omega)
      exact Prod.ext h5 h6
  have h0 : flatCount δ ρ d σ g P = F.card := by
    unfold flatCount; congr!
  rw [h0]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have := Finset.card_union_le (F.filter fun x => ¬L x) (F.filter fun x => ¬R x)
  omega

/-- **(7.0).** The mean number of flat clusters, from the probability η of one block. -/
theorem site_of_here {δ e ρ d σ Y η : ℝ} {b : ℕ → ℝ} {M w ν : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/8)
    (he : 0 < e) (he1 : e ≤ 1) (hρ : 0 < ρ) (_hρ1 : ρ ≤ 1) (hY : 0 < Y) (hM : Even M)
    (hl : 1 ≤ δ*M) (hb : Site b) (hν : 0 < ν) (hd : d ≤ δ*ν) (hr : δ*(4*ν + w + 2) ≤ ρ)
    (hη : 0 ≤ η) (hX : ∀ X, w ≤ X → gaussLaw.real
      {g | Here δ ρ d σ Y X (2*ν) g (pts (finCost δ e b g) M)} ≤ η) :
    ∫⁻ g, (flatCount δ ρ d σ g (pts (finCost δ e b g) M) : ℝ≥0∞) ∂gaussLaw ≤
      ENNReal.ofReal ((8/(ρ*Y^2) + 2*η/(δ*ν)) * (δ*M)) := by
  classical
  have hκ : 0 < ρ*Y^2 := by positivity
  have hν' : (0:ℝ) < ν := by exact_mod_cast hν
  let H (r : ℕ) : Set (ℕ → ℝ) := {g | Here δ ρ d σ Y (ν*r) (2*ν) g (pts (finCost δ e b g) M)}
  have hH (r : ℕ) : MeasurableSet (H r) := here_measurable _ _ _ _ _ _ _ _ _ _
  let s := (Finset.range (M/ν)).filter fun r => w ≤ ν*r
  let G (g : ℕ → ℝ) : ℝ≥0∞ := ∑ r ∈ s, (H r).indicator 1 g
  have hG : Measurable G := Finset.measurable_fun_sum _ fun r _ => measurable_one.indicator (hH r)
  have h1 (g : ℕ → ℝ) : (flatCount δ ρ d σ g (pts (finCost δ e b g) M) : ℝ≥0∞) ≤
      ENNReal.ofReal (2/(ρ*Y^2)) * ENNReal.ofReal (opt (finCost δ e b g) M) + G g := by
    have h2 := count_le (M := M) (σ := σ) hδ he hY hb hν hd hr g
    have h3 := dear_card (c := finCost δ e b g) hκ.le (m := M)
      fun i j h _ => finCost_nonneg hδ he (hb.1 j) g h
    have h4 : ((blocks δ ρ d σ Y w ν M g (pts (finCost δ e b g) M)).card : ℝ≥0∞) = G g := by
      simp only [G, indicator_apply, Pi.one_apply]
      rw [Finset.sum_boole, blocks, Finset.filter_filter]
      rfl
    calc _ ≤ ((2 * (dear (finCost δ e b g) (ρ*Y^2) M).card +
          (blocks δ ρ d σ Y w ν M g (pts (finCost δ e b g) M)).card : ℕ) : ℝ≥0∞) := by
          exact_mod_cast h2
      _ = ENNReal.ofReal (2 * (dear (finCost δ e b g) (ρ*Y^2) M).card) + G g := by
          rw [Nat.cast_add, h4, ← ENNReal.ofReal_natCast (2 * _)]; push_cast; rfl
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _
          rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; linarith
  have h2 : ∫⁻ g, G g ∂gaussLaw ≤ ENNReal.ofReal (M/ν*η) := by
    simp only [G]
    rw [lintegral_finsetSum _ fun r _ => measurable_one.indicator (hH r)]
    have h3 : (s.card:ℝ) ≤ M/ν := by
      refine le_trans ?_ (Nat.cast_div_le (α := ℝ) (m := M) (n := ν))
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    calc _ ≤ ∑ r ∈ s, ENNReal.ofReal η := Finset.sum_le_sum fun r hr => by
          rw [lintegral_indicator_one (hH r), ← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (hX _ (Finset.mem_filter.1 hr).2)
      _ = ENNReal.ofReal (s.card*η) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ _ := by gcongr
  have h3 := mean_price hδ hδ1 he he1 hM hl (b := fun _ => b) fun _ => hb
  calc _ ≤ ∫⁻ g, (ENNReal.ofReal (2/(ρ*Y^2)) * ENNReal.ofReal (opt (finCost δ e b g) M) + G g)
        ∂gaussLaw := lintegral_mono h1
    _ = ENNReal.ofReal (2/(ρ*Y^2)) * ∫⁻ g, ENNReal.ofReal (opt (finCost δ e b g) M) ∂gaussLaw +
        ∫⁻ g, G g ∂gaussLaw := by
        rw [lintegral_add_right _ hG, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2/(ρ*Y^2)) * ENNReal.ofReal (4*(δ*M)) + ENNReal.ofReal (M/ν*η) := by
        gcongr
    _ = ENNReal.ofReal (2/(ρ*Y^2) * (4*(δ*M)) + M/ν*η) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h4 : 0 ≤ (M:ℝ)/ν*η := by positivity
        have h5 : (8/(ρ*Y^2) + 2*η/(δ*ν)) * (δ*M) = 2/(ρ*Y^2) * (4*(δ*M)) + 2*(M/ν*η) := by
          field_simp; ring
        rw [h5]; linarith

end OracleCount.PhiFinite
