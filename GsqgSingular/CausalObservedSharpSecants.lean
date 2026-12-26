/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedSharp

@[expose] public section

/-!
# Two orders of the largest one-point secant above a spatial cutoff

Use the periodic lift and the product norm. For each positive cutoff
the set of slopes is nonempty because the terminal time is allowed.
A radial velocity bound at a sufficiently fine scale makes this set
bounded above. Both facts enter the proof of the supremum estimates.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap.Sharp

open Scales Terminal LayerScale SmoothStability SmoothLimit StripLimit

variable {α b first c C c' C' r R A D t P : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ} {i j n : ℕ}

open StrictPeak

def secants (E : Set ℝ) (v : Velocity) (r : ℝ) : Set ℝ :=
  {d | ∃ t ∈ E, ∃ x : Point, r ≤ ‖x‖ ∧ d = 1 + dist (v t x) (v t 0)/‖x‖}

def truncated (E : Set ℝ) (v : Velocity) (r : ℝ) := sSup (secants E v r)

def quotientRate (Q : ℝ → ℝ) (r : ℝ) := Real.log (Q r) / (Real.log (-Real.log r))^2

def SecantBounds (b : ℝ) (Q : ℝ → ℝ) : Prop :=
  (∀ r > 0, 1 ≤ Q r) ∧
  (∃ c > 0, ∃ D > 0, ∀ i r, coreRadius b c i ≤ r → Q r ≤ D*H b i) ∧
  (∃ C > 0, ∃ K > 0, ∀ᶠ i in atTop, ∀ r > 0, r ≤ coreRadius b C i → K*H b (i+1) ≤ Q r)

variable {E : Set ℝ} {f₀ z : Field} {M : ℝ} {B F : ℝ → ℝ} {Q : ℝ → ℝ}

theorem secants_nonempty (hE : P ∈ E) (v : Velocity) (r : ℝ) :
    ∃ d ∈ secants E v r, 1 ≤ d := by
  have hl : r ≤ ‖(r,(0:ℝ))‖ :=
    (le_abs_self r).trans ((Real.norm_eq_abs _).symm.le.trans (norm_fst_le (r,(0:ℝ))))
  exact ⟨_,⟨P,hE,_,hl,rfl⟩,le_add_of_nonneg_right (div_nonneg dist_nonneg (norm_nonneg _))⟩

theorem Strong.secant_bounds (h : Strong b P v) (hb : 0 < b) (o : Outcome α P f₀ χ v z M B F)
    (hcurv : Curvature P v) (henv : Envelope b P v) (hE : P ∈ E) (hE' : E ⊆ Icc 0 P) :
    SecantBounds b (truncated E v) := by
  obtain ⟨c,hc,D,hD,hu⟩ := h.1
  obtain ⟨C,hC,K,hK,hlo⟩ := samples hb o hcurv henv h.2
  have hle (i : ℕ) (r : ℝ) (hr : coreRadius b c i ≤ r) :
      ∀ d ∈ secants E v r, d ≤ D*H b i := by
    rintro _ ⟨t,ht,x,hx,rfl⟩
    exact hu i t (hE' ht) x (hr.trans hx)
  have hbd (r : ℝ) (hr : 0 < r) : BddAbove (secants E v r) := by
    obtain ⟨i,hi⟩ := ((core_limit hb hc).eventually (gt_mem_nhds hr)).exists
    exact ⟨D*H b i,hle i r (le_of_lt hi)⟩
  refine ⟨?_,⟨c,hc,D,hD,?_⟩,C,hC,K,hK,?_⟩
  · intro r hr
    obtain ⟨d,hd,hd'⟩ := secants_nonempty hE v r
    exact hd'.trans (le_csSup (hbd r hr) hd)
  · intro i r hr
    obtain ⟨d,hd,_⟩ := secants_nonempty hE v r
    exact csSup_le ⟨d,hd⟩ (hle i r hr)
  filter_upwards [hlo] with i hi
  obtain ⟨x,hx,hx'⟩ := hi
  intro r hr hr'
  have hn : r ≤ ‖x‖ := by linarith only [(square_norm (core_pos b C i) hx).1,hr,hr']
  refine le_trans ?_ (le_csSup (hbd r hr) (show 1 + dist (v P x) (v P 0) / ‖x‖ ∈
    secants E v r from ⟨P,hE,x,hn,rfl⟩))
  exact ((lt_div_iff₀ (hr.trans_le hn)).mpr hx').le.trans (le_add_of_nonneg_left zero_le_one)

theorem aligned (hb : 0 < b) (hc : 0 < c) (hD : 0 < D) :
    Tendsto (fun i => Real.log (D*H b i) / (Real.log (c*L b i))^2)
      atTop (𝓝 (25/9:ℝ)) := by
  have ht := tendsto_log_L hb
  have hl : Tendsto (fun i => Real.log c / Real.log (L b i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hh : Tendsto (fun i => (Real.log D - 25/9*b^2) / (Real.log (L b i))^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp ht)
  have h := ((tendsto_const_nhds (x := (25/9:ℝ))).add hh).div
    (((tendsto_const_nhds (x := (1:ℝ))).add hl).pow 2) (by norm_num)
  rw [add_zero,add_zero,one_pow,div_one] at h
  refine h.congr fun i => ?_
  have hp := log_L_pos hb i
  have he₀ : Real.log (D*H b i) / (Real.log (L b i))^2 =
      (25/9:ℝ) + (Real.log D - 25/9*b^2) / (Real.log (L b i))^2 := by
    rw [Real.log_mul hD.ne' (H_pos _ _).ne',log_H]
    field_simp
    ring
  have he₁ : Real.log (c*L b i) / Real.log (L b i) = 1 + Real.log c / Real.log (L b i) := by
    rw [Real.log_mul hc.ne' (L_pos _ _).ne',add_comm,add_div,div_self hp.ne']
  change ((25/9:ℝ) + (Real.log D - 25/9*b^2) / (Real.log (L b i))^2) /
    (1 + Real.log c / Real.log (L b i))^2 = _
  rw [← he₀,← he₁,div_pow,div_div_div_cancel_right₀ (sq_pos_of_pos hp).ne']

theorem core_pos_limit (hb : 0 < b) (hc : 0 < c) :
    Tendsto (coreRadius b c) atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨core_limit hb hc,Eventually.of_forall (core_pos b c)⟩

theorem bracket (hc : 0 < c) (hh : 1 < c*L b i)
    (hl : coreRadius b c (i+1) ≤ r) (hu : r ≤ coreRadius b c i) :
    0 < Real.log (c*L b i) ∧ Real.log (c*L b i) ≤ Real.log (-Real.log r) ∧
      Real.log (-Real.log r) ≤ Real.log (c*L b (i+1)) := by
  have hr := (core_pos b c (i+1)).trans_le hl
  have h₀ := Real.log_le_log (core_pos _ _ _) hl
  have h₁ := Real.log_le_log hr hu
  rw [coreRadius,Real.log_exp] at h₀ h₁
  exact ⟨Real.log_pos hh, Real.log_le_log (mul_pos hc (L_pos _ _)) (by linarith only [h₁]),
    Real.log_le_log (by linarith only [hh,h₁]) (by linarith only [h₀])⟩

theorem SecantBounds.lower (h : SecantBounds b Q) (hb : 0 < b) {d : ℝ} (hd : d < 25/9) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), d ≤ quotientRate Q r := by
  obtain ⟨hQ,_,C,hC,K,hK,hlo⟩ := h
  have h₁ := (aligned hb hC hK).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    (hlo.and ((h₁.eventually (lt_mem_nhds hd)).and
      (((tendsto_L hb).const_mul_atTop hC).eventually (eventually_gt_atTop 1))))
  filter_upwards [Ioo_mem_nhdsGT (core_pos b C n)] with r hr
  obtain ⟨i,hi,hl,hu⟩ := window_crossing (core_limit hb hC) hr.1 hr.2
  obtain ⟨hh,hg,hh'⟩ := hn i hi
  obtain ⟨hp,hp',hp''⟩ := bracket hC hh' hl hu
  have hz := Real.log_le_log (mul_pos hK (H_pos _ _)) (hh r hr.1 hu)
  exact (le_of_lt hg).trans (div_le_div₀ (Real.log_nonneg (hQ r hr.1)) hz
    (sq_pos_of_pos (hp.trans_le hp')) (pow_le_pow_left₀ (hp.trans_le hp').le hp'' 2))

theorem SecantBounds.upper (h : SecantBounds b Q) (hb : 0 < b) {d : ℝ} (hd : (25/12:ℝ)^2 < d) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), quotientRate Q r ≤ d := by
  obtain ⟨hQ,⟨c,hc,D,hD,hup⟩,_⟩ := h
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    (((single hb hc hD).eventually (gt_mem_nhds hd)).and
     (((tendsto_L hb).const_mul_atTop hc).eventually (eventually_gt_atTop 1)))
  filter_upwards [Ioo_mem_nhdsGT (core_pos b c n)] with r hr
  obtain ⟨i,hi,hl,hu⟩ := window_crossing (core_limit hb hc) hr.1 hr.2
  obtain ⟨hg,hh⟩ := hn i hi
  obtain ⟨hp,hp',_⟩ := bracket hc hh hl hu
  have hz := Real.log_le_log (zero_lt_one.trans_le (hQ r hr.1)) (hup (i+1) r hl)
  exact (div_le_div₀ (Real.log_nonneg ((hQ r hr.1).trans (hup _ _ hl))) hz
    (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le hp' 2)).trans (le_of_lt hg)

theorem SecantBounds.liminf (h : SecantBounds b Q) (hb : 0 < b) :
    Filter.liminf (quotientRate Q) (𝓝[>] (0:ℝ)) = 25/9 := by
  let S := {d : ℝ | ∀ᶠ r in 𝓝[>] (0:ℝ), d ≤ quotientRate Q r}
  have h₁ : ∀ d < 25/9, d ∈ S := fun _ hd => h.lower hb hd
  have h₂ : ∀ d ∈ S, d ≤ 25/9 := by
    intro d hd
    obtain ⟨hQ,⟨c,hc,D,hD,hup⟩,_⟩ := h
    change ∀ᶠ r in 𝓝[>] (0:ℝ), d ≤ quotientRate Q r at hd
    refine ge_of_tendsto (aligned hb hc hD) ?_
    filter_upwards [(core_pos_limit hb hc).eventually hd] with i hi
    have hh := Real.log_le_log (zero_lt_one.trans_le (hQ _ (core_pos b c i))) (hup i _ le_rfl)
    rw [quotientRate,show -Real.log (coreRadius b c i) = c * L b i by
      rw [coreRadius,Real.log_exp,neg_mul,neg_neg]] at hi
    exact hi.trans (div_le_div_of_nonneg_right hh (sq_nonneg _))
  rw [liminf_eq]
  refine le_antisymm (csSup_le (show S.Nonempty from ⟨0,h₁ 0 (by norm_num)⟩) h₂) ?_
  change _ ≤ sSup S
  by_contra! hbad
  obtain ⟨d,hd,hd'⟩ := exists_between hbad
  exact (not_lt_of_ge (le_csSup (show BddAbove S from ⟨25/9,h₂⟩) (h₁ d hd'))) hd

theorem SecantBounds.limsup (h : SecantBounds b Q) (hb : 0 < b) :
    Filter.limsup (quotientRate Q) (𝓝[>] (0:ℝ)) = (25/12:ℝ)^2 := by
  let S := {d : ℝ | ∀ᶠ r in 𝓝[>] (0:ℝ), quotientRate Q r ≤ d}
  have h₁ : ∀ d > (25/12:ℝ)^2, d ∈ S := fun _ hd => h.upper hb hd
  have h₂ : ∀ d ∈ S, (25/12:ℝ)^2 ≤ d := by
    intro d hd
    obtain ⟨_,_,C,hC,K,hK,hlo⟩ := h
    change ∀ᶠ r in 𝓝[>] (0:ℝ), quotientRate Q r ≤ d at hd
    refine le_of_tendsto (single hb hC hK) ?_
    filter_upwards [hlo,(core_pos_limit hb hC).eventually hd] with i hi hi'
    have hh := Real.log_le_log (mul_pos hK (H_pos _ _)) (hi _ (core_pos b C i) le_rfl)
    rw [quotientRate,show -Real.log (coreRadius b C i) = C * L b i by
      rw [coreRadius,Real.log_exp,neg_mul,neg_neg]] at hi'
    exact (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans hi'
  rw [limsup_eq]
  refine le_antisymm ?_ (le_csInf (show S.Nonempty from ⟨5,h₁ 5 (by norm_num)⟩) h₂)
  change sInf S ≤ _
  by_contra! hbad
  obtain ⟨d,hd,hd'⟩ := exists_between hbad
  exact (not_lt_of_ge (csInf_le (show BddBelow S from ⟨_,h₂⟩) (h₁ d hd))) hd'

/-- The two orders are unchanged when taking any set of times containing
the terminal time, including the singleton and the full slab. -/
theorem Strong.secant_orders (h : Strong b P v) (hb : 0 < b)
    (o : Outcome α P f₀ χ v z M B F) (hcurv : Curvature P v) (henv : Envelope b P v)
    (hE : P ∈ E) (hE' : E ⊆ Icc 0 P) :
    liminf (quotientRate (truncated E v)) (𝓝[>] (0:ℝ)) = 25/9 ∧
      limsup (quotientRate (truncated E v)) (𝓝[>] (0:ℝ)) = (25/12:ℝ)^2 := by
  have hs := h.secant_bounds hb o hcurv henv hE hE'
  exact ⟨hs.liminf hb,hs.limsup hb⟩

end GsqgSingular.Causal.Observed.EndMap.Sharp
