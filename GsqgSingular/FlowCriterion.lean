/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FlowClock
public import GsqgSingular.FlowH3
public import GsqgSingular.FlowPullback
public import GsqgSingular.ClockOuter

@[expose] public section

/-!
# A terminal inverse-flow criterion

The observation time on the clock is always T. For fixed active data and a
threshold B tending to infinity, the physical reading tends to the physical
lifespan if that lifespan is at most T. The third derivatives of the map
taking positions back to labels then tend to infinity in aggregate. On a
compact set of data, even unbounded observations along varying trials imply
a genuine singularity for a single member, after centering.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace GsqgSingular
namespace TorusFlow
open SmoothStability

abbrev ThirdIndex := Bool × Bool × Bool × Bool

def thirdComponent (i : Bool) (D : Smooth × Smooth) : Smooth :=
  if i then D.2 else D.1

def thirdTerm (D : Smooth × Smooth) (i : ThirdIndex) : ℝ :=
  ‖jet [i.2.1,i.2.2.1,i.2.2.2] (thirdComponent i.1 D)‖

/-- The sum of the uniform norms of the sixteen third coordinate derivatives.
For a displacement and for the corresponding map these derivatives agree. -/
def thirdNorm (D : Smooth × Smooth) : ℝ := ∑ i : ThirdIndex, thirdTerm D i

theorem thirdNorm_eq (D : Smooth × Smooth) :
    thirdNorm D = ∑ i : Bool × Bool × Bool × Bool,
      ‖jet [i.2.1,i.2.2.1,i.2.2.2] (if i.1 then D.2 else D.1)‖ := rfl

theorem continuous_thirdNorm : Continuous thirdNorm := by
  unfold thirdNorm
  refine continuous_finsetSum _ (fun i _ => ?_)
  have hc : Continuous (thirdComponent i.1) := by
    cases i.1
    · exact continuous_fst
    · exact continuous_snd
  exact ((continuous_jet [i.2.1,i.2.2.1,i.2.2.2]).comp hc).norm

theorem third_le (D : Smooth × Smooth) (j a b c : Bool) :
    ‖jet [a,b,c] (if j then D.2 else D.1)‖ ≤ thirdNorm D := by
  change thirdTerm D (j,a,b,c) ≤ ∑ i : ThirdIndex, thirdTerm D i
  exact Finset.single_le_sum (f := thirdTerm D) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (j,a,b,c))

/-- Bounded third derivatives and a compact set of profiles suffice.
In particular no bound on the displacement or choice of a lattice lift enters. -/
theorem energy_of_third {K : Set Smooth} (hk : IsCompact K) (M : ℝ) :
    ∃ A : ℝ, ∀ f ∈ K, ∀ D : Smooth × Smooth, thirdNorm D ≤ M →
      hsEnergy 3 (fourier (composeDisplacement D f).val) ≤ A := by
  let X := K × {D : Smooth × Smooth // thirdNorm D ≤ M}
  let F (p : X) := p.1.val
  let D (p : X) := p.2.val
  have hf : JetBound 3 F := JetBound.compact hk (fun p => p.1.property) 3
  have hd (j a b c : Bool) : ∃ C : ℝ, ∀ p : X,
      ‖jet [a,b,c] (if j then (D p).2 else (D p).1)‖ ≤ C :=
    ⟨M, fun p => (third_le _ j a b c).trans p.2.property⟩
  obtain ⟨A,hA⟩ := (hf.compose (D := D) (derivatives_of_third (F := fun p => (D p).1) (hd false))
    (derivatives_of_third (F := fun p => (D p).2) (hd true))).energy
  exact ⟨A, fun f h g hg => hA (⟨f,h⟩,⟨g,hg⟩)⟩

end TorusFlow

namespace Clock
open SmoothStability TorusFlow

variable {α T R : ℝ} (hα : 1 < α) (hu : α ≤ 2) (hT : 0 < T)
  {f : Smooth} {K : Set Smooth}

/-- For each fixed threshold this is continuous on all smooth data. -/
def terminalBack (B : ℝ) : C(Smooth, Smooth × Smooth) :=
  ⟨_, (displacementHistory hα hu B hT).continuous.eval
    (continuous_const (y := (⟨T,right_mem_Icc.mpr hT.le⟩, ⟨0,left_mem_Icc.mpr hT.le⟩)))⟩

theorem terminalBack_apply (B : ℝ) (f : Smooth) (x : Point) :
    translate (terminalBack hα hu hT B f) x =
      clockFlow hα hu B hT f ⟨T,right_mem_Icc.mpr hT.le⟩ ⟨0,left_mem_Icc.mpr hT.le⟩ x :=
  displacementHistory_eq _ _ _ _ _ _ _ _

theorem terminalBack_transport (B : ℝ) (f : Smooth) :
    (composeDisplacement (terminalBack hα hu hT B f) f).val = transported hα hu B f T := by
  rw [← clockPassive_active hα hu B hT f (right_mem_Icc.mpr hT.le),
    clockPassive_pullback hα hu B hT f f ⟨T,right_mem_Icc.mpr hT.le⟩]
  exact congrArg (fun q : Point → Point => f.val ∘ q) (funext (terminalBack_apply hα hu hT B f))

theorem displacementHistory_physical (B : ℝ) (g : domain α T) (a b : Icc 0 T) :
    displacementHistory hα hu B hT g.val (a,b) =
      activeFlow hα hu T g (physicalTime hα hu B (sigma_le hα hu B g.val hT.le) a,
        physicalTime hα hu B (sigma_le hα hu B g.val hT.le) b) := by
  let hs := sigma_le hα hu B g.val hT.le
  have he (x : Point) : TorusFlow.vector (displacementHistory hα hu B hT g.val (a,b)) x =
      TorusFlow.vector (activeFlow hα hu T g
        (physicalTime hα hu B hs a, physicalTime hα hu B hs b)) x := by
    apply add_left_cancel (a := x)
    rw [displacementHistory_eq, activeFlow_apply,
      clockFlow_physical hα hu B hT (SmoothStability.solves g) hs]
  exact Prod.ext (Spatial.ext (funext fun x => congrArg Prod.fst (he x)))
    (Spatial.ext (funext fun x => congrArg Prod.snd (he x)))

private theorem uniform_eval {P Q X Y : Type} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Q] [CompactSpace Q] [LocallyCompactSpace Q] [TopologicalSpace X] [TopologicalSpace Y]
    {D : P → X} (hd : Continuous D) (G : C(X, C(Q,Y))) {Φ : Y → ℝ} (hc : Continuous Φ) :
    ∃ M : ℝ, ∀ p : P, ∀ q : Q, Φ (G (D p) q) ≤ M := by
  let F (z : P × Q) := Φ (G (D z.1) z.2)
  have hf : Continuous F := hc.comp ((G.continuous.comp (hd.comp continuous_fst)).eval continuous_snd)
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hf.continuousOn
  exact ⟨M,fun p q => hM (mem_image_of_mem F (mem_univ (p,q)))⟩

/-- All observations of the flow are bounded if the whole compact family
survives the horizon. The bound is independent of the threshold. -/
theorem compact_flow_bound (hk : IsCompact K) (hs : ∀ f ∈ K, ExistsThrough α f.val T)
    {Φ : Smooth × Smooth → ℝ} (hc : Continuous Φ) :
    ∃ M : ℝ, ∀ f ∈ K, ∀ B : ℝ, ∀ a b : Icc 0 T,
      Φ (displacementHistory hα hu B hT f (a,b)) ≤ M := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let D (f : K) : domain α T := ⟨f.val, hs f.val f.property⟩
  have hd : Continuous D := continuous_subtypeVal.subtype_mk fun f => hs f.val f.property
  obtain ⟨M,hm⟩ := uniform_eval hd (activeFlow hα hu T) hc
  refine ⟨M, fun f h B a b => ?_⟩
  let g : K := ⟨f,h⟩
  let s := sigma_le hα hu B (D g).val hT.le
  let q : Times T := (physicalTime hα hu B s a,physicalTime hα hu B s b)
  have he : displacementHistory hα hu B hT f (a,b) = activeFlow hα hu T (D g) q :=
    displacementHistory_physical hα hu hT B (D g) a b
  rw [he]
  exact hm g q

/-- A sufficient condition allowing different data, thresholds, and pairs
of times for different bounds. -/
theorem compact_flow_failure (hk : IsCompact K)
    {Φ : Smooth × Smooth → ℝ} (hc : Continuous Φ)
    (h : ∀ M : ℝ, ∃ f ∈ K, ∃ B : ℝ, ∃ a b : Icc 0 T,
      M < Φ (displacementHistory hα hu B hT f (a,b))) :
    ∃ f ∈ K, ∃ R ≤ T, BlowupAt α R (center f.val) := by
  refine Outer.extract (F := Smooth.val) hα hu hT (fun f _ => f.regular) fun hs => ?_
  obtain ⟨M,hM⟩ := compact_flow_bound hα hu hT hk hs hc
  obtain ⟨f,hf,B,a,b,hg⟩ := h M
  exact hg.not_ge (hM f hf B a b)

/-- The terminal physical reading approaches the first failure strictly
from below. This also holds when the horizon equals the lifespan. -/
theorem sigma_tendsto_lifetime (hl : lifetime α f.val = ENNReal.ofReal R) (hr : R ≤ T) :
    Tendsto (fun B => sigma hα hu B f T) atTop (𝓝[<] R) := by
  have hp := ENNReal.ofReal_pos.mp ((maximal hα hu f).positive.trans_eq hl)
  have hlt (B : ℝ) : sigma hα hu B f T < R :=
    (ENNReal.ofReal_lt_ofReal_iff hp).mp ((sigma_mem hα hu B f T).2.trans_eq hl)
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, fun b hb =>
    Eventually.of_forall fun B => (hlt B).trans hb⟩, Eventually.of_forall hlt⟩
  intro b hb
  obtain ⟨s,hbs,hs⟩ := exists_between (max_lt hp hb)
  have hs₀ := (le_max_left _ _).trans_lt hbs
  have h := (maximal hα hu f).solves s hs₀
    (((ENNReal.ofReal_lt_ofReal_iff hp).mpr hs).trans_eq hl.symm)
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image (h.hs_continuous 4).sqrt
  filter_upwards [eventually_ge_atTop A] with B hB
  have hi := (agrees hα hu B h (fun t ht =>
    (hA (mem_image_of_mem _ ht)).trans hB)).1 (right_mem_Icc.mpr hs₀.le)
  have hsb : b < sigma hα hu B f s := by
    rw [hi]
    exact (le_max_right _ _).trans_lt hbs
  exact hsb.trans_le ((sigma_strictMonoOn hα hu B f).monotoneOn hs₀.le
    (hs₀.le.trans (hs.le.trans hr)) (hs.le.trans hr))

variable (hv : α < 2)

theorem terminal_h3_tendsto (hl : lifetime α f.val = ENNReal.ofReal R) (hr : R ≤ T) :
    Tendsto (fun B => Real.sqrt (hsEnergy 3 (fourier (transported hα hv.le B f T))))
      atTop atTop := by
  let D := (4:ℝ)^3 * Wiener.embedding3 α / 2
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (by norm_num) (Wiener.embedding3_nonneg _))
    (by norm_num)
  have hp := ENNReal.ofReal_pos.mp ((maximal hα hv.le f).positive.trans_eq hl)
  have hs := sigma_tendsto_lifetime hα hv.le hl hr
  refine tendsto_atTop.2 fun M => ?_
  have hδ := one_div_pos.mpr
    (mul_pos (add_pos_of_nonneg_of_pos hD one_pos) (zero_lt_one.trans_le (le_max_right M 1)))
  filter_upwards [hs.eventually (Ioo_mem_nhdsLT hp),
    hs.eventually (Ioo_mem_nhdsLT (sub_lt_self R hδ))] with B ht ht'
  let r := sigma hα hv.le B f T
  have hg : D * (R - r) * M < 1 := by
    have hne := mul_nonneg hD (sub_pos.mpr ht.2).le
    have h1 : (D + 1) * (R - r) * max M 1 < 1 := by
      have hb := (lt_div_iff₀ (mul_pos (add_pos_of_nonneg_of_pos hD one_pos)
        (zero_lt_one.trans_le (le_max_right M 1)))).mp
        (show R - r < 1 / ((D + 1) * max M 1) by linarith only [ht'.1])
      linarith only [hb]
    exact ((mul_le_mul_of_nonneg_left (le_max_left M 1) hne).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sub_pos.mpr ht.2).le)
        (zero_le_one.trans (le_max_right M 1)))).trans_lt h1
  exact (lt_of_mul_lt_mul_left (hg.trans_le
    (Wiener.h3_rate hα hv (maximal hα hv.le f) hl (diverges hα hv.le f hl) ⟨ht.1.le,ht.2⟩))
      (mul_nonneg hD (sub_pos.mpr ht.2).le)).le

/-- At a genuine singularity the third derivatives of the inverse map
diverge as the threshold increases. The trial datum is fixed here. -/
theorem terminal_third_tendsto (hl : lifetime α f.val = ENNReal.ofReal R) (hr : R ≤ T) :
    Tendsto (fun B => thirdNorm (terminalBack hα hv.le hT B f)) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨A,hA⟩ := energy_of_third (isCompact_singleton (x := f)) M
  filter_upwards [(terminal_h3_tendsto hα hv hl hr).eventually (eventually_gt_atTop (Real.sqrt A))]
    with B hB
  by_contra! h
  have ha := hA f (mem_singleton f) _ h.le
  rw [terminalBack_transport] at ha
  exact hB.not_ge (Real.sqrt_le_sqrt ha)

/-- A single terminal reading and only third derivatives suffice.
The datum witnessing failure need not be one of the trials. -/
theorem terminal_third_iff (hk : IsCompact K) :
    (∀ M : ℝ, ∃ f ∈ K, ∃ B : ℝ, M < thirdNorm (terminalBack hα hv.le hT B f)) ↔
      ∃ f ∈ K, ∃ R ≤ T, BlowupAt α R (center f.val) := by
  constructor
  · intro h
    refine compact_flow_failure hα hv.le hT hk continuous_thirdNorm fun M => ?_
    obtain ⟨f,hf,B,hB⟩ := h M
    exact ⟨f,hf,B,⟨T,right_mem_Icc.mpr hT.le⟩,⟨0,left_mem_Icc.mpr hT.le⟩,hB⟩
  · rintro ⟨f,hf,R,hr,_,_,hl,_⟩ M
    have hh := (Shift.lifetime_centered α f.val).symm.trans hl
    obtain ⟨B,hB⟩ := ((terminal_third_tendsto hα hT hv hh hr).eventually
      (eventually_gt_atTop M)).exists
    exact ⟨f,hf,B,hB⟩

end Clock
end GsqgSingular
