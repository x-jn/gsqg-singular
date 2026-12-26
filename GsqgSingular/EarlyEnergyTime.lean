/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyRate
public import GsqgSingular.EarlyEnergyPhase
public import GsqgSingular.EarlyEnergyMixed
public import GsqgSingular.EarlyEnergyParts

@[expose] public section

/-!
# Differentiating the time-dependent mass

All integrations take place on the compact slab supplied by the flow,
independently of its size. The coefficient fields themselves may grow.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
namespace GsqgSingular.EarlyEnergy
open EarlyProfile (Spatial CompactSlab)
open GlobalEnergy (Word step axis jet indices)

variable {T t b d : ℝ} {u v Ω F : Path} {m : ℕ} {w : Word}

theorem support_slab (hu : CompactSlab T u) (w : Word) :
    ∃ K, IsCompact K ∧ ∀ s ∈ Icc 0 T, tsupport (pathJet w u s) ⊆ K := by
  obtain ⟨K,hK,h⟩ := hu
  exact ⟨K,hK,fun s hs => (GlobalEnergy.jet_support 1 w (u s)).trans
    (closure_minimal (h s hs) hK.isClosed)⟩

theorem slab_compact (hu : CompactSlab T u) (ht : t ∈ Icc 0 T) :
    HasCompactSupport (u t) := by
  obtain ⟨K,hK,h⟩ := hu
  exact HasCompactSupport.of_support_subset_isCompact hK (h _ ht)

theorem area_continuous (hu : Spatial T m u) (hs : CompactSlab T u)
    (hw : w.length ≤ m) (hΩ : Joint T Ω) :
    ContinuousOn (fun s => area (Ω s * jet 1 w (u s))) (Icc 0 T) := by
  obtain ⟨K,hK,h⟩ := support_slab hs w
  have hj := joint_jet hu hw
  let H := fun (s : ℝ) (x : Point) => (Ω s x * pathJet w u s x)^2
  have hc : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ K) :=
    ((hΩ.mul hj).pow 2).mono (prod_mono_right (subset_univ K))
  refine (compact_continuous hK hc).congr ?_
  intro r hr
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)).symm
  have he : pathJet w u r x = 0 :=
    Classical.byContradiction fun hg => hx (h _ hr (subset_tsupport _ hg))
  change (Ω r x * pathJet w u r x)^2 = 0
  rw [he, mul_zero, sq, zero_mul]

theorem area_deriv (hu : Spatial T m u) (hv : Spatial T m v) (hs : CompactSlab T u)
    (he : ∀ s ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => u r x) (v s x) (Icc 0 T) s)
    (hw : w.length ≤ m) (hΩ : Joint T Ω) (hF : Joint T F)
    (hD : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => Ω r x) (Ω s x * F s x) s)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => area (Ω r * jet 1 w (u r)))
      (2 * wpair (Ω t) (jet 1 w (u t))
        (jet 1 w (v t) + F t * jet 1 w (u t))) t := by
  obtain ⟨K,hK,h⟩ := support_slab hs w
  have hj := joint_jet hu hw
  have hk := joint_jet hv hw
  let H := fun (s : ℝ) (x : Point) => (Ω s x * pathJet w u s x)^2
  let D := fun (s : ℝ) (x : Point) =>
    2 * (Ω s x * pathJet w u s x *
      (Ω s x * (pathJet w v s x + F s x * pathJet w u s x)))
  have hc : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ K) :=
    ((hΩ.mul hj).pow 2).mono (prod_mono_right (subset_univ K))
  have hd : ContinuousOn (Function.uncurry D) (Icc 0 T ×ˢ K) :=
    (continuousOn_const.mul ((hΩ.mul hj).mul
      (hΩ.mul (hk.add (hF.mul hj))))).mono (prod_mono_right (subset_univ K))
  have hz {s x} (hr : s ∈ Icc 0 T) (hx : x ∉ K) : pathJet w u s x = 0 :=
    Classical.byContradiction fun hg => hx (h _ hr (subset_tsupport _ hg))
  have hdt := compact_deriv hK hc hd (fun s hs x _ => by
    refine (((hD s hs x).mul (jet_time hu hv he hw s hs x)).pow 2).congr_deriv ?_
    simp only [D, pathJet, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring) ht
  refine (hdt.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)).symm
    change (Ω r x * pathJet w u r x)^2 = 0
    rw [hz hr hx, mul_zero, sq, zero_mul]
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := D t)
      (fun x hx => by simp [D, hz (Ioo_subset_Icc_self ht) hx]), integral_const_mul]
    rfl

namespace Clock

variable (c : Clock)

def weight (b d : ℝ) (t : ℝ) : Field := exponential b d (c.K t)
def φt (b d : ℝ) (t : ℝ) : Field := phaseTime b d (c.K t) (c.dotK t)

def square (b d : ℝ) (m : ℕ) (u : Path) (t : ℝ) :=
  sumArea m (c.weight b d t) (u t) (c.p t) (c.h t)

def piece (b d : ℝ) (u : Path) (w : Word) (t : ℝ) :=
  weightedArea (c.weight b d t) (u t) (c.p t) (c.h t) w

def halfRate (b d : ℝ) (u v : Path) (w : Word) (t : ℝ) :=
  logRate (c.χ t) (c.gain t) w * c.piece b d u w t +
    wt (c.p t) (c.h t) w ^ 2 * wpair (c.weight b d t) (jet 1 w (u t))
      (jet 1 w (v t) + c.φt b d t * jet 1 w (u t))

theorem speedK (ht : t ∈ Icc 0 c.T) : 0 < c.K t := zero_lt_one.trans_le (c.K_low ht)

theorem dotK_cont : ContinuousOn c.dotK (Icc 0 c.T) :=
  ((continuousOn_const.mul c.chi).mul c.K_cont).sub (c.cont.mul c.speed_cont)

theorem jointΩ (b d : ℝ) : Joint c.T (c.weight b d) := by
  have hk : ContinuousOn (fun z : ℝ × Point => c.K z.1) (Icc 0 c.T ×ˢ univ) :=
    c.K_cont.comp continuousOn_fst fun _ hz => hz.1
  exact Real.continuous_exp.comp_continuousOn ((phase_reg b d).continuous.comp_continuousOn
    (continuous_snd.fst.continuousOn.div hk (fun _ hz => (c.speedK hz.1).ne')))

theorem jointφt (b d : ℝ) : Joint c.T (c.φt b d) := by
  have hk : ContinuousOn (fun z : ℝ × Point => c.K z.1) (Icc 0 c.T ×ˢ univ) :=
    c.K_cont.comp continuousOn_fst fun _ hz => hz.1
  have hd : ContinuousOn (fun z : ℝ × Point => c.dotK z.1) (Icc 0 c.T ×ˢ univ) :=
    c.dotK_cont.comp continuousOn_fst fun _ hz => hz.1
  have hx : ContinuousOn (fun z : ℝ × Point => z.2.1) (Icc 0 c.T ×ˢ univ) :=
    continuous_snd.fst.continuousOn
  exact ((slope_cont b d).comp_continuousOn
    (hx.div hk (fun _ hz => (c.speedK hz.1).ne'))).mul
    ((hx.mul hd).neg.div (hk.pow 2) (fun _ hz => (sq_pos_of_pos (c.speedK hz.1)).ne'))


theorem piece_cont (hu : Spatial c.T m u) (hs : CompactSlab c.T u)
    (hw : w.length ≤ m) (b d : ℝ) :
    ContinuousOn (c.piece b d u w) (Icc 0 c.T) :=
  ((c.wt_cont w).pow 2).mul (area_continuous hu hs hw (c.jointΩ b d))

theorem piece_deriv (hu : Spatial c.T m u) (hv : Spatial c.T m v)
    (hs : CompactSlab c.T u)
    (he : ∀ s ∈ Icc 0 c.T, ∀ x, HasDerivWithinAt (fun r => u r x) (v s x) (Icc 0 c.T) s)
    (hw : w.length ≤ m) (ht : t ∈ Ioo 0 c.T) (b d : ℝ) :
    HasDerivAt (c.piece b d u w) (2 * c.halfRate b d u v w t) t := by
  have ht' := Ioo_subset_Icc_self ht
  have hA := area_deriv hu hv hs he hw (c.jointΩ b d) (c.jointφt b d)
    (fun r hr => exponential_time (c.K_deriv hr) (c.speedK (Ioo_subset_Icc_self hr)) b d) ht
  have hW := weight_rate (c.pos _ ht') (c.h_pos ht') (c.deriv t ht) (c.h_deriv ht) w
  refine (hW.mul hA).congr_deriv ?_
  unfold halfRate piece weightedArea
  ring

theorem square_cont (hu : Spatial c.T m u) (hs : CompactSlab c.T u) (b d : ℝ) :
    ContinuousOn (c.square b d m u) (Icc 0 c.T) :=
  continuousOn_finsetSum _ (fun _ hw => c.piece_cont hu hs (GlobalEnergy.indices_length hw) b d)

theorem square_deriv (hu : Spatial c.T m u) (hv : Spatial c.T m v)
    (hs : CompactSlab c.T u)
    (he : ∀ s ∈ Icc 0 c.T, ∀ x, HasDerivWithinAt (fun r => u r x) (v s x) (Icc 0 c.T) s)
    (ht : t ∈ Ioo 0 c.T) (b d : ℝ) :
    HasDerivAt (c.square b d m u)
      (2 * ∑ w ∈ indices m, c.halfRate b d u v w t) t := by
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum (u := indices m) (A := c.piece b d u)
    (fun w hw => c.piece_deriv hu hv hs he (GlobalEnergy.indices_length hw) ht b d)

end Clock

end GsqgSingular.EarlyEnergy
