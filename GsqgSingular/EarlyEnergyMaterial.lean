/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyGlue
public import GsqgSingular.BareGlueOne

@[expose] public section

/-!
# The true material derivatives used in the gluing estimate

The agreement of young velocities is needed only in the local frame
and off the central plateau. The slow profile has its own material
residual, controlled by the same old velocity comparison.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff Topology
namespace GsqgSingular.EarlyEnergy.Stream
open BareGlue (material accurate Track JetBound)
open StripTimes (q width)
open PacketBudget (boxSize)
open UniformDecay (time)
open GlobalEnergy (step jet shifted)

variable {p : Tuning} {s : Stream} {l S t τ T R : ℝ} {g b : Field}
  {W : Path} {V Y : Velocity} {Y₁ : Point → Point} {i : ℕ}

def wind (s : Stream) (V : Velocity) (t : ℝ) :=
  EarlyProfile.affine s.χ s.shear t + V t

def slowTime (s : Stream) (p : Tuning) (l : ℝ) :=
  EarlyProfile.rightHandSide (EarlyProfile.affine s.χ s.shear +
    EarlyProfile.background p.α (p.d l) s.ν s.Wb s.O) s.Wb

theorem residual_material (s : Stream) (p : Tuning) (l : ℝ)
    (W : Path) (V Y : Velocity) (t : ℝ) :
    s.residual p l W V Y t =
      material p.α (p.d l) (s.ν t) (s.wind V t + Y t) (W t) (s.dt p l W t) := by
  funext x
  simp only [residual,Input.residual,sample,material,BareGlue.advect,wind,EarlyProfile.affine,
    Pi.add_apply,Pi.smul_apply]
  congr 2
  abel

theorem within_strip (hR : 2*R ≤ boxSize p.α l)
    {x : Point} (hx : ‖x‖ ≤ 2*R) : x ∈ strip (boxSize p.α l) := by
  have h := norm_fst_le x
  rw [Real.norm_eq_abs] at h
  exact h.trans (hx.trans hR)

theorem EarlyBounds.material (h : s.EarlyBounds p l S W i)
    (hw : s.Solution p l S g W) (hi : 6 ≤ i)
    (ht : t ∈ Icc 0 S) (hc : s.ComparisonAt p l t V Y i)
    (hR : 0 < R) (hr : 2*R ≤ boxSize p.α l)
    (hu : ContDiff ℝ (6:ℕ) (s.wind V t + Y₁))
    (hy : ∀ x, ‖x‖ ≤ 3*R → 1/2 ≤ |x.2| → Y₁ x = Y t x) :
    accurate p.α (p.d l) (s.ν t) R (p.M l) (s.wind V t + Y₁) (W t) (s.dt p l W t) := by
  have hm := p.order
  have ha := hw.track.lower hm
  refine ⟨BareGlue.material_regular p.lower p.upper (PacketBudget.radius_pos _ _ _)
    (ha.value ht) (ha.rate ht) hu _,?_⟩
  have he := (h.residual _ ht V Y hc).1
  rw [residual_material] at he
  refine JetBound.congr (f := BareGlue.material p.α (p.d l) (s.ν t)
    (s.wind V t + Y t) (W t) (s.dt p l W t)) ?_ ?_
  · intro w hlen x hx
    exact ((he.point x (within_strip (p := p) hr hx)).bound w (hlen.trans hi)).trans
      (Real.exp_le_exp.mpr (by linarith only [p.M₁ l]))
  intro x hx
  exact BareGlue.material_plateau (by linarith : ‖x‖ < 3*R) hy
    (fun y _ hy' => h.plateau ht y hy') _ _ _ _ _

theorem EarlyBounds.material_on (h : s.EarlyBounds p l S W i)
    (hw : s.Solution p l S g W) (hi : 6 ≤ i)
    (hτ : 0 ≤ τ) (hs : T+τ ≤ S) (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hc : s.ComparisonAt p l (t+τ) V Y i)
    (hR : 0 < R) (hr : 2*R ≤ boxSize p.α l)
    (hu : ContDiff ℝ (6:ℕ) (s.wind V (t+τ) + Y₁))
    (hy : ∀ x, ‖x‖ ≤ 3*R → 1/2 ≤ |x.2| → Y₁ x = Y (t+τ) x) :
    accurate p.α (p.d l) (s.ν (t+τ)) R (p.M l) (s.wind V (t+τ) + Y₁)
      (W (t+τ)) (time T (shifted τ W) t) := by
  rw [hw.rate_on hτ hs hT ht]
  exact h.material hw hi (GlobalEnergy.shift_mem hτ hs ht) hc hR hr hu hy

theorem slow_material (s : Stream) (p : Tuning) (l : ℝ) (V : Velocity) (t : ℝ) :
    material p.α (p.d l) (s.ν t) (s.wind V t) (s.Wb t) (s.slowTime p l t) =
      coord (V t-s.O t) false * step 1 false (s.Wb t) +
      coord (V t-s.O t) true * step 1 true (s.Wb t) := by
  funext x
  rw [material,Pi.add_apply,BareGlue.advect,slowTime,EarlyProfile.rightHandSide,
    neg_add_eq_sub,← map_sub]
  have he : (s.wind V t + s.ν t • EarlyKernel.Kd p.α (p.d l) (s.Wb t)) x -
      (EarlyProfile.affine s.χ s.shear +
        EarlyProfile.background p.α (p.d l) s.ν s.Wb s.O) t x = (V t-s.O t) x := by
    simp only [wind,EarlyProfile.background,Pi.add_apply,Pi.sub_apply]
    abel
  rw [he,Input.dot]
  rfl

theorem material_room (p : Tuning) :
    ∀ᶠ l : ℝ in atTop, 128*p.D ≤ exp (1000*p.M l) := by
  filter_upwards [(PacketBudget.tendsto_mass (zero_lt_one.trans_le p.mass)).eventually_ge_atTop
    (128*p.D)] with l h
  change 128*p.D ≤ p.M l at h
  exact (show 128*p.D ≤ 1000*p.M l+1 by linarith only [h,p.M₁ l]).trans (add_one_le_exp _)

theorem Slow.time (h : s.Slow p l S) (hS : 0 < S) (ht : t ∈ Icc 0 S) :
    time S s.Wb t = s.slowTime p l t := by
  funext x
  exact (h.slowEq t ht x).derivWithin (uniqueDiffOn_Icc hS _ ht)

theorem Slow.material (h : s.Slow p l S) (ht : t ∈ Icc 0 S)
    (hi : 6 ≤ i) (hc : s.ComparisonAt p l t V Y i)
    (hm : 128*p.D ≤ exp (1000*p.M l)) (hr : 2*R ≤ boxSize p.α l)
    (hu : ContDiff ℝ (6:ℕ) (s.wind V t))
    (hb : ContDiff ℝ (6:ℕ) b) (he : b = s.slowTime p l t) :
    accurate p.α (p.d l) (s.ν t) R (p.M l) (s.wind V t) (s.Wb t) b := by
  have hp := p.order
  have hf : Cb 7 (s.Wb t) p.D :=
    ⟨(h.slow.1 _ ht).of_le (by exact_mod_cast (by omega : 7 ≤ p.m+1+1)),
      p.slow₀,fun w hw => h.slowBound t ht w (by omega)⟩
  refine ⟨BareGlue.material_regular p.lower p.upper (PacketBudget.radius_pos _ _ _)
    hf.reg hb hu _,?_⟩
  rw [he,slow_material]
  intro w hw x hx
  by_cases hx' : band x
  · have H (j : Bool) := hc.old x (within_strip (p := p) hr hx) hx' j
    have HH (j : Bool) : AtPoint 6 x (coord (V t-s.O t) j) (exp (-50000*p.M l)) :=
      ⟨(H j).reg.of_le (by exact_mod_cast hi),(H j).nonneg,
        fun v hv => (H j).bound v (hv.trans hi)⟩
    have H₁ (j : Bool) := (HH j).times ((hf.step j).atPoint x)
    refine (((H₁ false).plus (H₁ true)).bound w hw).trans ?_
    refine le_trans (b := 128*p.D*exp (-50000*p.M l)) (by ring_nf; exact le_rfl) ?_
    refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [p.M₁ l])
  have hW : EarlyProfile.Margins (s.Wb t) :=
    ⟨h.slowOne t ht,fun y hy => h.slowZero t ht y (by linarith)⟩
  apply (AtPoint.vanish (m := 6) _ (exp_pos _).le).bound w hw
  filter_upwards [not_band_open hx'] with y hy
  simp [step,outside_gradient hW hy]

end GsqgSingular.EarlyEnergy.Stream
