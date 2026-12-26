/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldPlane
public import GsqgSingular.OldFieldRemainder

@[expose] public section

/-!
# Velocity comparison over an extended plateau

Both the current strip and the older field are evaluated at the
observation point. All radii and amplitudes here are numerical inputs.
The statements allow a far field in a different moving frame and a
nonzero error in the central gradient.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace GsqgSingular.OldField
open MovingFrame Synthesis PV Causal.Exterior
open PV.Convolution (exteriorVelocity)

variable {α δ Δ d ν ρ H R L a ε η A B C : ℝ} {e p x : Point} {U V : Point → Point}
  {S : Finset ℕ} {g : ℕ → Field} {f G W : Field} {r b l : ℕ → ℝ} {u : ℕ → Point}
  {M : Mat}

/-- The strip is constant on a long rectangle in the scaled plane. -/
def Plateau (L : ℝ) (f : Field) : Prop :=
  ∀ z : Point, |z.1| ≤ L → |z.2| ≤ 1/2 → f z = 1

theorem Plateau.flat (h : Plateau L f) (hx : |x.1| + 1/4 ≤ L) (hy : |x.2| ≤ 1/4) :
    Flat f x := by
  intro y hxy
  have hh := (norm_le_radius _).trans hxy
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hh
  refine (h y ?_ ?_).trans (h x (by linarith) (by linarith)).symm
  · linarith only [hh.1,hx,abs_sub_abs_le_abs_sub y.1 x.1]
  · linarith only [hh.2,hy,abs_sub_abs_le_abs_sub y.2 x.2]

theorem Plateau.physical (h : Plateau L (f ∘ ⇑(δ • rotation e : Mat))) (hδ : 0 < δ)
    (he : dot e e = 1) (hx : x ∈ rectangle e (δ*L) (δ/2)) : f x = 1 := by
  let z := δ⁻¹ • transpose e x
  have hz : (δ • rotation e) z = x := by
    rw [mat_smul_apply,show z = δ⁻¹ • transpose e x from rfl,map_smul,rotation_transpose he,
      smul_inv_smul₀ hδ.ne']
  have h₁ : |z.1| ≤ L := by
    simp only [z, Prod.smul_fst,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hδ)]
    exact (inv_mul_le_iff₀ hδ).mpr hx.1
  have h₂ : |z.2| ≤ 1/2 := by
    simp only [z, Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hδ)]
    exact (inv_mul_le_iff₀ hδ).mpr (hx.2.trans_eq (by ring))
  exact (congrArg f hz).symm.trans (h z h₁ h₂)

/-- Construct the older scalar data using only the individual normalized
profiles and the amplitude and rate bounds. -/
theorem layers_of_profiles {q : ℕ → Field} {a : ℕ → ℝ} (hρ : 0 < ρ)
    (hH : 0 ≤ H) (hs : (∑ j ∈ S, b j) ≤ H) (hr : ∀ j ∈ S, ρ ≤ r j)
    (hu : ∀ j ∈ S, dot (u j) (u j) = 1) (hl : ∀ j ∈ S, 1/2 ≤ l j)
    (hq : ∀ j ∈ S, SmoothPeriodic (q j)) (he : ∀ j ∈ S, ∀ y, q j (-y) = q j y)
    (hbound : ∀ j ∈ S, ∀ y, |q j y| ≤ 1) (ha : ∀ j ∈ S, |a j| ≤ b j * (r j)^α)
    (hp : ∀ j ∈ S, Plateau (l j) (q j ∘ ⇑(r j • rotation (u j) : Mat))) :
    Layers α ρ H S (fun j => a j • q j) r b (fun j => r j * l j) u := by
  refine ⟨hρ,hH,hs,hr,hu,?_,?_,?_,?_,?_⟩
  · intro j hj
    have h := hρ.trans_le (hr j hj)
    exact (show r j/2 = r j * (1/2) by ring).le.trans (mul_le_mul_of_nonneg_left (hl j hj) h.le)
  · intro j hj
    exact ⟨contDiff_const.mul (hq j hj).1,fun y k =>
      congrArg (fun t => a j * t) ((hq j hj).2 y k)⟩
  · intro j hj y
    exact congrArg (fun t => a j * t) (he j hj y)
  · intro j hj y
    change |a j * q j y| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hbound j hj y)).trans (ha j hj)
  · intro j hj y hy
    have h := hρ.trans_le (hr j hj)
    have h₀ := (hp j hj) 0 (by simp; linarith [hl j hj]) (by simp)
    rw [Function.comp_apply,map_zero] at h₀
    change a j * q j y = a j * q j 0
    rw [(hp j hj).physical h (hu j hj) hy,h₀]

/-- The target strip and the comparison profile in its moving plane.
The squared error is the unnormalized plane integral. -/
structure Profile (δ L ε : ℝ) (e : Point) (f W : Field) : Prop where
  scale : 0 < δ
  length : 4 ≤ L
  tolerance : 0 < ε
  unit : dot e e = 1
  smooth : SmoothPeriodic f
  bounded : ∀ z, |f z| ≤ 1
  measurable : Measurable W
  bound : ∀ z, |W z| ≤ 1
  plateau : Plateau L (f ∘ ⇑(δ • rotation e : Mat))
  model : Plateau L W
  error : (∫ z in Metric.closedBall (0 : Point) L,
    (f ((δ • rotation e) z) - W z)^2) ≤ ε^2

theorem Profile.window (h : Profile δ L ε e f W) (hx : ‖x‖ ≤ L/2) :
    Window 1 (L/4) ε (f ∘ ⇑(δ • rotation e : Mat)) W (Metric.closedBall 0 L) x := by
  have hl := h.length
  exact Window.box (h.smooth.1.continuous.comp (δ • rotation e).continuous).measurable
    h.measurable (fun _ => h.bounded _) h.bound (by linarith) h.tolerance h.error (by linarith)

theorem profile_bound (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ L ε a : ℝ} {e x : Point} {f W : Field}, Profile δ L ε e f W →
      0 ≤ a → ‖x‖ ≤ L/2 → |x.2| ≤ 1/4 →
      let ν := a * δ^(-α)
      let U := scaled δ e 0 (a • velocity α f)
      let E := ν * C * (ε + L^(1-α))
      ‖U x - ν • planeVelocity α W x‖ ≤ E ∧
      ‖fderiv ℝ U x - ν • fderiv ℝ (planeVelocity α W) x‖ ≤ E := by
  obtain ⟨C,hC,hc⟩ := physical_estimate ha hb
  let K := farMass α (1/4)
  have hk : 0 < K := farMass_pos ha (by norm_num)
  refine ⟨2*C*(1+K),by positivity,?_⟩
  intro δ L ε a e x f W h hd hx hy ν U E
  have hl := h.length
  have hL : 0 < L := by linarith
  have hν : 0 ≤ ν := mul_nonneg hd (Real.rpow_nonneg h.scale.le _)
  have hx' : |x.1| + 1/4 ≤ L := by
    have hh := (norm_fst_le x).trans hx
    rw [Real.norm_eq_abs] at hh
    linarith
  have ht : farMass α (L/4) = K * L^(1-α) := by
    rw [show L/4 = (1/4)*L by ring,farMass,Real.mul_rpow (by norm_num) hL.le]
    unfold K farMass
    ring
  obtain ⟨h₀,h₁⟩ := hc h.scale hd h.unit h.smooth (h.window hx) (by linarith)
    (h.plateau.flat hx' hy) (h.model.flat hx' hy)
  have hp : ν * (C * (2*ε + 2*1*farMass α (L/4))) ≤ E := by
    rw [ht]
    have hε := h.tolerance
    unfold E
    nlinarith only [show 0 ≤ ν*C*K*ε by positivity,show 0 ≤ ν*C*L^(1-α) by positivity]
  rw [fderiv_const_smul_field,Pi.smul_apply] at h₁
  exact ⟨h₀.trans hp,h₁.trans hp⟩

/-- The complete comparison with the uncut plane velocity. The same
constant works throughout the large horizontal observation window.
The strip contribution carries precisely its physical rate ν. -/
theorem plateau_comparison (ha : 1 < α) (hb : α < 2) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧
    ∀ {δ Δ d ν ρ H R L a ε η : ℝ} {e p x : Point} {M : Mat} {S : Finset ℕ}
      {g : ℕ → Field} {r b l : ℕ → ℝ} {u : ℕ → Point} {f G W : Field},
      Layers α ρ H S g r b l u → 0 < R → 0 < Δ → 0 < d →
      dot p p = 1 → Measurable G → (∀ y, |G y| ≤ ν*Δ^α) →
      (∀ y, G (-y) = G y) → 4*δ*R ≤ ρ/4 → ‖fderiv ℝ (old α S g) 0 - M‖ ≤ η →
      Profile δ L ε e f W → 0 ≤ a → x ∈ box R → ‖x‖ ≤ L/2 → |x.2| ≤ 1/4 →
      let Y := exteriorVelocity α (Δ*d) (transpose p) G
      let V := scaled δ e M (old α S g + a • velocity α f + Y)
      let μ := a * δ^(-α)
      let E := 4*η + A*H*R*(δ/ρ) + B*ν*d^(-α)
      let F := μ * C * (ε + L^(1-α))
      ‖V x - μ • planeVelocity α W x‖ ≤ E * ‖x‖ + F ∧
      ‖fderiv ℝ V x - μ • fderiv ℝ (planeVelocity α W) x‖ ≤ E + F := by
  obtain ⟨A,B,hA,hB,hg⟩ := background_estimate ha hb
  obtain ⟨C,hC,hc⟩ := profile_bound ha hb
  refine ⟨A,B,C,hA,hB,hC,?_⟩
  intro δ Δ d ν ρ H R L a ε η e p x M S g r b l u f G W h hr hΔ hd hp hG hν ho hbox hM
    hf h₀ hx hL hy Y V μ E F
  let U := scaled δ e 0 (a • velocity α f)
  let P := background α δ Δ d e p M S g G
  have hV : V = P + U := by
    unfold V P U background Y
    rw [add_right_comm,scaled_split]
  obtain ⟨hP,_,hP'⟩ := hg h hr hf.scale hΔ hd hf.unit hp hG hν ho hbox hM
  obtain ⟨h₁,h₂⟩ := hP' x hx
  obtain ⟨h₃,h₄⟩ := hc hf h₀ hL hy
  have hU : ContDiff ℝ ∞ U :=
    scaled_smooth (contDiff_const.smul (velocity_smooth hb.le hf.smooth)) _ _ _
  rw [hV]
  refine ⟨?_,gradient_compare hP hU x h₁ h₄⟩
  rw [Pi.add_apply,add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add h₂ h₃)

end GsqgSingular.OldField
end
