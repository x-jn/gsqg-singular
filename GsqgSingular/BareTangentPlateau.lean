/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentExtension
public import GsqgSingular.BareTangentUniform
public import GsqgSingular.BareTangentCentral

@[expose] public section

/-!
# The unmodulated physical plateau on a recovered trial

The zeroth-order part of (H3) suffices to keep all backwards central
paths in the initial constant region. The base threshold is independent
of the number of rows and the prefix.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.BareTangent

open MovingFrame Scales FrameChain LayerScale TorusFlow
open Causal.Observed (matrix)
open OldField (rowVelocity PlateauPrefix)
open Band (Bump)

variable {α e c : ℝ} {φ : ℝ → ℝ}

theorem eventually_plateau (ha : 1 < α) (hu : α < 2) (hφ : Bump e φ) (he : e ≤ 1/10)
    (hc : 0 < c) (C C' floor : ℝ) :
    ∀ᶠ b : ℝ in atTop,
      ∀ first : ℝ, 0 < first → L b 0 ^ (-floor) ≤ first ^ α →
      ∀ (W : ℕ → Schauder.Window) (z : TrialUpdate.Trials W α b first c C)
        (B : ℝ) (n : ℕ) (y : ℕ → Stage b) {c' R S : ℝ},
        Growth b c' C' n (lengths y) →
        (∀ j ≤ n, Schauder.amplitude z j = LayerScale.amplitude α b first (lengths y) j) →
        S ≤ T b → 1 ≤ R → ∀ i ≤ n,
        PlateauPrefix ha hu B n z y i R S →
        (∀ t ∈ Icc 0 S, (y i).M t = matrix ha hu.le B (T_pos b) n z i t) →
        let F := (y i).F
        let q := Q b (i+1)
        let D := exp (α/100 * √(L b i))
        let r := D*q^1000
        ∀ {K : Parameters} {u : Regular S (rowVelocity ha hu B n z y i)}
          {a : ℝ} {m : ℕ} {A : Set Point} {P : Path},
          bareEstimate K u a q m (seed φ (w b i) r) A P →
          ∀ (t : Icc 0 S) (x : Point), |x.1| ≤ 4*D → |x.2| ≤ 1/2 →
            F.pull (w b i) P t x = 1 := by
  obtain ⟨L₀,hL₀,hExt⟩ := eventually_exterior ha hu hc C C' floor
  filter_upwards [hExt,eventually_size ha hu,central_decay ha hL₀]
    with b hext hsize hdecay
  intro first hf hfloor W z B n y c' R S hg heq hS hR i hi hp hM F q D r K u a m A P hbare
  obtain ⟨hq,hr,hs,hT⟩ := hsize i
  have ht : S ≤ q := hS.trans hT
  have hD : 1 ≤ D := one_le_exp (by have := zero_lt_one.trans ha; positivity)
  let η := D ^ (-(α-1)/2) * L₀
  have hη : 0 ≤ η := by
    have := zero_lt_one.trans_le hD
    unfold η
    positivity
  have hsmall : η*S ≤ 1/10 :=
    (mul_le_mul_of_nonneg_left ht hη).trans (hdecay i)
  have hext' (s : ℝ) (hst : s ∈ Icc 0 S) :=
    hext first hf hfloor W z B n y hg heq hS hR i hi hp s hst (hM s hst)
  have hratio : ∀ v ∈ Icc 0 S, ∀ s ∈ Icc v S, F.g v ≤ 2*F.g s :=
    fun v hv s hst => hg.ratio i hi v s hv.1 hst.1 (hst.2.trans hS)
  have hroom : 16*D + 4*(q^4+η)*S ≤ r/2 :=
    central_room hq hD u.positive.le ht le_rfl hsmall
  exact hbare.central_plateau hφ he F hS (w_pos b i) hr hs hratio
    (by positivity : 0 ≤ q^4) hη hsmall hroom
    (fun s hst => (hext' s hst).1)
    (fun s hst => exterior_value (hext' s hst).2 (by linarith only [hr]))

end GsqgSingular.BareTangent
