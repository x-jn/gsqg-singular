/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentPath
public import GsqgSingular.GlobalEnergyFrame
public import GsqgSingular.GlobalEnergyTransport

@[expose] public section

/-!
# Exact initial agreement on the interior of the moving chart

The statement is local at every point of the closed half-radius box.
It includes the boundary and therefore transfers derivatives there.
-/

noncomputable section
open Real Set Filter
open scoped Topology
namespace GsqgSingular.BareTangent

open Scales FrameChain
open Band (Bump)
open GlobalEnergy (jet Word jet_local)

variable {e α w₀ r : ℝ} {φ : ℝ → ℝ} {x : Point}

theorem seed_agrees (hφ : Bump e φ) (he : e ≤ 1/10)
    (hw : 0 < w₀) (hr : 2 ≤ r) (hs : w₀*r ≤ 1)
    (hx : ‖x‖ ≤ r/2) :
    (fun z : Point => seed φ w₀ r (w₀ • z)) =ᶠ[𝓝 x] (fun z => Band.b φ z.2) := by
  have hr' : 0 < r := by linarith only [hr]
  have hx' : ‖x‖ < 3/5*r := by linarith only [hx,hr]
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx')] with z hz
  change ‖z‖ < 3/5*r at hz
  have hz' : ‖w₀ • z‖ < π+1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hw]
    have h₀ : ‖z‖ ≤ r := by linarith only [hz,hr]
    exact ((mul_le_mul_of_nonneg_left h₀ hw.le).trans hs).trans_lt (by linarith [pi_pos])
  change seed φ w₀ r (w₀ • z) = Band.b φ z.2
  rw [seed,fold_cell (patch_small hφ he hw hr hs) hz',patch_eq]
  change cutoff (w₀*z.1/(w₀*r)) * Band.b φ (w₀*z.2/w₀) = Band.b φ z.2
  rw [mul_div_mul_left _ _ hw.ne',mul_div_cancel_left₀ _ hw.ne']
  have h₁ : |z.1| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le z
  rw [cutoff_one (by
    rw [abs_div,abs_of_pos hr',div_le_iff₀ hr']
    exact h₁.trans hz.le), one_mul]

theorem large_interior {D q : ℝ} (hD : 0 < D) (hq : 4 ≤ q) :
    D*q^999 ≤ (D*q^1000)/2 := by
  rw [le_div_iff₀ (by norm_num)]
  have hq' : 0 < q := by linarith only [hq]
  exact (mul_le_mul_of_nonneg_left (by linarith only [hq] : (2:ℝ) ≤ q)
    (by positivity : 0 ≤ D*q^999)).trans_eq (by ring)

theorem eventually_interior (ha : 1 < α) (hu : α < 2)
    (hφ : Bump e φ) (he : e ≤ 1/10) :
    ∀ᶠ b : ℝ in atTop, ∀ {Ω : ℕ → Schauder.Window} {first c C : ℝ}
      (m : ℕ) (B : ℝ) (n : ℕ) (z : TrialUpdate.Trials Ω α b first c C)
      (y : ℕ → Stage b) {i : ℕ} (hi : i ≤ n) {S : ℝ} (h₀ : 0 < S) (hS : S ≤ T b),
      let P := barePath ha hu φ m B n z y hi h₀ hS
      let q := Q b (i+1)
      let D := exp (α/100 * √(L b i))
      ∀ x : Point, ‖x‖ ≤ D*q^999 →
        (P 0 ∘ (y i).F.A (w b i) 0) =ᶠ[𝓝 x] (fun z => Band.b φ z.2) := by
  filter_upwards [eventually_size ha hu] with b hb
  intro Ω first c C m B n z y i hi S h₀ hS P q D x hx
  obtain ⟨hq,hr,hs,_⟩ := hb i
  have hD : 0 < D := exp_pos _
  have h := seed_agrees hφ he (w_pos b i) hr hs (hx.trans (large_interior hD hq))
  filter_upwards [h] with u hu'
  rw [Function.comp_apply, MovingFrame.Frame.A_zero]
  change barePath ha hu φ m B n z y hi h₀ hS 0 _ = _
  rw [barePath_zero]
  exact hu'

theorem interior_jet {P W : Field} (hx : P =ᶠ[𝓝 x] (fun z => Band.b φ z.2))
    (hW : W = fun z : Point => Band.b φ z.2) (δ : ℝ) (u : Word) :
    jet δ u (P-W) x = 0 := by
  have hh : P-W =ᶠ[𝓝 x] (0 : Field) := by
    filter_upwards [hx] with z hz
    exact sub_eq_zero.mpr (hz.trans (congrFun hW z).symm)
  exact (jet_local hh δ u).trans (congrFun (GlobalEnergy.jet_zero δ u) x)

end GsqgSingular.BareTangent
