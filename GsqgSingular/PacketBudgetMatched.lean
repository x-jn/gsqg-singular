/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetResidualWork
public import GsqgSingular.PacketBudgetMotion
public import GsqgSingular.LateGraphOperator
public import GsqgSingular.LateGraphUniform

@[expose] public section

/-!
# The kernel, mask and moving weights of a common packet

All upper bounds in the cutoff estimate are chosen before the schedule.
The last two smallness conditions below are the plain-norm conditions
for the actual localized and frozen fields.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet StripTimes Filter
open LateGraph (Motion Moving CutBound eta)
open LateGraph.Moving.Stretch (finiteKernel)
open PreparedYoung.Packet (series)
open Carrier.Lift.Allowance (shellPath)
open LateStart (localized pureWave pureTail)
open PV.Convolution (taper)
open Propagator (StripProfile signedProfile)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1350000

variable {l α ε H C E c Q R ω : ℝ} {m p : ℕ} {φ : ℝ → ℝ} {Z : Carrier.Coeff}

theorem match_kernel (w : StripProfile α ε φ) (hm : 0 < m)
    (hQ : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    {χ : ℝ → ℝ} (hχ : GraphKernel.Window χ) (d : ℝ) :
    KernelMatch (finiteKernel (LateGraph.Moving.Stretch.data w hm hQ) hχ d) χ d α φ :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem cut_uniform (ha : 1 < α) (hu : α < 2)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hR : 0 < R) :
    ∃ (B : ℕ → ℝ) (v : ℝ), (∀ m, 0 < B m) ∧ 0 < v ∧
    ∀ᶠ l : ℝ in atTop, 8 ≤ radius α 20 l ∧
      ∀ P : Moving, P.f ≤ R → ∀ m i, i ≤ rounds (mass C l) →
        CutBound (LateGraph.grid H l) (radius α 30 l) i m (cap C l) P.base (B m) v := by
  obtain ⟨B,v,hB,hv,hcut⟩ := LateGraph.pk_cut ha hu hH hC (div_pos hR (by norm_num : (0:ℝ)<16))
  have hd := radius_large (zero_lt_one.trans ha) hu (by norm_num : (1:ℝ) ≤ 20)
    (by norm_num : (0:ℝ) < 1/8) 0
  refine ⟨B,v,hB,hv,?_⟩
  filter_upwards [hd,hcut] with l hl hh
  rw [Real.rpow_zero] at hl
  refine ⟨by linarith only [hl],fun P hf m i hi => ?_⟩
  exact (hh m i hi).mono (sq_nonneg _) (div_le_div_of_nonneg_right hf (by norm_num))

theorem motion_residual (w : StripProfile α ε φ) (hm : 0 < m)
    (hQ : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hR : 0 < R) (E c : ℝ) (hp : 1 ≤ p) :
    ∀ᶠ l : ℝ in atTop, ∀ (ω : ℝ) (Z : Carrier.Coeff),
      EveryClock l α ε H C E c ω m p φ Z →
      ∀ (A : Motion (nextScale l) E), A.f = ω → c ≤ A.c₀ → ω ≤ R →
      ∀ (b j : ℕ) (hZ : ∀ i k, Carrier.Regular ε (Z i k)),
      (∀ u x y, (Carrier.displacement p Z u (x,y) : ℂ) = Carrier.polynomial p Z u x y) →
      let P := A.clock α b j
      let S := A.stretch α b j
      let G := LateGraph.grid H l
      let K := cap C l
      let Δ := radius α 30 l
      let a := P.admissible (show 0 ≤ K from sq_nonneg _)
      let D := finiteKernel (LateGraph.Moving.Stretch.data w hm hQ) taper_window (radius α 20 l)
      let X := shellPath P G K m hZ
      let z := fun x => (eta G Δ 0 x:ℂ)
      let U := localized a Δ p X
      let L := (S.kernel D).act G K
      ‖S.toPlain U‖ ≤ 1/32 → (∀ x, ‖S.toPlain (pureWave p (z x) X)‖ ≤ 1/32) →
      ∃ Y : LayerWork P l H C ε m,
        ‖Y‖ ≤ 2 * epsilon l^3 ∧ P.workMass Y ≤ 4 * epsilon l^3 ∧
        ∀ (t : P.Time) x (y : domain ε),
          let O := observe G (ENNReal.ofReal K) P.W m t x y
          workValue Y x t y = O (L (series a Δ p X) + S.Q D U) -
            O (L (pureTail p (z x) X) + S.Q D (pureWave p (z x) X)) := by
  obtain ⟨_,_,_,_,ht⟩ := cut_uniform w.lower w.upper hH hC hR
  filter_upwards [ht] with l hh ω Z he A hf hc hR' b j hZ hreal
  have hs := (he.motion A hf hc b j).2
  have hb := hh.2 (A.clock α b j) (hf.le.trans hR') m 0 (Nat.zero_le _)
  exact hs.residual (A.stretch α b j) (fun _ => rfl)
    (match_kernel w hm hQ taper_window _) taper_window.one hh.1
    (sq_nonneg _) hb hp hZ hreal

end GsqgSingular.PacketBudget
