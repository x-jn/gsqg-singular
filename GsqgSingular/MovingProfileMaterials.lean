/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfilePhysicalSource
public import GsqgSingular.MovingProfileSlowWindow
public import GsqgSingular.TrialChoiceMaterial
public import GsqgSingular.LateProfileInput

@[expose] public section

/-!
# Material estimates for the selected lattice response

The exterior velocity in the transport inequality is evaluated on the
same physical clock, background and accumulated primitive as the prescribed
increment scheme. All lower bounds are uniform in the depth and row.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace GsqgSingular.MovingProfile

open Scales FrameChain Propagator
open EarlyEnergy (Parameters project project_cont youngPath)
open TrialChoice (Program Responses energyOrder jetOrder)
open TrialUpdate (packetRate)
open PacketBudget (radius radius_large)
open StripTimes (exponent q)
open Band (density)

set_option maxHeartbeats 4900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

variable {e R c C' τ κ K d : ℝ} {φ : ℝ → ℝ} {J : ℕ → ℝ}
  [IsProbabilityMeasure (density φ)]

theorem material (a : Parameters) (w : StripProfile a.α e φ)
    (σ : Band.Scales (a.α-1) R e) (Z : Program w σ a.c d J)
    (hc : 0 < c) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hr : a.c ≤ 1) (hr' : a.c = packetRate a.α c)
    (hd : κ ≤ d) (hK' : J 1 ≤ K) (C' : ℝ) (B : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    TrialChoice.material a w σ Z c C' τ κ K hr B t n := by
  intro C₀ hC₀
  obtain ⟨Dg,hDg,hlate⟩ := Responses.late_input (a := a) Z hd hK' hr' hC₀
  let R₁ := max 1 (PreparedYoung.Slow.reserve a.hi 14)
  have hR : 1 ≤ R₁ := le_max_left _ _
  refine ⟨Dg,1,R₁,15,hDg,le_rfl,hR,le_max_right _ _,le_rfl,?_⟩
  have hfit := YoungStrip.Late.fits a.lower a.upper (zero_le_one.trans a.strain)
    (exponent a.α)
  have hsize := radius_large (zero_lt_one.trans a.lower) a.upper
    (by norm_num : (1:ℝ) ≤ 20) (by norm_num : (0:ℝ) < 1/8) 0
  filter_upwards [eventually_ge_atTop (8:ℝ),hlate,eventually_all_L hfit,
    eventually_all_L hsize] with b hb₀ hh hfit' hsize'
  intro first B₀ cap n' i Y P hfirst hsmallfirst hprice hB₀ hi hY had sel
    bg W F hf' hf h hb u v D Bh tc y Zb hstd hsmall hball hdyn x
  let I := Icc (F.S x) (T b)
  have hI : I ⊆ Icc 0 (T b) := Icc_subset_Icc_left (F.endTime x).1
  have hL := (one_lt_L (show 0 < b by linarith only [hb₀]) i).le
  have hd₀ : 8 ≤ radius a.α 20 (L b i) := by
    have hp := hsize' i
    rw [Real.rpow_zero] at hp
    linarith only [hp]
  obtain ⟨hFreq₀,_,hFreq₁,hfr⟩ := phase_range hb₀ hL ht.le ht' hc a.strain
    (had x) hf a.positive (h.1 x).2.2
  obtain ⟨hadm,⟨Bt,_,hjets⟩,hbg,hodd,heq⟩ :=
    h.slow_window (φ := φ) bg (zero_le_one.trans hR) le_rfl (by decide)
      rfl rfl (by decide : 14 ≤ (15:ℕ)) x
  have hθ (s : ℝ) (hs : s ∈ I) :=
    (sel.source.2 x s (hI hs)).2.2.1
  have hθ' (s : ℝ) (hs : s ∈ I) :
      PreparedYoung.confined (q (L b i) ^ (2:ℝ)) (youngPath a B₀ n' i Y x s) := by
    simpa only [Real.rpow_two] using hθ s hs
  have hν (s : ℝ) (hs : s ∈ I) : (Y x).speed a.α i s ≤ q (L b i)^3 := by
    have hu := (le_abs_self _).trans (h.speed_bound hb₀ hL ht.le ht' hc hf x
      (had x) s hs)
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hu
    exact hu
  have hclock : MapsTo (tc x) I (Icc (D x).s 0) :=
    fun _ hs => (hb.exact had hf h hr x hs).1
  refine hh v x (Y x) (u.f x) (Bh x) (u.E₀ x) (u.E₁ x)
    (f := F.f) (cut := F.S x) (Bt := Bt)
    (project P x) (youngPath a B₀ n' i Y x) (Zb x)
    hf' (h.1 x).2.2.1.2 ((hb i).2 had hf h x).rescale
    (h.speed_continuous x) hν (fun s hs => (hfr s hs).1) hFreq₀ hFreq₁
    (fun s hs => sel.source.1.1 x s (hI hs)) hθ' hadm hodd hjets hbg heq
    hclock (fun s hs => (hb.exact had hf h hr x hs).2.1) (hball x)
    (fun z hz => ⟨((hdyn z hz).2 x).1,((hdyn z hz).2 x).2.1⟩) ?_
  intro s hs
  exact selected_source u v hstd (hfit' i) hd₀ x (hsmall x)
    (fun z hz => (hdyn z hz).2 x) s hs (hθ s hs) (hfr s hs)

end GsqgSingular.MovingProfile
end
