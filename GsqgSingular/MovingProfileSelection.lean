/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileSchedule
public import GsqgSingular.MovingProfileFamily
public import GsqgSingular.TrialChoiceSegments
public import GsqgSingular.TrialChoiceCombine

@[expose] public section

/-!
# From trial graphs to the common moving choice

All cutoffs on the first scale are taken before the trial width,
the derivative cap, the row length and the stopped-flow threshold.
The increasing jet bounds are uniform over the trial domains.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open TrialChoice (params params_bounds segments price Moving)
open TrialUpdate (packetRate packetRate_bounds)
open FirstProfile (bottom_pos interval)

variable {α R e : ℝ} {φ : ℝ → ℝ}

set_option maxRecDepth 6000
set_option maxHeartbeats 2200000 in
theorem moving_of_schedule (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (h : Band.Bump e φ)
    (hh : ScheduleAll ha hu s h) (M : ℝ) : Moving ha hu h M := by
  intro κ₁ hκ₁
  obtain ⟨κ,K,hκ,hκ',hK,hs⟩ := hh κ₁ hκ₁
  obtain ⟨c₂,C₂,M₀,hc₂,hC₂,_,hselect⟩ :=
    selects ha hu s h (bottom_pos s h) (interval s h) hκ hK
  refine ⟨κ,c₂,C₂,hκ,hκ',hc₂,hC₂,?_⟩
  intro d hd h₁ h₂ hβ hl hu' c C τ hc hc' hC ht ht'
  let C' := budget d (packetRate α c) C
  have hC' : C ≤ C' := le_max_left _ _
  obtain ⟨β,l,m,hl₁,V₀,D₀,hD₀,hβ₀,hl₀,hm,hr⟩ := hs c C τ C' hc hc' hC ht ht' hC'
  let a := params ha hu hc hC (bottom_pos s h) (interval s h) l hl₁ V₀ D₀ hD₀
  obtain ⟨hcost,hB,hV,_⟩ :=
    params_bounds ha hu hc hC (bottom_pos s h) (interval s h) hl₁ hD₀ V₀
  obtain ⟨C₀,hC₀,hproj⟩ := EarlyEnergy.select_all a hc ht ht' hcost hB hV C' (price α) m
  obtain ⟨A,Dg,D,V,r,hDg,hrows⟩ := hr C₀ hC₀
  have hl' : 8 ≤ l := by exact_mod_cast (show (8:ℝ) ≤ l by linarith only [hβ₀,hl₀])
  have hj := segments a hc h s.thin (l := l) rfl hl' hm (by linarith : 8 ≤ β) C' C₀ τ A
  obtain ⟨H',_,_,hon⟩ := trial_rows a hC₀ hcost hB hV hj hrows
  have hp := (packetRate_bounds (zero_lt_one.trans ha) hc).1
  have h₁₆ := mul_pos (by norm_num : (0:ℝ) < 16) hp
  have hnext := hselect hd h₁ h₂ hβ hl hu' hc hC ht ht' hp hC₀ h₁₆
    (zero_lt_one.trans_le a.mass) hDg
  let A' := max (max 1 (M/2)) (max M₀ (2*(1+a.D)))
  have hA : 1 ≤ A' := (le_max_left _ _).trans (le_max_left _ _)
  have hA' : M/2 ≤ A' := (le_max_right _ _).trans (le_max_left _ _)
  have hA₀ : M₀ ≤ A' := (le_max_left _ _).trans (le_max_right _ _)
  have hA₁ : 2*(1+a.D) ≤ A' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨β,A',K,l,jetBudget a D,H',hβ₀,hA,by linarith only [hA'],hK,hl₀,?_⟩
  filter_upwards [hproj,hon,hnext] with b hproj' hon' hnext'
  intro _ δ hδ hδ' hfloor cap _ n B hB' i hi
  apply hnext' hA₀
  apply hon' hδ hδ' hfloor hB' hi hA₁
  intro Y hY had
  obtain ⟨P,_,hsel⟩ := hproj' δ hδ hδ' hfloor cap B n i Y hY had
  exact ⟨P,hsel hi.le⟩

end GsqgSingular.MovingProfile
end
