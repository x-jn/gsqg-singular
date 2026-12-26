/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowProjected
public import GsqgSingular.OldFlowObstruction

@[expose] public section

/-!
# Existence of physical windows with the full path bounds

The model cap is chosen before the base scale, the number of rows and the
clock. All conclusions refer to a single agreeing trial, with quantification
over every such trial. Only a moving profile can cause early contact.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter FrameChain Scales LayerScale FiniteHistory RecoveryEnergy
open TrialUpdate (Domain Entry agrees)
open TrialChoice (Projected Row spectral charts Observation)
open RecoveryEnergy.Geometry (Confined Time)
set_option maxRecDepth 4096

variable {α b first c C τ c₀ m A e D κ U β S B : ℝ} {d : WaveBounds} {φ : ℝ → ℝ}

theorem FirstWindow.earlier {ha : 1 < α} {hu : α < 2}
    {Ω : ℕ → Schauder.Window} {x : TrialUpdate.Trials Ω α b first c C}
    {y : ℕ → Stage b} {n : ℕ} {W : ℕ → Path} {r : ℝ}
    (h : FirstWindow ha hu B S D m n x y W) (hr : r ∈ Ioc 0 S) :
    r ≤ T b ∧ physical ha hu n B x r ∧ Bounds ha hu B r D m n x y W ∧
      Plateaus ha hu B r n x y ∧ Nested ha hu B r n x y := by
  obtain ⟨hS,hp,_,hbd,hpl,hn,_⟩ := h
  have hh : Icc 0 r ⊆ Icc 0 S := Icc_subset_Icc_right hr.2
  exact ⟨hr.2.trans hS.2,TrialUpdate.physical_le ha hu hp hr.1 hr.2,
    ⟨fun _ ht => hbd.1 _ (hh ht), fun i hi _ ht => hbd.2 i hi _ (hh ht)⟩,
    fun _ ht => hpl _ (hh ht),fun _ ht => hn.1 _ (hh ht),fun _ ht => hn.2 _ (hh ht)⟩

def PathWindow {K : ℕ → ℝ}
    (ha : 1 < α) (hu : α < 2) (B S Λ β m c₀ R : ℝ) (n : ℕ)
    (x : Domain α b first c C K) (y : ℕ → Stage b) (f : ℕ → ℝ) (W : ℕ → Path) : Prop :=
  FirstWindow ha hu B S (β+3) m n x y W ∧
    (S = T b ∨ ∃ i < n, Obstruction ha hu B S (β+3) m n x y W i) ∧
    (∀ t : Time b, t.val ≤ S → Confined ha hu B n x y t) ∧
    ∀ r ∈ Ioc 0 S, Observation ha hu B r Λ n x y ∧ Tight ha hu B r n x y ∧
      ActualPaths ha hu B r c₀ R n x y f

set_option maxHeartbeats 2000000 in
theorem projected_window (ha : 1 < α) (hu : α < 2) (hd : d.good)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C) (hA : 1 ≤ A)
    (ht : 0 < τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1)
    (hβ : 1 ≤ β) (hm : β+5 ≤ m) (he : 0 < e) (he' : e ≤ 1/10)
    (hp : Band.Bump e φ) (hκ : 0 < κ) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (R : ℝ) :
    ∃ Λ > 0, ∀ J : ℕ → ℝ, ∀ᶠ b : ℝ in atTop,
    ∀ {first M : ℝ} {n : ℕ} (B : ℝ) {K H : ℕ → ℝ}
      {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
      (o : ℕ → Entry (Domain α b first c C K) b),
      laws d α b c C τ c₀ → 0 < first → first ≤ 1 → (∀ i, 1 ≤ K i) → M ≤ 2*A →
      clockCap α b first c C (budget d c₀ C) (β+3) n < B →
      Projected ha hu B n (spectral ha hu B e D κ φ n) (charts e U κ c₀ φ r)
        M A m τ c₀ d H J o →
      (∃ x, agrees n o x) ∧ ∀ x, agrees n o x →
      ∃ g W S, Row ha hu B n (spectral ha hu B e D κ φ n) (charts e U κ c₀ φ r)
        M A m d H J o x g W ∧
        PathWindow ha hu B S Λ β m c₀ R n x (fun i => (o i).y x)
          (fun i => ((o i).wave x).f) W := by
  have hm' : 1 ≤ m := by linarith
  have hD' : 1 ≤ β+3 := by linarith
  obtain ⟨Λ,hΛ,h⟩ := projected_paths ha hu hd hc hc' hC hA ht ht' h₀ h₀' hm'
    he he' hp hκ hD hU (zero_le_one.trans hD') R
  refine ⟨Λ,hΛ,?_⟩
  intro J
  filter_upwards [h,TrialInitial.seven_budget J,eventually_ge_atTop (40:ℝ),
    eventually_ge_atTop (2*A),eventually_ge_atTop (budget d c₀ C + 2)] with b hh hJ hb hb' hb''
  intro first M n B K H r o hl hf hf' hK hM hB ho
  obtain ⟨hex,hall⟩ := hh B o hl hf hf' hK hM ho
  refine ⟨hex,?_⟩
  intro x hx
  obtain ⟨g,W,hrow,hstart,hpaths⟩ := hall x hx
  have hb₀ : 10 ≤ b := by linarith
  have hg := ho.growth_at hl x
  have hM' : M ≤ Q b 0 ^ β := (hM.trans hb').trans
    ((Geometry.Qlarge (by linarith) 0).trans
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (one_le_Q b 0) hβ))
  have hinit := hrow.energy_initial hb₀ hf hf' hm' hβ hM' hJ
  have hmar := hinit.margins ha hu B hf hb hb'' (zero_le_one.trans hβ) hm le_rfl hg
  have hflat (z : Point) (hz : |z.2| < 11/20*first) : (Schauder.profile x 0).val z = 1 := by
    rw [hrow.initial]
    exact hrow.state.inner (left_mem_Icc.mpr (T_pos _).le) z hz
  have hi := Geometry.inside_of_enlarged hf
    (Geometry.enlarged_initial ha hu B hf hflat (hrow.placed.start_flat ha hu hb₀)) hstart
  obtain ⟨S,hs⟩ := first_window (by linarith) hf hf' hg hD' hB hrow.continuous hmar hi
  refine ⟨g,W,S,hrow,hs,?_⟩
  have hS : S ∈ Ioc 0 (T b) := by
    obtain ⟨ht,_⟩ := hs
    exact ht
  obtain ⟨hS',hphys,hbnd,hpl,hn⟩ := hs.earlier (right_mem_Ioc.mpr hS.1)
  have hconf := (hpaths S hS' hphys hbnd hpl hn).2.2.1
  have hseed := hrow.true_seed hf hf' hS' hM' hn
  refine ⟨hs.latest hb hf le_rfl hseed (hrow.state.inner ⟨hS.1.le,hS'⟩) hconf,hconf,?_⟩
  intro t ht
  obtain ⟨ht',hphys,hbnd,hpl,hn⟩ := hs.earlier ht
  obtain ⟨hobs,htight,_,hact⟩ := hpaths t ht' hphys hbnd hpl hn
  exact ⟨hobs,htight,hact⟩

theorem PathWindow.no_moving {ha : 1 < α} {hu : α < 2} {Λ R : ℝ}
    {K : ℕ → ℝ} {x : Domain α b first c C K}
    {y : ℕ → Stage b} {f : ℕ → ℝ} {W : ℕ → Path}
    (h : PathWindow ha hu B S Λ β m c₀ R 0 x y f W) :
    S = T b ∧ physical ha hu 0 B x (T b) ∧
      ActualPaths ha hu B (T b) c₀ R 0 x y f := by
  have he := h.2.1.resolve_right (by rintro ⟨i,hi,_⟩; omega)
  subst S
  have ht := right_mem_Ioc.mpr (T_pos b)
  exact ⟨rfl,(h.1.earlier ht).2.1,(h.2.2.2 _ ht).2.2⟩

end GsqgSingular.OldFlow
end
