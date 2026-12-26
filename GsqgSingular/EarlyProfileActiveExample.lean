/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfilePhysical
public import GsqgSingular.EarlyProfileSolutions
public import GsqgSingular.EarlyProfileTraceExample
public import GsqgSingular.EarlyProfileFrameExample

@[expose] public section

/-!
# An active regularized family with a genuine joining interval

The matrix, slow layer, joining profile, cutoff, kernel and amplitude
are all explicit. In this example there are no exterior fields. The
horizontal layer is periodic in the horizontal variable and the
perturbation has compact support in the plane. Only the *early*
transport and its regularity are being tested.
-/

noncomputable section
open Set Filter Real
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile.Example
open GlobalEnergy (jet step SupBound)
open StripTimes (q nextScale q_ge_one)
open EarlyKernel (kc εc)
open PV.Convolution (taper_mem component)
open PacketBudget (radius)

abbrev Amplitude := Icc (0:ℝ) 1
def slow : Path := fun _ => layer base
def amplitude (c l : ℝ) := exp (-c * nextScale l)

theorem amplitude_mem {c l : ℝ} (hc : 0 < c) (hl : 0 < l) :
    amplitude c l ∈ Ioc (0:ℝ) 1 := by
  have hL : 0 < nextScale l := by unfold nextScale; positivity
  exact ⟨exp_pos _,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hc.le) hL.le)⟩

/-- An explicit nonzero trace meeting every fixed-order requirement
at a sufficiently large scale. -/
theorem trace_budget {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop,
      let f := terminal (amplitude c l) - layer base
      0 < f (0,17/16) ∧ SupBound 1 m f (q l * exp (-c*nextScale l)) := by
  obtain ⟨C,_,hC⟩ := terminal_bound m
  filter_upwards [eventually_gt_atTop (0:ℝ),StripTimes.tendsto_q.eventually_ge_atTop C]
    with l hl hQ
  have h := amplitude_mem hc hl
  refine ⟨by rw [terminal_value]; exact h.1,fun w hw x => ?_⟩
  exact ((hC _ (Ioc_subset_Icc_self h)).1 w hw x).trans
    ((mul_le_mul_of_nonneg_left hQ h.1.le).trans_eq (mul_comm _ _))

theorem zero_speed (S : ℝ) (m : ℕ) : Spatial S m (0 : Velocity) :=
  spatial_iff.mpr (CJets.constant (g := fun _ : Point => (0 : Point)) contDiff_const)

theorem zero_bound (i : Bool) :
    SupBound 1 1 (fun _ : Point => component i 0) (0 : ℝ≥0) := by
  have he : (fun _ : Point => component i 0) = 0 := by
    funext x
    cases i <;> rfl
  rw [he]
  intro w hw x
  clear hw
  have h : jet 1 w 0 = 0 := by
    induction w with
    | nil => rfl
    | cons j w ih =>
      rw [jet,ih]
      funext y
      simp [step]
  rw [h]
  simp

theorem terminal_continuous :
    Continuous (fun z : Amplitude × Point => terminal z.1 z.2) :=
  ((base_smooth.continuous.comp continuous_snd.snd).add
    ((show Continuous (fun z : Amplitude × Point => (z.1 : ℝ)) from
      continuous_fst.subtypeVal).smul (pulse_smooth.continuous.comp continuous_snd)))

def active (α C l : ℝ) (W : Path) :=
  movingDrift α (radius α 20 l) (PacketBudget.mass C l) (innerRadius α l)
    (q l*1) (frame l) slow 0 0 W

def interaction (α C l : ℝ) (W : Path) :=
  forcing 0 (TimeChange.speed α (q l*1) (l^40) (frame l).g) (cutoff (innerRadius α l))
    (kc α (radius α 20 l) (εc α (PacketBudget.mass C l))) (W-slow)

/-- The same continuously chosen solution works at all finite orders.
At the terminal time two different amplitudes give different solutions. -/
theorem active_family {α : ℝ} (ha : 1 < α) (hb : α < 2) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∃ S ∈ Ioo 0 (l^40),
      TimeChange.freq 1 (l^40) (frame l).g S = q l ^ StripTimes.exponent α ∧
      ∃ W : Amplitude → Path, LocallyUniform (fun _ => S) W ∧
      ∀ a : Amplitude,
        let v := active α C l (W a)
        let u := W a - slow
        let V := interaction α C l (W a)
        Admissible S (W a) ∧ W a S = terminal a ∧ u S (0,17/16) = a ∧
        (∀ t ∈ Icc 0 S, Set.range (W a t) = Icc 0 1 ∧ ∀ x, W a t (-x) = W a t x) ∧
        (∃ k, Drift S k v) ∧ Transport S v (W a) ∧ Difference S v V slow u ∧
        CompactSlab S u ∧
        ∀ n : ℕ, Spatial S (n+1) v ∧ Spatial S (n+1) (W a) ∧
          Spatial S n (rightHandSide v (W a)) ∧ Spatial S (n+1) u ∧
          Spatial S (n+1) V ∧ Spatial S n (source v V slow u) := by
  obtain ⟨D,hD,hd'⟩ := layer_bound base_smooth base_compact 2
  obtain ⟨U,hU,hu⟩ := terminal_bound 1
  let A : ℝ≥0 := ⟨D,zero_le_one.trans hD⟩
  let G : ℝ≥0 := ⟨U,zero_le_one.trans hU⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),crossing ha hb,
    radii_budget ha hb 1,scalar_scales α D 1 1 1] with l hl hs hr he
  obtain ⟨S,hS,hjoin⟩ := hs
  have hd := (show (0:ℝ) < 8 by norm_num).trans_le hr.1
  have hR := hr.2.2.1
  have hn : Continuous (fun _ : Amplitude × Icc 0 (l^40) => mat l) := continuous_const
  have hc : Continuous (fun z : (Amplitude × Icc (0:ℝ) 1) × Point => layer base z.2) :=
    base_smooth.continuous.comp continuous_snd.snd
  obtain ⟨W,hW,hw⟩ := family_transport (X := Amplitude)
    (N := fun _ _ => mat l) (F := fun _ => frame l) (S := fun _ => S)
    (b := fun _ _ => 1) (O := fun _ => 0) (Y := fun _ => 0)
    (Wb := fun _ => slow) (g := fun a => terminal a) (K := 0) (J := 0) (A := A) (G := G)
    ha hb (fun _ => frame_data hl) zero_lt_one (q_ge_one _) (he.2.2.2.2 1 le_rfl)
    (fun _ => Ioo_subset_Icc_self hS) (fun _ => hjoin) he.2.1 hn (fun _ _ _ => box hl)
    (hS.1.trans hS.2).le continuous_const hR hd (PacketBudget.mass C l)
    continuous_const continuous_const hc terminal_continuous
    (fun _ => zero_speed _ _) (fun _ _ _ => zero_bound)
    (fun _ => zero_speed _ _) (fun _ _ _ => zero_bound) (by simp) (by simp) (by simp)
    (fun _ => layer_spatial base_smooth _ _)
    (fun _ => layer_transport ha hb hd (base_smooth.of_le (by simp)) _ _ _ _)
    (fun _ _ _ => hd') (fun _ _ => taper_mem _) (fun _ _ _ => base_even)
    (fun _ _ _ _ h => base_zero (by linarith))
    (fun _ => (terminal_smooth _).of_le (by simp)) (fun a => (hu _ a.property).2)
    (fun a => terminal_mem a.property) (fun a => terminal_even a)
    (fun a _ h => terminal_zero a h) (fun a => terminal_one a (by norm_num))
    (fun _ _ h => terminal_match _ (by linarith))
  refine ⟨S,hS,hjoin,W,hW,?_⟩
  intro a
  obtain ⟨_,had,ht,he,hv,_,htr,hdiff,hcomp,hup⟩ := hw a
  refine ⟨had,ht,?_,he,hv,htr,hdiff,hcomp,?_⟩
  · change (W a S - layer base) (0,17/16) = _
    rw [ht,terminal_value]
  intro n
  exact hup n (zero_speed _ _) (zero_speed _ _) (layer_spatial base_smooth _ _)
    ((terminal_smooth _).of_le (by simp))

end GsqgSingular.EarlyProfile.Example
