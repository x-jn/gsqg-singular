/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldTube
public import GsqgSingular.OldFieldUniform
public import GsqgSingular.TrialWidthsLayers
public import GsqgSingular.TrialWidths
public import GsqgSingular.TrialPlateau
public import GsqgSingular.CausalObservedBudget

@[expose] public section

/-!
# All-order bounds for the actual fields in a finite trial

The leading layer has a fully horizontal plateau. At later layers the
available length is the square root of the cutoff radius of that layer.
The observation tube can have any fixed polynomial width in Q.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.OldField
open MovingFrame LayerScale Scales FrameChain FiniteHistory TrialYoung TrialWidths
open TrialUpdate (Trials axis)
open Causal.Observed (cutoff comparison)
open PV.Convolution (exteriorVelocity)

variable {α b first c C c' C' B R S t : ℝ} {i n m : ℕ}
  {W : ℕ → Schauder.Window} {z : Trials W α b first c C} {y : ℕ → Stage b}

/-- Half-length in normalized coordinates, for the very first strip
and all its successors. -/
def available (α b R : ℝ) : ℕ → ℝ
  | 0 => R + 1/4
  | i+1 => comparison α b i

def reach (b R : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => R
  | i+1 => Q b (i+1)^m

def tube (first R : ℝ) (y : ℕ → Stage b) (m i : ℕ) (t : ℝ) :=
  let r := width b first (lengths y) i t
  rectangle (axis y i t) (r*reach b R m i) (r/4)

theorem tube_convex (first R : ℝ) (y : ℕ → Stage b) (m i : ℕ) (t : ℝ) :
    Convex ℝ (tube first R y m i t) := rectangle_convex _ _ _

theorem reach_one (hR : 1 ≤ R) (b : ℝ) (m i : ℕ) : 1 ≤ reach b R m i := by
  cases i with
  | zero => exact hR
  | succ i => exact one_le_pow₀ (one_le_Q b (i+1))

def Room (α b R : ℝ) (m : ℕ) : Prop :=
  (∀ i, reach b R m i + 1/4 ≤ available α b R i) ∧
  (∀ i, 8*reach b R m (i+1)*exp (-(9/10)*L b i ^ (9/10:ℝ)) ≤ 1)

theorem eventually_room (ha : 1 < α) (hu : α < 2) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ R, Room α b R m := by
  filter_upwards [tube_cost ha hu m] with b h
  intro R
  refine ⟨?_,fun i => (h i).1⟩
  rintro (_|i)
  · exact le_rfl
  · exact (h i).2

theorem Room.available_half (h : Room α b R m) (hR : 1 ≤ R) (i : ℕ) :
    1/2 ≤ available α b R i := by
  linarith only [h.1 i,reach_one hR b m i]

theorem Room.separated (h : Room α b R m) (hg : Growth b c' C' n (lengths y))
    (hs : Separated b first n (lengths y)) (hf : 0 < first) (hi : i ≤ n)
    (ht : t ∈ Icc 0 (T b)) (j : ℕ) (hj : j < i) :
    8*reach b R m i * width b first (lengths y) i t ≤ width b first (lengths y) j t := by
  cases i with
  | zero => omega
  | succ i =>
    have hi' : i ≤ n := by omega
    have hr : 0 < reach b R m (i+1) := pow_pos (Q_pos b (i+1)) _
    refine (mul_le_mul_of_nonneg_left (hs i hi' t ht) (by positivity :
      0 ≤ 8*reach b R m (i+1))).trans ?_
    rw [← mul_assoc]
    exact (mul_le_of_le_one_left (hg.width hf hi' ht).le (h.2 i)).trans
      (hs.le hg hf (by omega : i ≤ n+1) (by omega : j ≤ i) ht)

def rowVelocity (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials W α b first c C) (y : ℕ → Stage b) (i : ℕ) (t : ℝ) : Point → Point :=
  Causal.Observed.speed ha hu.le B (T_pos b) n z i t +
    exteriorVelocity α (width b first (lengths y) (i+1) t * cutoff α b i)
      (transpose ((y i).F.e t)) (younger ha hu.le B n z i t)

def PlateauPrefix (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials W α b first c C) (y : ℕ → Stage b) (i : ℕ) (R S : ℝ) : Prop :=
  ∀ s ∈ Icc 0 S, ∀ k ≤ i, ∀ x : Point, |x.1| ≤ available α b R k →
    |x.2| ≤ 1/2 → FiniteHistory.strip ha hu.le B (T_pos b) n z k s
      (TrialGap.axes (axis y k s) (width b first (lengths y) k s) x) = 1

theorem prefix_layers (ha : 1 < α) (hu : α < 2) (hb : 1 ≤ b) (hf : 0 < first)
    (hg : Growth b c' C' n (lengths y)) (hs : Separated b first n (lengths y))
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (hT : S ≤ T b) (hR : 1 ≤ R) (h : Room α b R m)
    (hi : i ≤ n) (hp : PlateauPrefix ha hu B n z y i R S) (ht : t ∈ Icc 0 S) :
    let r := fun j => width b first (lengths y) j t
    let l := fun j => r j * available α b R j
    let u := fun j => axis y j t
    Layers α (r i) (8*H b i) (Finset.range (i+1)) (layer ha hu.le B n z t) r
      (fun j => rate α b (lengths y) j t) l u ∧
    tube first R y m i t ⊆ interior (Finset.range (i+1)) r l u := by
  intro r l u
  have ht' := Icc_subset_Icc_right hT ht
  have hr (j) (hj : j ≤ i) : 0 < r j := hg.width hf (hj.trans hi) ht'
  have hl (j) (hj : j ≤ i) : r j / 2 ≤ l j :=
    (show r j / 2 = r j*(1/2) by ring).le.trans
      (mul_le_mul_of_nonneg_left (h.available_half hR j) (hr j hj).le)
  have hw (j) (hj : j ∈ Finset.range (i+1)) (x) (hx : x ∈ rectangle (u j) (l j) (r j/2)) :
      layer ha hu.le B n z t j x = layer ha hu.le B n z t j 0 := by
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hc := plateau_pull (TrialUpdate.axis_unit y j ht') (hr j hj')
      (show 0 ≤ available α b R j by linarith [h.available_half hR j]) (hp t ht j hj') x hx
    exact congrArg (Schauder.amplitude z j * ·) hc
  have h₀ := layers_of_plateau ha hu.le hb hf hg hs he hi ⟨t,ht'⟩ l hl hw
  exact ⟨h₀,h₀.tube (reach_one hR b m i)
    (mul_le_mul_of_nonneg_left (h.1 i) (hr i le_rfl).le) (h.separated hg hs hf hi ht')⟩

theorem row_control (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (C C' P : ℝ) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ b : ℝ in atTop,
      ∀ first : ℝ, 0 < first → L b 0 ^ (-P) ≤ first ^ α →
      ∀ (W : ℕ → Schauder.Window) (z : Trials W α b first c C) (B : ℝ) (n : ℕ)
        (y : ℕ → Stage b) {c' R S : ℝ},
        Growth b c' C' n (lengths y) →
        (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
        S ≤ T b → 1 ≤ R → ∀ i ≤ n, PlateauPrefix ha hu B n z y i R S →
        ∀ t ∈ Icc 0 S,
        let U := rowVelocity ha hu B n z y i t
        let δ := width b first (lengths y) (i+1) t
        Solenoidal U ∧ ∀ x ∈ tube first R y m i t, ‖fderiv ℝ U x‖ ≤ K*H b i ∧
          ∀ j : ℕ, 2 ≤ j →
          δ^((j:ℝ)-1) * ‖iteratedFDeriv ℝ j U x‖ ≤
          Q b (i+1)^(6*j) * (j.factorial:ℝ)^2 *
            exp (-(α/200) * √(L b i) * ((j:ℝ)-1)) := by
  obtain ⟨K,hK,hj⟩ := uniform_gevrey ha hu
  have ha' := zero_lt_one.trans ha
  refine ⟨K,hK,?_⟩
  filter_upwards [hj,eventually_ge_atTop 1,eventually_room ha hu m,
    eventually_width ha' P C',eventually_tail ha' hc C P] with b Hk hb Hroom Hw Ha
  intro first hf hfloor W z B n y c' R S hg he hT hR i hi hp t ht U δ
  have ht' := Icc_subset_Icc_right hT ht
  let t' : Icc 0 (T b) := ⟨t,ht'⟩
  have hs := Hw first hf hfloor hg
  have hm := Ha first hfloor W z n
  obtain ⟨hl,hx⟩ := prefix_layers ha hu hb hf hg hs he hT hR (Hroom R) hi hp ht
  have hδ : 0 < δ := positive hg hf (Nat.succ_le_succ hi) ht'
  have hd : 0 < cutoff α b i := Real.rpow_pos_of_pos (exp_pos _) _
  have hF : Continuous (younger ha hu.le B n z i t) :=
    younger_continuous ha hu.le B n i (z := fun _ : Point => z) (t := fun _ => t')
      (x := id) continuous_const continuous_const continuous_id
  have hν := younger_bound (B := B) ha hu.le hf hg hm he hi t'
  have ho := younger_even ha hu.le B n z i t'
  have hv := (y i).F.unit t ht'
  have hU : U = old α (Finset.range (i+1)) (layer ha hu.le B n z t) +
      exteriorVelocity α (δ*cutoff α b i) (transpose ((y i).F.e t)) (younger ha hu.le B n z i t) := by
    unfold U rowVelocity old
    exact congrArg (· + _) (speed_sum ha hu.le B n z t' i)
  rw [hU]
  refine ⟨(hl.solenoidal ha hu).add
    (solenoidal_exterior ha (mul_pos hδ hd) hv hF.measurable hν ho),fun x h => ?_⟩
  exact Hk i hl hδ ((div_le_iff₀ hl.positive).mpr (hs i hi t ht')) hv hF.measurable hν (hx h)

end GsqgSingular.OldField
end
