/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialDomain
public import GsqgSingular.ScalesSummable

@[expose] public section

/-!
# Uniform derivative caps and the initial flat maximum

The bounds on each fixed strip need not be uniform in its index. For
each derivative count the large-strip bound has its own threshold. This
still gives a single cap sequence on the compact trial space. Flatness
of the limiting datum does not require a common plateau radius.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter Set SmoothStability SmoothLimit FiniteHistory Scales
open scoped Topology

/-- At each fixed order, take a maximum over the finite exceptions and
the eventual estimate. Index zero belongs to the finite exceptions. -/
theorem common_caps {b first : ℝ} (hb : 0 < b)
    (P : ℕ → Set Smooth)
    (hfixed : ∀ m i : ℕ, ∃ C : ℝ, ∀ f ∈ P i, ∀ v : List Bool, v.length = m →
      referenceWidth b first i ^ m * ‖jet v f‖ ≤ C)
    (hlarge : ∀ m : ℕ, ∃ C D : ℝ, ∀ j, D ≤ L b j →
      ∀ f ∈ P (j+1), ∀ v : List Bool, v.length = m → w b j ^ m * ‖jet v f‖ ≤ C) :
    ∃ K : ℕ → ℝ, (∀ m, 1 ≤ K m) ∧ ∀ i, ∀ f ∈ P i, ∀ v : List Bool,
      referenceWidth b first i ^ v.length * ‖jet v f‖ ≤ K v.length := by
  have h (m : ℕ) : ∃ k : ℝ, 1 ≤ k ∧ ∀ i, ∀ f ∈ P i, ∀ v : List Bool, v.length = m →
      referenceWidth b first i ^ m * ‖jet v f‖ ≤ k := by
    choose U hU using hfixed m
    obtain ⟨C,D,hu⟩ := hlarge m
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_L hb).eventually_ge_atTop D)
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.range (N+1)) U
      ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N)⟩
    refine ⟨max 1 (max C (U i)), le_max_left _ _, ?_⟩
    intro k f hf v hv
    rcases le_or_gt k N with hk | hk
    · have hu' := (hU k f hf v hv).trans (hi k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      exact hu'.trans ((le_max_right _ _).trans (le_max_right _ _))
    · cases k with
      | zero => omega
      | succ j =>
        exact (hu j (hN j (by omega)) f hf v hv).trans
          ((le_max_left _ _).trans (le_max_right _ _))
  choose K hK hcap using h
  exact ⟨K, hK, fun i f hf v => hcap _ i f hf v rfl⟩

/-- Feed the caps directly to the compact trial boxes. -/
theorem profile_boxes {b first : ℝ} (hb : 0 < b) (hf : 0 < first) (hu : first ≤ 1)
    (P : ℕ → Set Smooth)
    (hshape : ∀ i, ∀ f ∈ P i, (∀ x, f.val x ∈ Icc (0:ℝ) 1) ∧
      (∀ x, f.val (-x) = f.val x) ∧ f.val 0 = 1)
    (hfixed : ∀ m i : ℕ, ∃ C : ℝ, ∀ f ∈ P i, ∀ v : List Bool, v.length = m →
      referenceWidth b first i ^ m * ‖jet v f‖ ≤ C)
    (hlarge : ∀ m : ℕ, ∃ C D : ℝ, ∀ j, D ≤ L b j →
      ∀ f ∈ P (j+1), ∀ v : List Bool, v.length = m → w b j ^ m * ‖jet v f‖ ≤ C) :
    ∃ K : ℕ → ℝ, (∀ m, 1 ≤ K m) ∧
      (∀ i, P i ⊆ (TrialUpdate.box b first K i).profiles) ∧
      (∀ i, (TrialUpdate.box b first K i).profiles.Nonempty) ∧
      caps b first (TrialUpdate.box b first K) := by
  obtain ⟨K,hK,h⟩ := common_caps hb P hfixed hlarge
  refine ⟨K,hK,?_,TrialUpdate.box_nonempty hf hu hK b, TrialUpdate.box_caps hf hu hK⟩
  intro i f hp
  obtain ⟨ha,hb',hc⟩ := hshape i f hp
  exact (TrialUpdate.box_mem hf hu f).mpr ⟨ha,hb',hc,h i f hp⟩

/-- A majorant for every truncation simultaneously, for each actual jet
of a periodic lift. The first profile is outside the summable tail. -/
theorem jet_majorant {b c first : ℝ} {K : ℕ → ℝ} (hb : 0 < b)
    (hc : 0 < c) (hf : 0 < first) (hu : first ≤ 1) (v : List Bool) :
    ∃ g : ℕ → ℝ, Summable g ∧ ∀ i, ∀ f ∈ (TrialUpdate.box b first K (i+1)).profiles,
      ∀ a : ℝ, |a| ≤ exp (-c * L b i) → ‖a • jet v f‖ ≤ g i := by
  refine ⟨fun i => K v.length * ((w b i)⁻¹ ^ v.length * exp (-c * L b i)),
    (summable_initial_width hb hc v.length).mul_left _, ?_⟩
  intro i f h a ha
  have h₁ := ((TrialUpdate.box_mem hf hu f).mp h).2.2.2 v
  change w b i ^ v.length * ‖jet v f‖ ≤ K v.length at h₁
  have h₂ := (le_div_iff₀' (pow_pos (w_pos b i) v.length)).mpr h₁
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul ha h₂ (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  dsimp only
  rw [inv_pow,div_eq_mul_inv]
  ring

private theorem locally_flat {p : Field} {a : ℝ}
    (h : p =ᶠ[𝓝 (0:Point)] fun _ => a) (v : List Bool) :
    differential v p 0 = if v = [] then a else 0 := by
  induction v generalizing p a with
  | nil => exact h.eq_of_nhds
  | cons d v ih =>
    have h₁ : fderiv ℝ p =ᶠ[𝓝 (0:Point)] fderiv ℝ (fun _ : Point => a) := h.fderiv
    have h₂ : (fun x => fderiv ℝ p x (Spatial.dir d)) =ᶠ[𝓝 (0:Point)] fun _ => (0:ℝ) := by
      filter_upwards [h₁] with x hx
      rw [hx, fderiv_const_apply]
      rfl
    simpa only [differential, ite_self, List.cons_ne_nil, ↓reduceIte] using ih h₂

/-- Directly for smooth initial data, before any survival statement.
The profiles at different truncations can be entirely unrelated. -/
theorem initial_flat {f : ℕ → Smooth} {p : Smooth}
    (hlim : Tendsto f atTop (𝓝 p))
    (h : ∀ n, ∃ a : ℝ, (f n).val =ᶠ[𝓝 (0:Point)] fun _ => a)
    (v : List Bool) (hv : v ≠ []) : differential v p.val 0 = 0 := by
  have hz : (0:Point) ∈ cell :=
    ⟨⟨neg_nonpos.mpr Real.pi_pos.le,neg_nonpos.mpr Real.pi_pos.le⟩,
      ⟨Real.pi_pos.le,Real.pi_pos.le⟩⟩
  let x : cell := ⟨0,hz⟩
  have he := (((continuous_jet v).eval_const x).tendsto p).comp hlim
  have h₀ (n) : jet v (f n) x = 0 := by
    obtain ⟨a,ha⟩ := h n
    rw [jet_eq]
    exact (locally_flat ha v).trans (ite_eq_right hv)
  have hx : jet v p x = 0 :=
    tendsto_nhds_unique he (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h₀ n).symm))
  rw [jet_eq] at hx
  exact hx

end GsqgSingular.PacketBudget
