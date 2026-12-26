/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowContact
public import GsqgSingular.TrialChoiceStrong
public import GsqgSingular.TrialChoicePrefix

@[expose] public section

/-!
# Geometric output even at a first contact

The closed profile estimate already implies area loss in a rectangle
of every layer at every time in the window. The integral of the error
is used only on the comparison square. No global pointwise estimate
on the difference of the two profiles is needed.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Scales FrameChain LayerScale FiniteHistory RecoveryEnergy
open TrialUpdate (Domain Entry agrees axis axis_unit)
open TrialChoice (Projected Row)
open StripLimit (Shape)
set_option maxRecDepth 4096

variable {α b first c C A M B D S m τ c₀ β : ℝ} {n : ℕ} {d : WaveBounds}
    {ha : 1 < α} {hu : α < 2} {K H J : ℕ → ℝ}
    {x : Domain α b first c C K} {y : ℕ → Stage b}
    {o : ℕ → Entry (Domain α b first c C K) b}
    {s : Domain α b first c C K → ℝ → Path → Prop}
    {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
    {g : Path} {W : ℕ → Path}

theorem window_error (hb : 800 ≤ b) (hm : 1 ≤ m) (i : ℕ) :
    Real.exp (-(Q b i ^ m)) < Real.exp (-256) / 2 := by
  have hQ : 800 ≤ Q b i ^ m := (hb.trans (Geometry.Qlarge (by linarith) i)).trans
    (Real.self_le_rpow_of_one_le (one_le_Q _ _) hm)
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,← lt_div_iff₀ (Real.exp_pos _),
    ← Real.exp_sub]
  exact lt_of_lt_of_le (by linarith only [hQ]) (Real.add_one_le_exp _)

theorem bounds_small (hb : 800 ≤ b) (hm : 1 ≤ m) (hS : S ≤ T b)
    (hd : Bounds ha hu B S D m n x y W)
    (hW : ∀ i < n, TrialChoice.Unscaled b A J (W i))
    (hseed : RecoveryEnergy.Seed ha hu B S β n x g (UniformDecay.time (T b) g))
    (hp : physical ha hu n B x S) (hf : 0 < first) :
    ∀ j ≤ n, ∀ t ∈ Icc 0 S,
      TrialGap.small (strip ha hu.le B (T_pos b) n x j t) (axis y j t) (span y first t j) := by
  intro j hj t ht
  have ht' := Icc_subset_Icc_right hS ht
  have hb' : 40 ≤ b := by linarith
  cases j with
  | zero =>
    exact (hseed.margin hp hf hS hb' le_rfl ht).2.le.trans (by norm_num)
  | succ i =>
    have hlt := (hd.2 i hj t ht).trans_lt (window_error hb hm (i+1))
    have hq := strip_regular ha hu.le B (T_pos b) n x (i+1) ht'
    exact (rectangle_of_integrated (test_lower ha hu hb' i) le_rfl hq.1.continuous
      ((hW i hj).smooth t ht').continuous ((hW i hj).test ht') hlt).le.trans (by norm_num)

set_option maxHeartbeats 700000 in
theorem FirstWindow.shape (h : FirstWindow ha hu B S D m n x y W)
    (hb : 800 ≤ b) (hm : 1 ≤ m) (hf : 0 < first) (hf' : first ≤ 1)
    (hW : ∀ i < n, TrialChoice.Unscaled b A J (W i))
    (hseed : RecoveryEnergy.Seed ha hu B S β n x g (UniformDecay.time (T b) g)) :
    ∀ j ≤ n, ∀ t ∈ Icc 0 S,
      Shape (strip ha hu.le B (T_pos b) n x j t) (span y first t j) (1/2) 3 := by
  obtain ⟨hS,hp,_,hd,hpl,_⟩ := h
  intro j hj t ht
  have ht' := Icc_subset_Icc_right hS.2 ht
  have hq := strip_regular ha hu.le B (T_pos b) n x j ht'
  have hδ : 0 < span y first t j :=
    width_pos hf (fun i _ => (y i).F.positive t ht')
  have hplateau : ∀ z : Point, PV.radius z < 1/2 * span y first t j →
      strip ha hu.le B (T_pos b) n x j t z = 1 := by
    intro z hz
    exact hpl.ball hf hf' (by linarith) hS.2 j hj t ht z (by linarith)
  have hgap := bounds_small hb hm hS.2 hd hW hseed hp hf j hj t ht
  simpa only [min_self] using Shape.of_small (axis_unit y j ht')
    (by norm_num : (0:ℝ) < 1/2) hδ hq.1.continuous
    (StripLimit.strip_range ha hu B (T_pos b) n x j ht') hplateau hgap

/-- One successful trial for this truncation. -/
def FullRow (ha : 1 < α) (hu : α < 2) (b first c C C' τ D : ℝ)
    (K : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ (B : ℝ) (x : Domain α b first c C K) (g : Lengths),
    LayerScale.Growth b c C' n g ∧
    (∀ i ≤ n, Schauder.amplitude x i = LayerScale.amplitude α b first g i) ∧
    physical ha hu n B x (T b) ∧
    (∀ t ∈ Icc 0 (T b), controlled b first D n g (strip ha hu.le B (T_pos b) n x) t) ∧
    StripLimit.EndStretch b c C τ n g ∧
    ∀ j ≤ n, ∀ t ∈ Icc 0 (T b),
      Shape (strip ha hu.le B (T_pos b) n x j t) (width b first g j t) (1/2) 3

set_option maxHeartbeats 800000 in
theorem full_row (hb : 800 ≤ b) (hm : 1 ≤ m) (hf : 0 < first) (hf' : first ≤ 1)
    (hD : 1 ≤ D) (hl : laws d α b c C τ c₀)
    (ho : Projected ha hu B n s r M A m τ c₀ d H J o)
    (hx : agrees n o x) (hrow : Row ha hu B n s r M A m d H J o x g W)
    (hM : M ≤ Q b 0 ^ β)
    (h : FirstWindow ha hu B (T b) D m n x (fun i => (o i).y x) W) :
    FullRow ha hu b first c C (budget d c₀ C) τ D K n := by
  have hg := ho.growth_at hl x
  have hs := h
  obtain ⟨_,hp,_,hd,_,hn,_⟩ := hs
  refine ⟨B,x,_,hg,fun i hi => (hx i hi).2,hp,
    clock_control (by linarith) hf hf' hg hD le_rfl hd,?_,?_⟩
  · exact StripLimit.endStretch_of_stages (y := fun i => (o i).y x)
      (fun i hi => (ho.2.1 i hi).2 x)
  · exact h.shape hb hm hf hf' hrow.bounds (hrow.true_seed hf hf' le_rfl hM hn)

end GsqgSingular.OldFlow
end
