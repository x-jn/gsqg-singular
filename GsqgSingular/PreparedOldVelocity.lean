/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldContinuity
public import GsqgSingular.Velocity

@[expose] public section

/-!
# Velocity jets in the original coordinates

Along every coordinate word the ambient derivatives of the rotated
gradient equal a pair of ordinary mixed derivatives. On the interior
the latter coincide with the stored jets, which use derivatives
within the closed square. This also applies at the boundary of the
smaller rectangle on which the approximation is tested.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.PreparedOld
open GlobalEnergy Causal.Exterior

variable {α D C d R Ξ h : ℝ} {N : ℕ} {φ : Field}

theorem word_length (w : Word) : w.length = w.count false + w.count true := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases i <;> simp [ih] <;> omega

theorem ambient_stream (hf : ContDiff ℝ ∞ φ) (w : Word) :
    ambient w (Synthesis.rotatedGradient φ) =
      fun z => (-mixed (w.count false) (w.count true + 1) φ z,
        mixed (w.count false + 1) (w.count true) φ z) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [ambient,ih]
    funext z
    let i := w.count false
    let j := w.count true
    have hx := ((smooth_mixed hf i (j+1)).differentiable (by simp) z).hasFDerivAt
    have hy := ((smooth_mixed hf (i+1) j).differentiable (by simp) z).hasFDerivAt
    have he := (hx.neg.prodMk hy).fderiv
    change fderiv ℝ (fun t => (-mixed i (j+1) φ t, mixed (i+1) j φ t)) z = _ at he
    rw [he]
    have haxis : direction b = axis b := by cases b <;> rfl
    rw [haxis]
    change (-pD b (mixed i (j+1) φ) z,pD b (mixed (i+1) j φ) z) = _
    cases b
    · simp only [i,j,pD_first_mixed,List.count_cons_self,
        List.count_cons_of_ne (by decide : false ≠ true)]
    · simp only [i,j,pD_second_mixed hf,List.count_cons_self,
        List.count_cons_of_ne (by decide : true ≠ false)]

theorem stream_smooth (hf : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (Synthesis.rotatedGradient φ) :=
  ((smooth_pD hf true).neg).prodMk (smooth_pD hf false)

theorem stream_div (hf : ContDiff ℝ ∞ φ) (z : Point) :
    (fderiv ℝ (Synthesis.rotatedGradient φ) z (1,0)).1 +
    (fderiv ℝ (Synthesis.rotatedGradient φ) z (0,1)).2 = 0 := by
  change (ambient [false] (Synthesis.rotatedGradient φ) z).1 +
    (ambient [true] (Synthesis.rotatedGradient φ) z).2 = 0
  rw [ambient_stream hf,ambient_stream hf]
  exact neg_add_cancel _

theorem ambient_potential (q : Class α D C d R) (hr : 0 < R) (w : Word)
    {z : Point} (hx : |z.1| < 5/4*R) (hy : |z.2| < 5/4*R) :
    ambient w (Synthesis.rotatedGradient (potential q)) z = coord q w z := by
  induction w generalizing z with
  | nil =>
    have hr' := (Bump.exterior_properties hr).2.2.2.1
    have h : potential q =ᶠ[𝓝 z] primitive q := by
      filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hx),
        continuous_snd.abs.continuousAt.eventually (gt_mem_nhds hy)] with u h₁ h₂
      simp [potential,hr' _ h₁.le,hr' _ h₂.le]
    have hd := primitive_at q hr (x := z.1) (y := z.2) (by linarith) (by linarith)
    rw [ambient,Synthesis.rotatedGradient,h.fderiv_eq,hd.fderiv]
    simp [form]
  | cons b w ih =>
    have h : ambient w (Synthesis.rotatedGradient (potential q)) =ᶠ[𝓝 z] coord q w := by
      filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hx),
        continuous_snd.abs.continuousAt.eventually (gt_mem_nhds hy)] with u h₁ h₂
      exact ih h₁ h₂
    have h₁ : |z.1| < 2*R := by linarith
    have h₂ : |z.2| < 2*R := by linarith
    simp only [ambient]
    rw [h.fderiv_eq,(coord_at q hr w h₁ h₂).fderiv,
      coord_derivative hr q w _ (mem_of_mem_nhds (box_nhds h₁ h₂))]
    cases b <;> simp [Causal.Exterior.direction]

def V (N : ℕ) (Ξ h : ℝ) (q : Class α D C d R) :=
  Synthesis.rotatedGradient (plane N Ξ h (potential q))

theorem V_smooth (hΞ : 0 < Ξ) (hh : 0 < h) (N : ℕ) (q : Class α D C d R) :
    ContDiff ℝ ∞ (V N Ξ h q) :=
  stream_smooth (plane_smooth hΞ hh _ _)

theorem V_close (q : Class α D C d R) (hR : 2 ≤ R) (hd : 0 < d) (hdr : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (hsc : Scales (constant C) d Ξ N)
    (hh : 0 < h) (hhΞ : h ≤ Ξ) (hcell : 4*R < 2*π/h)
    (w : Word) (hw : w.length+3 ≤ N) {z : Point} (hx : |z.1| ≤ R) (hy : |z.2| ≤ 2) :
    ‖ambient w (V N Ξ h q) z - coord q w z‖ ≤
      errorBudget (constant C) (R*D^(-(α-1)/2)) R Ξ N := by
  have hr : 0 < R := by linarith
  have hφ := gevrey q hR hd hdr hD hC
  have hN := class_data q hR hd hdr hD hC (N := N) (by omega)
  have hP := plane_smooth hsc.pos hh N (potential q)
  have hs := word_length w
  have he (i j : ℕ) (hij : i+j = w.length+1) :=
    hφ.approximate hN hsc hh hhΞ hcell
      (i := i) (j := j) (by omega) (by omega) (x := z.1) (by linarith) hy
  rw [← ambient_potential q hr w (by linarith) (by linarith),V,
    ambient_stream hP,ambient_stream hφ.smooth,Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,neg_sub_neg,max_le_iff]
  exact ⟨he _ _ (by omega),(abs_sub_comm _ _).trans_le (he _ _ (by omega))⟩

theorem V_close_input {f : Point → Point} (ha : Admissible α D C d R f)
    (hR : 2 ≤ R) (hd : 0 < d) (hdr : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (hsc : Scales (constant C) d Ξ N)
    (hh : 0 < h) (hhΞ : h ≤ Ξ) (hcell : 4*R < 2*π/h)
    (w : Word) (hw : w.length+3 ≤ N) {z : Point} (hx : |z.1| ≤ R) (hy : |z.2| ≤ 2) :
    ‖ambient w (V N Ξ h (bundle (by linarith : 0 < R) ha)) z - within R w f z‖ ≤
      errorBudget (constant C) (R*D^(-(α-1)/2)) R Ξ N := by
  have hz : z ∈ box R := mem_box_iff.mpr ⟨by linarith,by linarith⟩
  rw [← bundle_coord (by linarith) ha w hz]
  exact V_close _ hR hd hdr hD hC hsc hh hhΞ hcell w hw hx hy

theorem V_bound (q : Class α D C d R) (hR : 2 ≤ R) (hd : 0 < d) (hdr : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (hN : 3 ≤ N) (hsc : Scales (constant C) d Ξ N)
    (hh : 0 < h) {W : ℤ → ℝ} (hw : Summable W)
    (hb : ∀ n, gradientUnit (constant C) (R*D^(-(α-1)/2)) d R N * bandHeight Ξ h n ≤ W n)
    (w : Word) {z : Point} (hy : |z.2| ≤ 2) :
    ‖ambient w (V N Ξ h q) z‖ ≤ ∑' n, W n := by
  have he (i j : ℕ) (hij : 0 < i+j) :=
    mixed_bound (class_data q hR hd hdr hD hC hN) hsc hh hij z.1 hy hw hb
  rw [V,ambient_stream (plane_smooth hsc.pos hh _ _),Prod.norm_def]
  simp only [norm_neg,Real.norm_eq_abs,max_le_iff]
  exact ⟨he _ _ (by omega),he _ _ (by omega)⟩

theorem V_continuous {X : Type*} [TopologicalSpace X] {q : X → Class α D C d R}
    {h : X → ℝ} {z : X → Point} (hR : 2 ≤ R) (hd : 0 < d) (hdr : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (hq : Continuous q) (hh : Continuous h)
    (hz : Continuous z) (N : ℕ) (hΞ : 0 < Ξ)
    {h₀ : ℝ} (hp : 0 < h₀) (hlo : ∀ t, h₀ ≤ h t) (w : Word) :
    Continuous fun t => ambient w (V N Ξ (h t) (q t)) (z t) := by
  have he (t : X) := ambient_stream (plane_smooth hΞ (hp.trans_le (hlo t)) N (potential (q t))) w
  simp_rw [V,he]
  have hc := plane_mixed_continuous hR hd hdr hD hC hq hh hz.fst hz.snd N hΞ hp hlo
  exact (hc _ _).neg.prodMk (hc _ _)

end GsqgSingular.PreparedOld
