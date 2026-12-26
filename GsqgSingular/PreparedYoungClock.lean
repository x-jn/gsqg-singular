/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungContinuity
public import GsqgSingular.TrialSource

@[expose] public section

/-!
# Stability under a moving late clock

We allow the time coordinate, horizontal mesh and inverse clock speed
to vary with a trial. A common compact parameter set suffices, including
the constant extension on the left of a varying initial time.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace GsqgSingular.PreparedYoung
open Horizontal.Capped (Grid)

variable {f g k : Field}

theorem size_triangle (hf : Integrable f) (hg : Integrable g) (hk : Integrable k) :
    size (f-g) ≤ size (f-k) + size (k-g) := by
  unfold size
  rw [← integral_add (hf.sub hk).abs (hk.sub hg).abs]
  exact integral_mono (hf.sub hg).abs ((hf.sub hk).abs.add (hk.sub hg).abs)
    (fun x => abs_sub_le (f x) (k x) (g x))

theorem size_symm (f g : Field) : size (g-f) = size (f-g) :=
  integral_congr_ae (Eventually.of_forall (fun x => abs_sub_comm (g x) (f x)))

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {T : ℝ} {a : X → Path}

omit [TopologicalSpace Y] in
theorem source_joint (ha : TrialYoung.UniformL1 T a)
    {p : Filter Y} {u : Y → X} {s : Y → Icc 0 T} {x : X} {t : Icc 0 T}
    (hu : Tendsto u p (𝓝 x)) (hs : Tendsto s p (𝓝 t))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in p, size (a (u z) (s z) - a x t) < ε := by
  filter_upwards [hu.eventually (ha.2.2 x _ (half_pos he)),
    hs.eventually (ha.2.1 x t _ (half_pos he))] with z h₁ h₂
  refine (size_triangle (ha.1 (u z) _ (s z).property)
    (ha.1 x _ t.property) (ha.1 x _ (s z).property)).trans_lt ?_
  exact (add_lt_add (h₁ _ (s z).property) h₂).trans_eq (add_halves ε)


variable [CompactSpace Y] {τ : X → Y → Icc 0 T} {lam u : X → Y → ℝ}

def viewed (a : X → Path) (τ : X → Y → Icc 0 T) (x : X) (y : Y) := a x (τ x y)

theorem source_uniform (ha : TrialYoung.UniformL1 T a)
    (ht : Continuous (Function.uncurry τ)) (x : X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in 𝓝 x, ∀ y : Y, size (viewed a τ z y - viewed a τ x y) ≤ ε := by
  let P (z : X) (y : Y) := size (viewed a τ z y - viewed a τ x y) ≤ ε
  suffices ∀ᶠ z in 𝓝 x, ∀ y ∈ univ, P z y from
    this.mono fun z hz y => hz y (mem_univ _)
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro y _
  have ht' : Continuous (fun w : X × Y => τ x w.2) :=
    ht.comp (continuous_const.prodMk continuous_snd)
  have h₁ : ∀ᶠ w : X × Y in 𝓝 (x,y),
      size (a w.1 (τ w.1 w.2) - a x (τ x y)) < ε/2 :=
    source_joint ha continuous_fst.continuousAt ht.continuousAt (half_pos he)
  have h₂ : ∀ᶠ w : X × Y in 𝓝 (x,y),
      size (a x (τ x w.2) - a x (τ x y)) < ε/2 :=
    ht'.continuousAt.eventually (ha.2.1 x _ _ (half_pos he))
  filter_upwards [h₁,h₂] with w hw hw'
  refine (size_triangle (ha.1 w.1 _ (τ w.1 w.2).property)
    (ha.1 x _ (τ x w.2).property) (ha.1 x _ (τ x y).property)).trans ?_
  rw [size_symm (a x (τ x w.2))]
  exact (add_lt_add hw hw').le.trans_eq (add_halves ε)


theorem scalar_uniform (hu : Continuous (Function.uncurry u)) (x : X)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in 𝓝 x, ∀ y : Y, |u z y - u x y| ≤ ε := by
  let P (z : X) (y : Y) := |u z y - u x y| ≤ ε
  suffices ∀ᶠ z in 𝓝 x, ∀ y ∈ univ, P z y from
    this.mono fun z hz y => hz y (mem_univ _)
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro y _
  have hu' : Continuous (fun w : X × Y => u x w.2) :=
    hu.comp (continuous_const.prodMk continuous_snd)
  have h : |u x y - u x y| < ε := by simpa only [sub_self,abs_zero] using he
  exact (((hu.sub hu').abs.continuousAt (x:=(x,y))).eventually (gt_mem_nhds h)).mono
    fun _ h' => le_of_lt h'

theorem close_uniform (ha : TrialYoung.UniformL1 T a)
    (ht : Continuous (Function.uncurry τ)) (hl : Continuous (Function.uncurry lam))
    (hu : Continuous (Function.uncurry u)) (x : X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in 𝓝 x, ∀ y : Y, Close ε (viewed a τ z y) (viewed a τ x y)
      (lam z y) (lam x y) (u z y) (u x y) := by
  filter_upwards [source_uniform ha ht x he,scalar_uniform hl x he,scalar_uniform hu x he]
    with z hv hl' hu' y
  exact ⟨hv y,hl' y,hu' y⟩


theorem clock_continuity [Nonempty Y] {α d lo R K ρ M : ℝ}
    (hα : 1 < α) (h₂ : α < 2) (hd : 1 ≤ d) (hlo : 0 < lo) (hR : 0 ≤ R)
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hc : 4*ρ^2*K ≤ c₀^2*d*lo)
    (ha : TrialYoung.UniformL1 T a)
    (ht : Continuous (Function.uncurry τ)) (hl : Continuous (Function.uncurry lam))
    (hu : Continuous (Function.uncurry u))
    (hf : ∀ x y, DataBound R lo ρ M (viewed a τ x y) (lam x y) (u x y))
    (G : Grid) (m : ℕ) (x : X) :
    Tendsto (fun z => ∑' n, distance α d K ρ G m
      (viewed a τ z) (viewed a τ x) (lam z) (lam x) (u z) (u x) n) (𝓝 x) (𝓝 0) :=
  distance_tendsto hα h₂ hd hlo hR hρ hK hc hf (hf x)
    (fun _ he => close_uniform ha ht hl hu x he) G m

end GsqgSingular.PreparedYoung

