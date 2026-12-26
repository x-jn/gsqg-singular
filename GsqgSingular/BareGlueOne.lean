/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueBudget

@[expose] public section

/-!
# Physical wave estimates on one closed piece
-/

noncomputable section
open Set Filter Real
open scoped ContDiff Topology
namespace GsqgSingular.BareGlue
open MovingFrame
open UniformDecay (time)
open GlobalEnergy (SupBound FinReg factor shifted)
open PV.Convolution (component)
open BareTangent (bareEstimate moving)

variable {R S T t w α d a A E q K : ℝ} {M : ℝ → Mat} {m : ℕ}
  {U : Velocity} {u : TorusFlow.Regular T U} {P W Wb : Path} {F : Frame S M}
  {θ f g v p r : Field} {Y : Point → Point} {Ω : Set Point}

theorem subtract_rate {L τ : ℝ} (hL : 0 < L) (hτ : 0 ≤ τ) (hT : L+τ ≤ T)
    (hw : Track L 6 (shifted τ W) (time L (shifted τ W)))
    (hs : Track T 6 Wb (time T Wb)) :
    Track L 6 (shifted τ (W-Wb)) (time L (shifted τ (W-Wb))) ∧
    ∀ r ∈ Icc 0 L, time T Wb (r+τ) + time L (shifted τ (W-Wb)) r =
      time L (shifted τ W) r := by
  have hh := hw.sub (hs.slide hτ hT)
  refine ⟨hh.with_time hL, fun r hr => ?_⟩
  have he : time L (shifted τ (W-Wb)) r =
      time L (shifted τ W) r - time T Wb (r+τ) := hh.actual hL hr
  rw [he]
  abel

theorem profile_bound (hw : 0 < w) (hs : T ≤ S)
    (hc : Confined R v) (hR : 2*F.δ w t*R < 1)
    (hq : 2 ≤ q) (hK : 493 ≤ K) (ht : t ∈ Icc 0 T)
    (h : bareEstimate (moving F α w d a) u a q m f Ω P)
    (hv : ContDiff ℝ (8:ℕ) v) (hV : PlaneBound 8 v (q^K)) :
    let G := paste (F.δ w t) (F.e t) (P t) v
    FinReg 8 G ∧ SupBound (F.δ w t) 8 G (q^(K+1)) := by
  have hδ := F.δ_pos hw (Icc_subset_Icc_right hs ht)
  have he := F.unit _ (Icc_subset_Icc_right hs ht)
  have h' := bare_word h ht hδ (show 8 ≤ 41 by decide)
  have h₁ := paste_bound hc hδ he hR hv hV h'.1 h'.2
  exact ⟨h'.1.add (hc.regular hδ he hR hv),fun j hj x =>
    (h₁ j hj x).trans (profile_cost hq hK le_rfl)⟩

def accurate (α d ν R M : ℝ) (U : Point → Point) (g p : Field) : Prop :=
  let s := material α d ν U g p
  ContDiff ℝ (6:ℕ) s ∧ JetBound (2*R) 6 s (exp (-240*M))


/-- Direct use of the bare residual, with the actual compact velocity
of the younger profile. All error budgets are measured in normalized
coordinates before the final change back to the physical torus. -/
theorem single_bound (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hdr : d < R)
    (hw : 0 < w) (hs : T ≤ S) (ht : t ∈ Icc 0 T) (hR : 2*F.δ w t*R < 1)
    (hU : TorusFlow.Family (fun s : Icc 0 T => U s))
    (h : bareEstimate (moving F α w d a) u a q m f Ω P)
    (hc : Confined R v) (hr : Confined R r)
    (hθ : ContDiff ℝ 1 θ) (hp : Periodic θ) (hn : NearFrame (F.δ w t) (F.e t) R θ)
    (hy : ∀ y, ‖y‖ ≤ 3*R → 1/2 ≤ |y.2| → young F α d w t θ y = Y y)
    (hyf : ContDiff ℝ (6:ℕ) Y)
    (hye : ∀ i, JetBound (2*R) 6 (fun x => component i (Y x)) E)
    (hP : ∀ y, ‖y‖ ≤ 3*R → |y.2| ≤ 1/2 → P t (F.A w t y) = g y)
    (hflat : ∀ y, ‖y‖ ≤ 3*R → |y.2| ≤ 1/2 → g y + v y = 1)
    (hreg : FinReg 6 (joinResidual F α d w t a (U t) θ (P t) (time T P t) v r))
    (hg : ContDiff ℝ (7:ℕ) g) (hv : ContDiff ℝ (8:ℕ) v)
    (hM : 4 ≤ q^m) (hcost : EarlyKernel.cost α ≤ exp (q^m))
    (hν : |factor α a (F.δ w t)| ≤ exp (q^m))
    (hA : 0 ≤ A) (hA' : A ≤ exp (q^m)) (hE : 0 ≤ E) (hE' : E ≤ exp (q^m))
    (hj : JetBound (3*R) 7 ((P t ∘ F.A w t) - g) (exp (-400*q^m)))
    (hv' : PlaneBound 8 v A)
    (hW : accurate α d (factor α a (F.δ w t)) R (q^m) (wind F w U t+Y) (g+v) (p+r))
    (hS : accurate α d (factor α a (F.δ w t)) R (q^m) (wind F w U t) g p) :
    SupBound (F.δ w t) 6 (joinResidual F α d w t a (U t) θ (P t) (time T P t) v r)
      (exp (-80*q^m)) := by
  have ht' := Icc_subset_Icc_right hs ht
  have hv₀ : ContDiff ℝ (7:ℕ) v := hv.of_le (by norm_num)
  have hwave : JetBound (3*R) 7 v A := on_box_of_iterated hv₀ fun j hj x _ =>
    hv' j (by omega) x
  have hout := bare_residual ha hb hd hw hs hU h ht (show 6 ≤ 40 by decide)
  have h₀ := transition F ha hb hd hdr hw ht' hR ((bare_track h 6).value ht)
    hg hv₀ hc hr hθ hp hn hy hyf hye hP hflat hreg
    (exp_pos _).le (exp_pos _).le (exp_pos _).le (exp_pos _).le hA hE hj hwave hout hW hS
  exact fun j hj x => (h₀ j hj x).trans (transition_cost ha hM hcost hν hA hA' hE')

end GsqgSingular.BareGlue
