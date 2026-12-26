/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueSlice
public import GsqgSingular.BareGlueBare

@[expose] public section

/-!
# The residual on one physical time slice

The younger velocity may be replaced by its smooth separated
representative where the wave varies. The comparison below never
differentiates the younger velocity across the central plateau.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology Real
namespace GsqgSingular.BareGlue
open GlobalEnergy (Word SupBound FinReg frame factor)
open MovingFrame
open EarlyKernel (Kd)
open PV.Convolution (squareVelocity component)

variable {R D d δ α ν S t w a A B C H V E : ℝ} {e x z : Point} {M : ℝ → Mat} {n : ℕ}
variable {f g v p q r θ : Field} {U Y Yf : Point → Point}

theorem material_regular (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ (n+1 : ℕ) f) (hp : ContDiff ℝ n p)
    (hu : ContDiff ℝ n U) (ν : ℝ) :
    ContDiff ℝ n (material α d ν U f p) := by
  have hk : ContDiff ℝ n (ν • Kd α d f) :=
    contDiff_const.smul (EarlyKernel.Kd_regular ha hb hd hf)
  exact hp.add (advect_regular (hu.add hk) hf)

/-- The plateau and vertical separation suffice for equality of
germs. No jet bound on Y near the central axis occurs. -/
theorem material_plateau (hx : ‖x‖ < D)
    (hy : ∀ y, ‖y‖ ≤ D → 1/2 ≤ |y.2| → Y y = Yf y)
    (hf : ∀ y, ‖y‖ ≤ D → |y.2| ≤ 1/2 → f y = 1)
    (α d ν : ℝ) (U : Point → Point) (p : Field) :
    material α d ν (U+Y) f p =ᶠ[𝓝 x] material α d ν (U+Yf) f p := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hdy
  rcases lt_or_ge |y.2| (1/2) with h|h
  · have hz : f =ᶠ[𝓝 y] (fun _ => 1) := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hdy),
        continuous_snd.abs.continuousAt.eventually (gt_mem_nhds h)] with z hd hz
      exact hf z hd.le hz.le
    simp [material,advect,hz.fderiv_eq]
  simp only [material,advect,Pi.add_apply,hy _ hdy.le h]

def joinResidual (F : Frame S M) (α d w t a : ℝ) (U : Point → Point)
    (θ f p v r : Field) : Field :=
  actual α (F.δ w t*d) a (F.e t) U
    (squareVelocity α (F.δ w t*d) (transpose (F.e t)) θ)
    (paste (F.δ w t) (F.e t) f v) (p+patchRate F w t v r)

def young (F : Frame S M) (α d w t : ℝ) (θ : Field) :=
  normal F w t (squareVelocity α (F.δ w t*d) (transpose (F.e t)) θ)

variable {u : Velocity}

theorem residual_inner (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hdr : d < R) (hw : 0 < w) (ht : t ∈ Icc 0 S) (hR : 2*F.δ w t*R < 1)
    (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v)
    (hc : Confined R v) (hr : Confined R r)
    (hy : ∀ y, ‖y‖ ≤ 3*R → 1/2 ≤ |y.2| → young F α d w t θ y = Yf y)
    (hflat : ∀ y, ‖y‖ ≤ 3*R → |y.2| ≤ 1/2 → f (F.A w t y) + v y = 1)
    (hx : ‖x‖ ≤ 2*R) (a : ℝ) (u : Velocity) (p : Field) :
    joinResidual F α d w t a (u t) θ f p v r ∘ F.A w t =ᶠ[𝓝 x]
    material α d (factor α a (F.δ w t)) (wind F w u t + Yf)
      (f ∘ F.A w t + v) (pullRate (F.A w t) (F.dA w t) f p + r) := by
  have hg : ContDiff ℝ 1 (paste (F.δ w t) (F.e t) f v) := by
    have hp := (hc.regular (F.δ_pos hw ht) (F.unit _ ht) hR (n := 1)
      (by simpa using hv)).1
    exact hf.add (by simpa using hp)
  rw [joinResidual,actual_frame F ha hb hd hw ht hg]
  refine Filter.EventuallyEq.trans ?_
    (material_plateau (by linarith : ‖x‖ < 3*R) hy
      (f := (f ∘ F.A w t)+v) hflat α d _ (wind F w u t) _)
  exact material_germ ha hb hd (by linarith : 2*R+d < 3*R) hx
    (fun _ hz => paste_pull F hw ht hc hR hz f)
    (fun _ hz => paste_rate_pull F hw ht hc hr hR hf hv hz p)
    (fun _ _ => rfl) _

theorem residual_outer (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hdr : d < R) (hw : 0 < w) (ht : t ∈ Icc 0 S) (hR : 2*F.δ w t*R < 1)
    (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v)
    (hc : Confined R v) (hr : Confined R r)
    (hθ : ContDiff ℝ 1 θ) (hp : Periodic θ)
    (hn : NearFrame (F.δ w t) (F.e t) R θ)
    (hx : x ∈ cell) (hx' : 2*R < ‖F.B w t x‖) (a : ℝ) (U : Point → Point) (p : Field) :
    joinResidual F α d w t a U θ f p v r =ᶠ[𝓝 x]
      actual α (F.δ w t*d) a (F.e t) U 0 f p := by
  have hδ := F.δ_pos hw ht
  have he := F.unit _ ht
  have h' := hc.regular hδ he hR (n := 1) (by simpa using hv)
  have hg : ContDiff ℝ 1 (paste (F.δ w t) (F.e t) f v) :=
    hf.add (by simpa using h'.1)
  have hpr : Periodic (patchRate F w t v r) := BareTangent.fold_periodic _
  refine actual_exterior F ha hb hw ht hd hR hdr.le hg hf hθ ?_ ?_ hp ?_ ?_ hn hx
    (by linarith) a U
  · simpa only [paste,add_sub_cancel_left] using h'.2
  · simpa only [add_sub_cancel_left] using hpr
  · simpa only [paste,add_sub_cancel_left] using hc.near hδ he hR
  · simpa only [add_sub_cancel_left] using patchRate_near F hw ht hc hr hR

theorem residual_transfer (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hdr : d < R) (hw : 0 < w) (ht : t ∈ Icc 0 S) (hR : 2*F.δ w t*R < 1)
    (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v)
    (hc : Confined R v) (hr : Confined R r)
    (hθ : ContDiff ℝ 1 θ) (hp : Periodic θ)
    (hn : NearFrame (F.δ w t) (F.e t) R θ)
    (hy : ∀ y, ‖y‖ ≤ 3*R → 1/2 ≤ |y.2| → young F α d w t θ y = Yf y)
    (hflat : ∀ y, ‖y‖ ≤ 3*R → |y.2| ≤ 1/2 → f (F.A w t y) + v y = 1)
    (hreg : FinReg n (joinResidual F α d w t a (u t) θ f p v r))
    (hA : 0 ≤ A)
    (hin : JetBound (2*R) n
      (material α d (factor α a (F.δ w t)) (wind F w u t + Yf)
        ((f ∘ F.A w t) + v) (pullRate (F.A w t) (F.dA w t) f p + r)) A)
    (hout : SupBound (F.δ w t) n
      (actual α (F.δ w t*d) a (F.e t) (u t) 0 f p) B) :
    SupBound (F.δ w t) n (joinResidual F α d w t a (u t) θ f p v r)
      (max (2^n*A) B) := by
  refine transfer (F.δ_pos hw ht) (F.unit _ ht) hreg hA (R := 2*R) ?_ hout ?_
  · exact hin.congr fun _ hx => residual_inner F ha hb hd hdr hw ht hR hf hv hc hr
      hy hflat hx a u p
  · exact fun _ hx hx' => residual_outer F ha hb hd hdr hw ht hR hf hv hc hr
      hθ hp hn hx hx' a (u t) p

def transitionCost (α ν : ℝ) (n : ℕ) (A B C H V E : ℝ) :=
  max (2^n*(2^n*A+B+C + 2^(n+3) * EarlyKernel.cost α * |ν| * H * V +
    2^(n+1)*(E*H))) A

/-- Full-slice transfer. The three residuals on the right are measured
in physical, central and central coordinates respectively. The only
background norm in the cross terms is the small difference f−g after
pullback. -/
theorem transition (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hdr : d < R) (hw : 0 < w) (ht : t ∈ Icc 0 S) (hR : 2*F.δ w t*R < 1)
    (hf : ContDiff ℝ (n+1 : ℕ) f) (hg : ContDiff ℝ (n+1 : ℕ) g)
    (hv : ContDiff ℝ (n+1 : ℕ) v)
    (hc : Confined R v) (hr : Confined R r)
    (hθ : ContDiff ℝ 1 θ) (hp : Periodic θ)
    (hn : NearFrame (F.δ w t) (F.e t) R θ)
    (hy : ∀ y, ‖y‖ ≤ 3*R → 1/2 ≤ |y.2| → young F α d w t θ y = Yf y)
    (hyf : ContDiff ℝ n Yf)
    (hye : ∀ i, JetBound (2*R) n (fun x => component i (Yf x)) E)
    (hfg : ∀ y, ‖y‖ ≤ 3*R → |y.2| ≤ 1/2 → f (F.A w t y) = g y)
    (hflat : ∀ y, ‖y‖ ≤ 3*R → |y.2| ≤ 1/2 → g y + v y = 1)
    (hreg : FinReg n (joinResidual F α d w t a (u t) θ f p v r))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hH : 0 ≤ H) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hj : JetBound (3*R) (n+1) ((f ∘ F.A w t) - g) H)
    (hwave : JetBound (3*R) (n+1) v V)
    (hout : let b := actual α (F.δ w t*d) a (F.e t) (u t) 0 f p
      FinReg n b ∧ SupBound (F.δ w t) n b A)
    (hW : let b := material α d (factor α a (F.δ w t)) (wind F w u t+Yf) (g+v) (q+r)
      ContDiff ℝ n b ∧ JetBound (2*R) n b B)
    (hS : let b := material α d (factor α a (F.δ w t)) (wind F w u t) g q
      ContDiff ℝ n b ∧ JetBound (2*R) n b C) :
    SupBound (F.δ w t) n (joinResidual F α d w t a (u t) θ f p v r)
      (transitionCost α (factor α a (F.δ w t)) n A B C H V E) := by
  have he := F.unit _ ht
  have hf' : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hv' : ContDiff ℝ 1 v := hv.of_le (by simp)
  have hy' := (fun y hy h => (congrArg (· + v y) (hfg y hy h)).trans (hflat y hy h))
  have h₀ := hout.1.1.comp (F.A w t).contDiff
  have e₀ := frame_bound he hout.1 hout.2 hA (2*R)
  change JetBound (2*R) n
    (actual α (F.δ w t*d) a (F.e t) (u t) 0 f p ∘ F.A w t) _ at e₀
  rw [actual_bare F ha hb hd hw ht hf'] at e₀ h₀
  have hs := EarlyKernel.cost_pos ha
  have hinner := material_bound ha hb hd (by linarith : 2*R+d ≤ 3*R)
    (hf.comp (F.A w t).contDiff) hg hv hH hV hj hwave (Y := Yf)
    (fun _ _ _ => rfl) hyf hE hye hfg h₀ hW.1 hS.1 e₀ hW.2 hS.2
  exact residual_transfer F ha hb hd hdr hw ht hR hf' hv' hc hr hθ hp hn hy hy'
    hreg (by positivity) hinner hout.2

end GsqgSingular.BareGlue
