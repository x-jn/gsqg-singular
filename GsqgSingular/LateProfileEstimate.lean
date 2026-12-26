/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileRatio
public import GsqgSingular.LateProfileClassical
public import GsqgSingular.MovingProfileRegion
public import GsqgSingular.PacketBudgetGraph

@[expose] public section

/-!
# Physical size and the central carrier after the last correction

The true clock need not agree with the carrier scale before the
crossing. In the overlap both estimates hold, including at the
closed left endpoint of the active interval.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.LateProfile.Lattice
open StripTimes PacketBudget
open GraphLevel (Event bands unique_bands)
open GraphLevel.Estimates (Bounded domain rescale)
open MovingProfile (carrierRemainder)
open Horizontal Horizontal.Capped LateGraph

variable {α l a t D R e K : ℝ} {m : ℕ}

def graphPrice (D : ℝ) (m : ℕ) := D + 2^m + 1

theorem graphPrice_one (hD : 0 ≤ D) (m : ℕ) : 1 ≤ graphPrice D m := by
  unfold graphPrice
  linarith only [hD,show (0:ℝ) ≤ 2^m by positivity]

theorem price_small (hD : 0 ≤ D) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop,
      1 ≤ nextScale l ∧ graphPrice D m ≤ nextScale l ∧
      graphPrice D m * epsilon l^3 ≤ epsilon l^2 ∧
      graphPrice D m * (start l + epsilon l^2) ≤ 1/32 := by
  let A := graphPrice D m
  have hp : 1 ≤ A := graphPrice_one hD m
  have hc : 0 < A := zero_lt_one.trans_le hp
  filter_upwards [tendsto_next.eventually_ge_atTop (64*A),
    eps_small (show 0 < 1/(64*A) by positivity) 0] with l hL he
  rw [Real.rpow_zero,one_mul,le_div_iff₀ (by positivity)] at he
  have hL₁ : 1 ≤ nextScale l := by linarith
  have he₀ := epsilon_pos l
  have h₁ : A * epsilon l ≤ 1/64 := by linarith only [he]
  have he₁ : epsilon l ≤ 1 := by nlinarith only [hp,h₁,he₀]
  refine ⟨hL₁,by linarith only [hc,hL],?_,?_⟩
  · change A * epsilon l ^ 3 ≤ _
    rw [show A * epsilon l ^ 3 = (A * epsilon l) * epsilon l^2 by ring]
    exact mul_le_of_le_one_left (sq_nonneg _) (by linarith only [h₁])
  · have hs : start l ≤ 1 / nextScale l := by
      rw [one_div,← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
    have ha : A * (1 / nextScale l) ≤ 1/64 := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (zero_lt_one.trans_le hL₁)]
      linarith only [hL]
    change A * (start l + epsilon l^2) ≤ _
    have he₂ : epsilon l^2 ≤ epsilon l := by
      rw [sq]
      exact mul_le_of_le_one_right he₀.le he₁
    rw [mul_add]
    linarith only [(mul_le_mul_of_nonneg_left hs hc.le).trans ha,
      (mul_le_mul_of_nonneg_left he₂ hc.le).trans h₁]

/-- Control of the remainder in the physical box. Only differentiability
within the closed label bands at the point of evaluation is used. -/
def AtCenter (e : ℝ) (m : ℕ) (R A : ℝ) (f : Field) : Prop :=
  ∀ z ∈ domain e, |z.1| ≤ R → ContDiffWithinAt ℝ m f (domain e) z ∧
    ∀ j ≤ m, ‖iteratedFDerivWithin ℝ j f (domain e) z‖ ≤ A

theorem AtCenter.of_bounded {f : Field} (hf : Bounded (domain e) m D f) :
    AtCenter e m R D f :=
  fun z hz _ => ⟨hf.reg _ hz,fun j hj => hf.bound j hj z hz⟩

theorem AtCenter.enlarge {f : Field} (hf : AtCenter e m R D f) (h : D ≤ a) :
    AtCenter e m R a f :=
  fun z hz hR => ⟨(hf z hz hR).1,fun j hj => ((hf z hz hR).2 j hj).trans h⟩

theorem AtCenter.congr {f g : Field} (hf : AtCenter e m R D f) (h : EqOn g f (domain e)) :
    AtCenter e m R D g := by
  intro z hz hR
  refine ⟨(hf z hz hR).1.congr (fun _ hx => h hx) (h hz),fun j hj => ?_⟩
  rw [iteratedFDerivWithin_congr h hz]
  exact (hf z hz hR).2 j hj

theorem AtCenter.congr_on_box {Δ : ℝ} {f g : Field} (hr : |a| * R < Δ)
    (h : ∀ x : Point, x ∈ domain e → |a*x.1| ≤ Δ → g x = f x)
    (hf : AtCenter e m R D f) :
    AtCenter e m R D g := by
  intro z hz hx
  obtain ⟨hreg,hbound⟩ := hf z hz hx
  have hr' : |a*z.1| < Δ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_lt hr
  have h₀ := h z hz hr'.le
  have h₁ : g =ᶠ[𝓝[domain e] z] f := by
    have hc : Continuous (fun p : Point => |a*p.1|) := by fun_prop
    filter_upwards [self_mem_nhdsWithin,
      (hc.continuousWithinAt (s := domain e) (x := z)).preimage_mem_nhdsWithin
        (Iio_mem_nhds hr')] with x hX h'
    exact h x hX (show |a*x.1| < Δ from h').le
  refine ⟨hreg.congr_of_eventuallyEq h₁ h₀,fun j hj => ?_⟩
  rw [h₁.iteratedFDerivWithin_eq h₀ j]
  exact hbound _ hj

theorem AtCenter.add {f g : Field} (he : 0 < e)
    (hf : AtCenter e m R D f) (hg : AtCenter e m R a g) :
    AtCenter e m R (D+a) (f+g) := by
  intro z hz hR
  obtain ⟨hf',hf₀⟩ := hf z hz hR
  obtain ⟨hg',hg₀⟩ := hg z hz hR
  refine ⟨hf'.add hg',fun j hj => ?_⟩
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have hk : (j : ℕ∞ω) ≤ m := by exact_mod_cast hj
  rw [iteratedFDerivWithin_add_apply (hf'.of_le hk) (hg'.of_le hk) hu hz]
  exact (norm_add_le _ _).trans (add_le_add (hf₀ j hj) (hg₀ j hj))

/-- Bounds required of the seed before applying any inverse. -/
def SeedBounds (e l D R : ℝ) (m : ℕ) (P : Moving) (s : P.Time)
    (f w : Field) : Prop :=
  (s.val ≤ -P.S → Bounded (domain e) m (D*epsilon l^3) f) ∧
  (-P.S ≤ s.val → Bounded (domain e) m (D*P.r s) f ∧
    AtCenter e m R (D*(nextScale l)^(-76:ℝ)*P.r s) (f-w))

def FinalBounds (e l D R : ℝ) (m : ℕ) (P : Moving) (s : P.Time)
    (f w : Field) : Prop :=
  Bounded (domain e) m (1/32) f ∧
    (s.val ≤ -P.S → Bounded (domain e) m (epsilon l^2) f) ∧
    (-P.S ≤ s.val → Bounded (domain e) m
      (graphPrice D m * (P.r s + epsilon l^2)) f ∧
        AtCenter e m R (nextScale l^(-75:ℝ)*P.r s+epsilon l^2) (f-w))

theorem final_of_parts {P : Moving} {s : P.Time} {b f w g z : Field}
    (he : 0 < e) (hD : 0 ≤ D) (hL : 1 ≤ nextScale l)
    (hg : graphPrice D m ≤ nextScale l)
    (hp : graphPrice D m * epsilon l^3 ≤ epsilon l^2)
    (hs : graphPrice D m * (start l + epsilon l^2) ≤ 1/32)
    (hr : P.r s ≤ start l)
    (hb : Bounded (domain e) m (2^m*epsilon l^3) b)
    (hf : SeedBounds e l D R m P s f w)
    (hg₀ : s.val ≤ -P.S → Bounded (domain e) m (epsilon l^3) g)
    (hg₁ : -P.S ≤ s.val → Bounded (domain e) m
      (epsilon l^3 + nextScale l^(-76:ℝ)*P.r s) g)
    (hz : EqOn z (b+f+g) (domain e)) :
    FinalBounds e l D R m P s z w := by
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have hc := graphPrice_one hD m
  have hc₀ := zero_le_one.trans hc
  have hε := epsilon_pos l
  have hh := P.r_pos s
  have hn : 0 < nextScale l := zero_lt_one.trans_le hL
  have ha : (2:ℝ)^m * epsilon l^3 + epsilon l^3 ≤ epsilon l^2 := by
    unfold graphPrice at hp
    linarith only [hp,mul_nonneg hD (pow_nonneg hε.le 3)]
  have ei (h : s.val ≤ -P.S) : Bounded (domain e) m (epsilon l^2) z := by
    apply ((Primitive.add_bound hu (Primitive.add_bound hu hb (hf.1 h))
      (hg₀ h)).congr hz).enlarge
    unfold graphPrice at hp
    linarith only [hp]
  have ej (h : -P.S ≤ s.val) : Bounded (domain e) m
      (graphPrice D m * (P.r s + epsilon l^2)) z := by
    apply ((Primitive.add_bound hu (Primitive.add_bound hu hb (hf.2 h).1)
      (hg₁ h)).congr hz).enlarge
    rw [mul_add]
    have hq := mul_le_of_le_one_left hh.le
      (Real.rpow_le_one_of_one_le_of_nonpos hL (show (-76:ℝ) ≤ 0 by norm_num))
    have hw := le_mul_of_one_le_left (sq_nonneg (epsilon l)) hc
    have hq' : (D+1) * P.r s ≤ graphPrice D m * P.r s := by
      apply mul_le_mul_of_nonneg_right _ hh.le
      unfold graphPrice
      linarith only [show (0:ℝ) ≤ 2^m by positivity]
    linarith only [ha,hw,hq,hq']
  refine ⟨?_,ei,fun h => ⟨ej h,?_⟩⟩
  · rcases le_total s.val (-P.S) with h|h
    · exact (ei h).enlarge ((le_mul_of_one_le_left (sq_nonneg _) hc).trans
        ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hh.le.trans hr)) hc₀).trans hs))
    · exact (ej h).enlarge ((mul_le_mul_of_nonneg_left
        (add_le_add hr le_rfl) hc₀).trans hs)
  · have hc₁ := AtCenter.of_bounded (R := R) hb
    have hc₂ := AtCenter.of_bounded (R := R) (hg₁ h)
    have heq : EqOn (z-w) (b+(f-w)+g) (domain e) := by
      intro x hx
      simp only [Pi.sub_apply,hz hx,Pi.add_apply]
      ring
    apply ((AtCenter.add he (AtCenter.add he hc₁ (hf.2 h).2) hc₂).congr heq).enlarge
    · have hq : D+1 ≤ nextScale l := by
        unfold graphPrice at hg
        linarith only [hg,show (0:ℝ) ≤ 2^m by positivity]
      have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq
        (Real.rpow_pos_of_pos hn (-76)).le) hh.le
      rw [show nextScale l * nextScale l ^ (-76:ℝ) =
          nextScale l ^ (-75:ℝ) from by
        rw [show (-75:ℝ) = 1 + (-76:ℝ) by norm_num,Real.rpow_add hn,Real.rpow_one]] at hw
      linarith only [ha,hw]

open Propagator

theorem estimate {d M β : ℝ} (hd : 0 < d) (hM : 1 ≤ M)
    (hm : 1 ≤ m) (hD : 0 ≤ D) (hβ : ballPower α m ≤ β) (b c : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving, P.L = nextScale l → P.B = q l ^ c →
      P.η = jetRatio α P.L → P.r₀ = start l → d*nextScale l ≤ P.h*P.S →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
        {G : Grid} {e K a t R : ℝ} {σ : ℝ → ℝ}
        {O : Observation (VerticalJet.domain e) m E}
        {u v f : P.Paths G K (VerticalJet.domain e) m} {Z : Event → ℝ}
        {w : Field},
      0 < e → e ≤ 1/10 → ∀ hs : σ t ∈ Icc P.a 0,
      (∀ j, LateGraph.symbol (G.freq j) • coeff u j = coeff v j) →
      (P.Z O).mass (v-f) ≤ (nextScale l)^(-β) →
      |a| ≤ q l ^ b → (-P.S ≤ σ t → |a| ≤ M) →
      Bounded (domain e) m (2^m*epsilon l^3) (rescale Z t a) →
      SeedBounds e l D R m P ⟨σ t,hs⟩ (rescale (sheet σ f) t a) w →
      FinalBounds e l D R m P ⟨σ t,hs⟩
        (rescale (Primitive.graph Z (sheet σ u)) t a) w := by
  filter_upwards [price_small hD m,correction_bound hd hM hβ b c] with l hA hc
  intro P hL hB hη hr hS E _ _ G e K a t R σ O u v f Z w he he' hs hx hv ha ha' hZ hf
  let s : P.Time := ⟨σ t,hs⟩
  have hh : P.r₀ ≤ 1 := hr.le.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hA.1 (by norm_num : (-78:ℝ) ≤ 0))
  have hs' : P.r s ≤ start l := by
    rw [← hr]
    exact (P.r_mono s.property.2).trans (by
      simp [Moving.r,Propagator.amplitude])
  have hw := hc P hL hB hη hh hS he he' (realizes_field (v-f) s) hv ha ha'
  refine final_of_parts he hD hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hs' hZ hf hw.1 hw.2 ?_
  intro z hz
  rw [graph_rescale hm hs hx Z a hz,Pi.add_apply,Pi.add_apply,Pi.add_apply]
  unfold rescale
  rw [sheet_eq v hs,sheet_eq f hs,field_sub]
  dsimp only [s]
  ring

end GsqgSingular.LateProfile.Lattice
