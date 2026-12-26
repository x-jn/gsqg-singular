/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowTail

@[expose] public section

/-!
# Strict support at the initial endpoint

The singleton time interval is treated directly. No continuation, clock
identity or differential inequality is assumed at that endpoint.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain FiniteHistory LayerScale
open TrialUpdate (Trials)
set_option maxRecDepth 4096

variable {α b first B S c C K J D t v : ℝ} {hα : 1 < α} {hu : α < 2}
    {n i : ℕ} {W : ℕ → Schauder.Window} {z : Trials W α b first c C}
    {y : ℕ → Stage b} {x : Point} {M : ℝ → Mat} {F : Frame (T b) M}

theorem Starts.lift (h : Starts n z) (hm : Antitone (initialRadius α b))
    (hy : x ∈ tsupport (TrialYoung.younger hα hu.le B n z i 0)) :
    ∃ k : Mode, PV.radius (x+lattice k) ≤ initialRadius α b i := by
  obtain ⟨j,hij,hj,hx⟩ := younger_support (hu := hu) hy
  rw [strip_initial] at hx
  obtain ⟨k,hk⟩ := initial_lift (Schauder.profile z _).regular.2 (h j hj) hx
  exact ⟨k,hk.trans (hm hij)⟩

private theorem start_budget {a r v s d : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hs : 0 < s)
    (ha : 0 < a) (hsep : 2*d/v ≤ s) (hr : 2*r ≤ a/2) :
    2*r*d/v ≤ s*a := by
  have hh := mul_le_mul_of_nonneg_right hr (div_nonneg hd hv.le)
  rw [mul_div_assoc] at hsep
  rw [mul_div_assoc]
  linarith only [hh,mul_le_mul_of_nonneg_right hsep ha.le,mul_pos hs ha]

theorem start_small (hv : 0 < v) (hsep : 2*w b i/v ≤ separation (L b i))
    (hr : 2*bareRadius α (L b i) (Q b (i+1)) ≤ allowance (L b i)/2)
    (hx : PV.radius x ≤ initialRadius α b i) :
    normE (F.B v 0 x) ≤ separation (L b i)*allowance (L b i) := by
  have ht := left_mem_Icc.mpr (T_pos b).le
  rw [normE_B F hv ht,Frame.δ,F.g_zero,div_one,normE_eq_radius]
  refine (div_le_div_of_nonneg_right hx hv.le).trans ?_
  exact start_budget (a := allowance (L b i)) (s := separation (L b i))
    (r := bareRadius α (L b i) (Q b (i+1))) hv (w_pos b i).le
    (exp_pos _) (exp_pos _) hsep hr

theorem start_inside (hb : 0 < b) (hm : Margins K J (L b i) (Q b i))
    (hx : normE (F.B v 0 x) ≤ separation (L b i)*allowance (L b i)) :
    Inside F v (L b i) 0 0 x := by
  have hl := one_lt_L hb i
  have hq := one_le_pow₀ (one_le_Q b i) (n := 6)
  have h₁ := (normE_fst _).trans hx
  have h₂ := (normE_snd _).trans hx
  have ha : 0 < target (L b i) := exp_pos _
  have hs : 0 ≤ separation (L b i)*allowance (L b i) := by
    unfold separation allowance
    positivity
  have hr : radius (L b i) ≤ target (L b i) := by
    unfold radius target
    rw [exp_le_exp]
    linarith only [rpow_nonneg (L_pos b i).le (9/10 : ℝ)]
  have hcharge : 2*(separation (L b i)*allowance (L b i)) ≤ target (L b i) := by
    linarith only [hm.early,hr,hs,mul_le_mul_of_nonneg_right hq hs]
  refine ⟨fun _ => by linarith only [h₁,h₂,hcharge],fun _ => ⟨?_,?_⟩⟩
  · have ha' : ((L b i)⁻¹)^38 ≤ 1 :=
      pow_le_one₀ (inv_pos.mpr (L_pos _ _)).le (inv_le_one_of_one_le₀ hl.le)
    linarith only [h₁,hcharge,ha,hm.late,ha',one_le_pow₀ hl.le (n := 6)]
  · have hi := pow_le_pow_of_le_one (inv_pos.mpr (L_pos b i)).le
      (inv_le_one_of_one_le₀ hl.le) (by decide : 37 ≤ 38)
    linarith only [h₂,hcharge,ha,hm.late,hi]

theorem Starts.zero (h : Starts n z) (hb : 0 < b) (hf : 0 < first)
    (hm : TailScales α b D)
    (h₀ : 2*w b 0/first ≤ separation (L b 0))
    (h₁ : ∀ i, 2*w b (i+1)/w b i ≤ separation (L b (i+1)))
    (hc : ∀ i, i+1 < n → TrialYoung.Inside b (y i) i 0) :
    Tight hα hu B 0 n z y := by
  constructor
  · intro t ht x hx hy
    obtain rfl : t = 0 := ht.2.antisymm ht.1
    obtain ⟨k,hk⟩ := h.lift (hu := hu) hm.1 hy
    obtain ⟨hr,hm',_,hw⟩ := hm.2 0
    exact (start_inside (F := FirstStretch.trivialFrame (T b)) hb hm'
      (start_small hf h₀ hw hk)).initial hx hf hm' hr
  · intro t ht i _ x hx hy
    obtain rfl : t = 0 := ht.2.antisymm ht.1
    obtain ⟨j,hij,hj,_⟩ := younger_support (hu := hu) hy
    obtain ⟨k,hk⟩ := h.lift (hu := hu) hm.1 hy
    obtain ⟨hr,hm',_,hw⟩ := hm.2 (i+1)
    exact (start_inside (F := (y i).F) hb hm'
      (start_small (w_pos _ _) (h₁ i) hw hk)).central hx (left_mem_Icc.mpr (T_pos b).le)
        (hc i (hij.trans_lt hj)) hm' hr

end GsqgSingular.OldFlow
end
