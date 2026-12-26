/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowLadder

@[expose] public section

/-!
# The physical switch for a noninitial row

The inverse clock used by the graph must start at the same switch as
the one entering the velocity estimate. On the last strain interval the
frequency equation fixes this switch uniquely, even when a different
choice function was used by the construction of the graph.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter Real MovingFrame Scales FrameChain
open StripTimes (q nextScale exponent tendsto_q)
open TimeChange (Late speed freq)
open StretchClock (Ready)
set_option maxRecDepth 4096

variable {α b c C τ c₀ f : ℝ} {d : WaveBounds} {i : ℕ} {p : Stage b}

def Crossing (α τ f : ℝ) (i : ℕ) (p : Stage b) (a : ℝ) : Prop :=
  a ∈ Ioo (T b - τ*(L b i)^40/(H b i)) (T b) ∧
    TimeChange.freq f (T b) p.F.g a = (Q b (i+1)) ^ exponent α

def RowClocks (d : WaveBounds) (α b c C τ c₀ : ℝ) : Prop :=
  ∀ i, ∀ p : Stage b, p.admissible c C τ i → ∀ f ∈ Icc d.lo d.hi,
    let D := FirstScale.duration c₀ f (L b (i+1))
    let ν := p.speed α i
    (∃! a, Crossing α τ f i p a) ∧
    ∀ a, Crossing α τ f i p a → 0 < a ∧
      (∫ t in (0:ℝ)..a, ν t) ≤ Q b (i+1) ^ (-1000:ℝ) ∧
      Ready a (T b) D (H b (i+1)) ν ∧
      Late a (T b) α C (L b i) (Q b (i+1)) D f p.F.g p.ref (TimeChange.transverse p.F) ν

theorem row_data (hb : 8 ≤ b) (hl : 2 ≤ L b i) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hp : p.admissible c C τ i) :
    TimeChange.Data (T b) (H b i) c C τ (L b i) (L b (i+1)) (Q b (i+1)) p.F p.ref := by
  have hb₀ : 0 < b := by linarith
  have h₈ := hb.trans (log_L_ge_base hb₀ 0)
  have h₀ := L_pos b 0
  obtain ⟨hw,htime⟩ := Ladder.window_le_final h₈ h₀ ht.le ht' i
  rw [(ladder b i).1,(ladder b i).2.2] at hw
  have hL : L b 0 ≤ L b (i+1) := (L_strictMono hb₀).monotone (Nat.zero_le _)
  have hQ := H_le_Q_cube b (i+1)
  rw [H_succ] at hQ
  exact LaterStretch.Member.data hp (one_le_H _ _) hQ (pow_le_pow_left₀ h₀.le hL 40)
    (hw.trans htime) ((Ladder.p_bound h₈ h₀ i).trans hl)

set_option maxHeartbeats 600000 in
theorem eventually_row_clocks (hd : d.good) (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (ht : 0 < τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) :
    ∀ᶠ b : ℝ in atTop, RowClocks d α b c C τ c₀ := by
  have hα := zero_lt_one.trans ha
  have hlo := hd.2.2.1
  have he := TimeChange.st_t hα hu hc hC hlo hd.2.2.2.1 ht h₀
  have hq := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_q
  filter_upwards [eventually_ge_atTop 8,eventually_all_L (eventually_ge_atTop (2:ℝ)),
    eventually_all_L he,eventually_all_L (hq.eventually (gt_mem_nhds hlo))] with b hb hL h hq'
  intro i p hp f hf D ν
  have hx := row_data hb (hL i) ht ht' hp
  have heL : nextScale (L b i) = L b (i+1) := (L_succ b i).symm
  have heQ : q (L b i) = Q b (i+1) := by rw [q,heL]; rfl
  have he' := h i f hf (T b) (H b i) p.F p.ref
  rw [heQ,heL] at he'
  obtain ⟨a,ha',ha'',huniq,_,_,hcost,hlate⟩ := (he' hx).joining
  have hQ : Q b (i+1) ^ (-(1/2):ℝ) ≤ f := by
    rw [← heQ]
    exact le_trans (show q (L b i) ^ (-(1/2):ℝ) < d.lo from hq' i).le hf.1
  have ha₀ := (sub_nonneg.mpr hx.window).trans_lt ha'.1
  have hf' := hlo.trans_le hf.1
  have hD : 0 ≤ D := by
    have hl := L_pos b (i+1)
    unfold D FirstScale.duration FirstScale.growth
    positivity
  have hs : Late a (T b) α C (L b i) (Q b (i+1)) D f p.F.g p.ref (TimeChange.transverse p.F) ν := by
    unfold ν Stage.speed
    rw [H_succ]
    exact hlate
  have hs₀ : (∫ t in (0:ℝ)..a, ν t) ≤ Q b (i+1) ^ (-1000:ℝ) := by
    unfold ν Stage.speed
    rw [H_succ]
    exact hcost
  have unique : ∀ r, Crossing α τ f i p r → r = a :=
    fun r hr => huniq r (Ioo_subset_Icc_self hr.1) hr.2
  refine ⟨⟨a,⟨ha',ha''⟩,unique⟩,?_⟩
  intro r hr
  rw [unique r hr]
  exact ⟨ha₀,hs₀,StretchClock.ready p.F hs ha₀.le hD (H_pos _ _) hα hu hf' hQ,hs⟩

end GsqgSingular.OldFlow
end
