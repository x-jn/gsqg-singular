/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LayerGrowth
public import GsqgSingular.ScalesSummable
public import GsqgSingular.StripLimit

@[expose] public section

/-!
# Uniform summation of physical finite rows

The hypotheses on q are bounds on derivatives in units of the current
strip width. No summability of initial jets, prefix compactness or large
physical norm is an input here.
-/

noncomputable section
open Real Filter Set
open scoped Topology
namespace GsqgSingular.LayerScale
open SmoothStability SmoothLimit Scales StripLimit

abbrev Rows := ℕ → Lengths

def amplitudes (α b first : ℝ) (g : Rows) : Amplitude :=
  fun n i => amplitude α b first (g n) i

/-- Uniform order m bound on the rescaled strips, using the m-th
power of the width also for the lower derivatives. -/
def ScaledJets (b first : ℝ) (g : Rows) (q : Profile) (I : Set ℝ) (m : ℕ) : Prop :=
  ∃ D > 0, ∀ n i, i ≤ n → ∀ t ∈ I, ∀ v : List Bool, v.length ≤ m → ∀ x ∈ cell,
    width b first (g n) i t ^ m * |differential v (q n i t) x| ≤ D * Q b i ^ D

variable {b first c C α : ℝ} {g : Rows} {q : Profile} {m : ℕ} {I : Set ℝ}

def inverseCost (b K C : ℝ) (i : ℕ) :=
  K * exp (C * L b i ^ (4/5:ℝ)) / w b i

theorem inverseCost_subexponential (hb : 0 < b) {K : ℝ} (hK : 0 < K) (C : ℝ) :
    Subexponential b 1 (inverseCost b K C) :=
  ((Subexponential.const hb zero_lt_one hK).mul
    (Subexponential.exp_power hb (by norm_num : (4/5:ℝ) < 1) C)).div
      (Subexponential.scale_w hb 0 (by norm_num))

def majorant (α b first c C D K : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => first ^ α * (D * Q b 0 ^ D * first⁻¹ ^ m)
  | i+1 => H b (i+1) * (D * Q b (i+1) ^ D * inverseCost b K C i ^ m) *
            exp (-(α*c) * L b i)

theorem summable_majorant (hb : 0 < b) (hα : 0 < α) (hc : 0 < c)
    {K D : ℝ} (hK : 0 < K) (hD : 0 < D) (C first : ℝ) (m : ℕ) :
    Summable (majorant α b first c C D K m) := by
  rw [← summable_nat_add_iff 1]
  exact ((Subexponential.scale_H hb zero_lt_one 1).mul
    (((Subexponential.const hb zero_lt_one hD).mul
      ((Subexponential.scale_Q hb zero_lt_one 1).rpow D)).mul
        ((inverseCost_subexponential hb hK C).pow m))).summable_exp hb (mul_pos hα hc)

private theorem unscale {a δ K M : ℝ} (_ha : 0 ≤ a) (hd : 0 < δ) (hm : 0 ≤ M)
    (hk : δ⁻¹ ≤ K) (he : δ ^ m * a ≤ M) : a ≤ M * K ^ m := by
  calc
    a = (δ ^ m * a) * (δ⁻¹) ^ m := by rw [inv_pow]; field_simp
    _ ≤ _ := mul_le_mul he (pow_le_pow_left₀ (by positivity) hk m) (by positivity) hm

theorem jets (hb : 0 < b) (hα : 0 < α) (hc : 0 < c) (hf : 0 < first)
    (hg : ∀ n, Growth b c C n (g n)) (hI : I ⊆ Icc 0 (T b))
    {K : ℝ} (hK : 0 < K) (hu : ∀ n i, i ≤ n → ∀ t ∈ I,
      g n i t ≤ K * exp (C * L b i ^ (4/5:ℝ)))
    (hj : ScaledJets b first g q I m) :
    JetBound (amplitudes α b first g) q I m := by
  obtain ⟨D,hD,hj⟩ := hj
  refine ⟨_, summable_majorant hb hα hc hK hD C first m, ?_⟩
  intro n i hi t ht v hv x hx
  have he := hj n i hi t ht v hv x hx
  have hd := (hg n).width hf hi (hI ht)
  have ha : 0 < amplitude α b first (g n) i :=
    amplitude_pos hf fun _ h => (hg n).pos (h.le.trans hi)
      (right_mem_Icc.mpr (T_pos _).le)
  rw [amplitudes, abs_of_pos ha]
  have hm := mul_pos hD (Real.rpow_pos_of_pos (Q_pos b i) D)

  cases i with
  | zero =>
    rw [amplitude_zero, majorant]
    exact mul_le_mul_of_nonneg_left (unscale (abs_nonneg _) hd hm.le le_rfl he)
      (Real.rpow_pos_of_pos hf _).le
  | succ i =>
    have hi' : i ≤ n := Nat.le_of_succ_le hi
    have hh : (width b first (g n) (i+1) t)⁻¹ ≤ inverseCost b K C i := by
      rw [width_succ, inv_div, inverseCost]
      exact div_le_div_of_nonneg_right (hu n i hi' t ht) (w_pos b i).le
    have hv' := unscale (abs_nonneg _) hd hm.le hh he
    apply (mul_le_mul (amplitude_le hα ((hg n).terminal i hi').1) hv'
      (abs_nonneg _) (mul_pos (H_pos _ _) (exp_pos _)).le).trans
    rw [majorant]
    exact le_of_eq (by ring)

theorem initial (hb : 0 < b) (hα : 0 < α) (hc : 0 < c) (hC : 0 < C)
    (hf : 0 < first) (hg : ∀ n, Growth b c C n (g n))
    (hj : ∀ m, ScaledJets b first g q {0} m) :
    InitialJets (amplitudes α b first g) q := by
  intro m
  refine jets hb hα hc hf hg (singleton_subset_iff.mpr (left_mem_Icc.mpr (T_pos _).le))
    zero_lt_one ?_ (hj m)
  intro n i hi t ht
  rw [mem_singleton_iff] at ht
  rw [ht, (hg n).initial i hi, one_mul]
  exact one_le_exp (mul_nonneg hC.le (Real.rpow_nonneg (L_pos b i).le _))

theorem shorter (hb : 0 < b) (hα : 0 < α) (hc : 0 < c) (hC : 0 < C)
    (hf : 0 < first) (hg : ∀ n, Growth b c C n (g n))
    (hj : ScaledJets b first g q (Icc 0 (T b)) 4) :
    PrefixJets (T b) (amplitudes α b first g) q := by
  intro u _ hu
  obtain ⟨K,hK,h⟩ := short_stretch (c := c) hb hC hu
  have sub : Icc (0:ℝ) u ⊆ Icc 0 (T b) := Icc_subset_Icc_right hu.le
  refine jets hb hα hc hf hg sub hK (fun n => h n (g n) (hg n)) ?_
  obtain ⟨D,hD,he⟩ := hj
  exact ⟨D,hD,fun n i hi t ht => he n i hi t (sub ht)⟩

def lastWidth (b first : ℝ) (g : Rows) (n : ℕ) := width b first (g n) n (T b)

theorem lastDrop (hb : 0 < b) (hf : 0 < first) (hg : ∀ n, Growth b c C n (g n))
    {r R : ℝ} (hmax : ∀ n i, i ≤ n → ∀ x, q n i (T b) x ≤ q n i (T b) 0)
    (hd : ∀ n, Terminal.AreaDrop (q n n (T b)) 1 (lastWidth b first g n) r R) :
    LastDrop α (T b) r R (amplitudes α b first g) q (lastWidth b first g) := by
  have hT : T b ∈ Icc 0 (T b) := right_mem_Icc.mpr (T_pos _).le
  have ha (n i : ℕ) (hi : i ≤ n) : 0 < amplitudes α b first g n i :=
    amplitude_pos hf fun _ h => (hg n).pos (h.le.trans hi) hT
  refine ⟨fun n i hi => ⟨(ha n i hi).le,hmax n i hi⟩, fun n =>
    ⟨ha n n le_rfl, (hg n).width hf le_rfl hT, hd n⟩, ?_⟩
  exact (tendsto_H hb).congr' (Eventually.of_forall fun n =>
    ((hg n).rate_terminal α hf le_rfl).symm)

variable {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}

/-- Finite-row criterion at one fixed base. The rows need not be
consistent in n. The conclusion uses a single centered limit datum. -/
theorem from_lengths (hα : 1 < α) (hu : α < 2) (hb : 0 < b)
    (hc : 0 < c) (hC : 0 < C) (hf : 0 < first) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hi : ∀ m, ScaledJets b first g q {0} m)
    (hp : ScaledJets b first g q (Icc 0 (T b)) 4)
    (hmax : ∀ n i, i ≤ n → ∀ x, q n i (T b) x ≤ q n i (T b) 0)
    (hd : ∀ n, Terminal.AreaDrop (q n n (T b)) 1 (lastWidth b first g n) r R) :
    ∃ (f₀ : Smooth) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 f₀) ∧
      BlowupAt α (T b) (center f₀.val) := by
  have ha : 0 < α := zero_lt_one.trans hα
  obtain ⟨f₀, φ, hφ, hlim, hbl, _⟩ := StripLimit.extract hα hu hr hR hs he
    (initial hb ha hc hC hf hg hi) (shorter hb ha hc hC hf hg hp)
    (lastDrop hb hf hg hmax hd)
  exact ⟨f₀, φ, hφ, hlim, hbl⟩

end GsqgSingular.LayerScale
