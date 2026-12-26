/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitZWindow
public import GsqgSingular.StripLimitZLimit
public import GsqgSingular.LayerBounds

@[expose] public section

/-!
# The logarithmic orders of minus curl along the maximal trajectory

The limit is taken for each fixed positive remaining time. The stretch
and the profile may depend on every subsequent truncation level. A
diagonal limit of the individual terms is unnecessary.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StripLimit
open Scales LayerScale SmoothStability SmoothLimit Terminal

variable {α b first c C r R γ Γ A : ℝ} {g : Rows} {q : Profile} {θ : ℕ → Path}
variable {u : ℕ → Velocity} {f : ℕ → Smooth} {p : Smooth} {φ : ℕ → ℕ}
variable {χ : Path} {v : Velocity} {n i : ℕ} {τ : ℝ}

/-- Open plateau and area bound in units of the physical width. -/
def Geometry (b first r R : ℝ) (g : Rows) (q : Profile) : Prop :=
  ∀ n i, i ≤ n → ∀ t ∈ Icc 0 (T b),
    FlatDrop (q n i t) (width b first (g n) i t) r R

/-- The observation at the origin as a function of remaining time τ. -/
def observation (α S : ℝ) (χ : Path) (τ : ℝ) : ℝ :=
  Z α (χ (S-τ))

def Orders (α S : ℝ) (χ : Path) : Prop :=
  Tendsto (fun τ => τ * observation α S χ τ) (𝓝[>] (0:ℝ)) atTop ∧
  liminf (orderRatio (observation α S χ)) (𝓝[>] (0:ℝ)) = 1 ∧
  limsup (orderRatio (observation α S χ)) (𝓝[>] (0:ℝ)) = 25/16

theorem contribution_bounds (ha : 1 < α) (hu : α < 2)
    (hf : 0 < first) (hr : 0 < r) (hR : 0 < R)
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n)) (hq : Geometry b first r R g q)
    (hi : i ≤ n) {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    0 ≤ amplitudes α b first g n i * Z α (q n i t) ∧
    areaConstant α r R * rate α b (g n) i t ≤
      amplitudes α b first g n i * Z α (q n i t) ∧
    amplitudes α b first g n i * Z α (q n i t) ≤
      plateauConstant α r * rate α b (g n) i t := by
  have hT := right_mem_Icc.mpr (T_pos b).le
  have hpos (j : ℕ) (hj : j < i) := (hg n).pos (hj.le.trans hi) hT
  have hp : 0 < amplitudes α b first g n i := amplitude_pos hf hpos
  have hq' := he.1 n i hi t ht
  have hd := hq n i hi t ht
  obtain ⟨h₁, h₂⟩ := hd.bounds ha hu ((hg n).width hf hi ht) hr hR hq'
  refine ⟨mul_nonneg hp.le (Z_nonneg ha hu hq' hd.1.1), ?_⟩
  rw [← LayerScale.clock α hf hpos (fun _ hj => (hg n).pos (hj.le.trans hi) ht),
    mul_left_comm (areaConstant α r R), mul_left_comm (plateauConstant α r)]
  exact ⟨mul_le_mul_of_nonneg_left h₁ hp.le, mul_le_mul_of_nonneg_left h₂ hp.le⟩

theorem rate_upper (ha : 0 < α) (hg : Growth b c C n (g n))
    (hi : i ≤ n) {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    rate α b (g n) (i+1) t ≤ (2:ℝ) ^ α * H b (i+1) := by
  have h₀ := hg.pos hi ht
  have h₁ := hg.pos hi (right_mem_Icc.mpr (T_pos b).le)
  have hl : g n i t / g n i (T b) ≤ 2 := (div_le_iff₀ h₁).mpr
    (hg.ratio i hi t (T b) ht.1 ht.2 le_rfl)
  rw [rate, mul_comm _ (H b (i+1))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_pos h₀ h₁).le hl ha.le) (H_pos _ _).le

/-- Both order limits concern the actual limit solution. The lower and
upper rates of the terminal strain may differ from the constants of
the full-interval length bounds. -/
theorem actual_order (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hr : 0 < r) (hR : 0 < R)
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n)) (hq : Geometry b first r R g q)
    (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) :
    Orders α (T b) χ := by
  have hα := zero_lt_one.trans ha
  obtain ⟨N, hN⟩ := large_enough (by linarith : 0 < b) hA
  let K := plateauConstant α r * (2:ℝ) ^ α
  let κ := areaConstant α r R * (Real.exp (-Γ)) ^ α
  have hp := plateauConstant_pos ha hu hr
  have hK : 0 < K := mul_pos hp (Real.rpow_pos_of_pos (by norm_num) _)
  have hk : 0 < κ := mul_pos (areaConstant_pos ha hu hr hR)
    (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  let term (n : ℕ) (τ : ℝ) (i : ℕ) :=
    amplitudes α b first g (φ n) i * Z α (q (φ n) i (T b - τ))
  refine array_order (N := N) (Z := observation α (T b) χ)
    (z := fun n τ => term n τ 0) (f := fun n τ i => term n τ (i+1))
    hb (mul_pos (mul_pos hα hγ) hA) hA hK hk hφ.tendsto_atTop
    (Z_array_limit ha hu hs he hc hm hl) ?_
  filter_upwards [Ioc_mem_nhdsGT (T_pos b)] with τ hτ
  have ht : T b - τ ∈ Icc 0 (T b) := ⟨sub_nonneg.mpr hτ.2, sub_le_self _ hτ.1.le⟩
  refine Eventually.of_forall fun n => ?_
  have hz := contribution_bounds ha hu hf hr hR he hg hq (Nat.zero_le (φ n)) ht
  refine ⟨hz.1, hz.2.2.trans ?_, ?_⟩
  · rw [rate, mul_one]
    exact le_mul_of_one_le_right hp.le (Real.one_le_rpow (by norm_num) hα.le)
  intro i hi
  have hi' : i+1 ≤ φ n := Finset.mem_range.mp hi
  have hij := Nat.le_of_succ_le hi'
  have h := contribution_bounds ha hu hf hr hR he hg hq hi' ht
  refine ⟨h.1, h.2.2.trans ?_, ?_, ?_⟩
  · unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (rate_upper (g := g) hα (hg (φ n)) hij ht) hp.le
  · intro hi₀ hs'
    refine le_trans ?_ h.2.1
    unfold κ
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (rate_on hα hΓ (hg (φ n)) (hw (φ n)) hij (Ioc_subset_Icc_self hτ) (hN i hi₀) hs')
      (areaConstant_pos ha hu hr hR).le
  · intro _ hs'
    refine le_trans h.2.2 ?_
    unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (rate_off hα hA (hg (φ n)) (hw (φ n)) hij (Ioc_subset_Icc_self hτ) hs') hp.le

end GsqgSingular.StripLimit
