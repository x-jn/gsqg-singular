/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedIncrement

@[expose] public section

/-!
# Comparing the gradient with the shear in the final moving frame

The comparison is unnormalized. A monotone scalar pays for all strip
speeds, and a second monotone scalar pays for all residuals. These
potentials telescope even when the projection errors have adverse signs.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Shear

open MovingFrame Scales FrameChain

variable {α b c C D a τ t K κ μ δ : ℝ} {n i j : ℕ} {y : ℕ → Stage b} {f : Point}

def charge (b : ℝ) (y : ℕ → Stage b) (t : ℝ) (i : ℕ) :=
  curl ((y i).M t) - 2*tiny b i

theorem Increments.charge_step (h : Increments b α a D n y t) (hb : 8 ≤ b) (hi : i < n) :
    a * (y i).speed α i t ≤ charge b y t (i+1) - charge b y t i := by
  have hl := (h _ hi).2.1
  rw [curl_sub] at hl
  unfold charge
  linarith only [hl,tiny_half hb i]

theorem Increments.mono (h : Increments b α a D n y t) (hb : 8 ≤ b) (ha : 0 < a)
    (hij : i ≤ j) (hj : j ≤ n) : charge b y t i ≤ charge b y t j := by
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hji ih =>
    exact (ih (Nat.le_of_succ_le hj)).trans (sub_nonneg.mp
      ((mul_nonneg ha.le (h _ hj).1).trans (h.charge_step hb hj)))

theorem Increments.curl_lower (h : Increments b α a D n y t) (hb : 8 ≤ b)
    (ha : 0 < a) (hi : i < n) (h₀ : ‖(y 0).M t‖ ≤ C) :
    a * (y i).speed α i t ≤ curl ((y n).M t) + (2*C+2) := by
  have h₁ := h.mono hb ha (Nat.zero_le i) hi.le
  have h₂ := h.mono hb ha (show i+1 ≤ n from hi) le_rfl
  have h₃ := h.charge_step hb hi
  unfold charge at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,h₀,(abs_le.mp (curl_le ((y 0).M t))).1,
    tiny_le (by linarith : 0 < b) 0,tiny_nonneg b n]

def excess (b : ℝ) (y : ℕ → Stage b) (t μ : ℝ) (f : Point) (i : ℕ) :=
  ‖residual f ((y i).M t)‖ - μ*curl ((y i).M t) + (5+2*μ)*tiny b i

theorem Increments.excess_step (h : Increments b α a D n y t) (hb : 8 ≤ b) (hi : i < n)
    (hf : dot f f = 1) (hμ : 0 ≤ μ)
    (he : 4*D*‖(y i).F.e t-f‖ + 20*D*tiny b (i+1) ≤ μ*a) :
    excess b y t μ f (i+1) ≤ excess b y t μ f i := by
  obtain ⟨hν,hl,_,hr⟩ := h _ hi
  rw [curl_sub] at hl
  have ht := norm_le_norm_sub_add (residual f ((y (i+1)).M t)) (residual f ((y i).M t))
  rw [← residual_sub] at ht
  unfold excess
  linarith only [ht,hr _ hf,mul_le_mul_of_nonneg_left hl hμ,mul_le_mul_of_nonneg_right he hν,
    mul_le_mul_of_nonneg_left (tiny_half hb i) (show 0 ≤ 5+2*μ by positivity)]

theorem Increments.compare (h : Increments b α a D n y t) (hb : 8 ≤ b) (hi : i ≤ n)
    (hf : dot f f = 1) (hμ : 0 ≤ μ)
    (he : ∀ j, i ≤ j → j < n → 4*D*‖(y j).F.e t-f‖ + 20*D*tiny b (j+1) ≤ μ*a)
    (hM : ‖(y i).M t‖ ≤ C*H b i) :
    ‖residual f ((y n).M t)‖ ≤ (5+2*μ)*(C+1)*H b i + μ*curl ((y n).M t) := by
  have hm : ∀ j, i ≤ j → j ≤ n → excess b y t μ f j ≤ excess b y t μ f i := by
    intro j hij hj
    induction j,hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      exact (h.excess_step hb hj hf hμ (he _ hij hj)).trans (ih (Nat.le_of_succ_le hj))
  have hh := hm n hi le_rfl
  unfold excess at hh
  have hp : 0 ≤ 5+2*μ := by positivity
  linarith only [hh,residual_norm hf ((y i).M t),mul_nonneg hp (tiny_nonneg b n),
    mul_le_mul_of_nonneg_left hM hp,
    mul_le_mul_of_nonneg_left (abs_le.mp (curl_le ((y i).M t))).1 hμ,
    mul_le_mul_of_nonneg_left ((tiny_le (by linarith : 0 < b) i).trans (one_le_H b i)) hp]

def loss (D K a : ℝ) := (8*D*(K+1)+20*D)/a

theorem loss_pos (hD : 0 < D) (hK : 0 < K) (ha : 0 < a) : 0 < loss D K a := by
  unfold loss
  positivity

theorem size_le (hb : 0 < b) (i : ℕ) : Turn.size b i ≤ 1 :=
  pow_le_one₀ (inv_pos.mpr (L_pos _ _)).le (inv_le_one_of_one_le₀ (one_lt_L hb _).le)

theorem size_anti (hb : 0 < b) : Antitone (Turn.size b) := by
  intro i j hij
  exact pow_le_pow_left₀ (inv_pos.mpr (L_pos _ _)).le (inv_anti₀ (L_pos _ _)
    ((L_strictMono hb).monotone hij)) _

def Aligned (b K δ : ℝ) (n i : ℕ) (y : ℕ → Stage b) (t : ℝ) : Prop :=
  tiny b (i+1) ≤ δ*Turn.size b (i+1) ∧
  ∀ j, i ≤ j → j < n →
    ‖(y j).F.e t-(y n).F.e t‖ ≤ 2*(K+1)*(δ*Turn.size b (i+1))

theorem aligned (hs : Turn.Steps b K κ n y) (hb : 8 ≤ b)
    (hK : 0 < K) (ht : t ∈ Icc 0 (T b)) (i : ℕ) : Aligned b K 1 n i y t := by
  have hb' : 0 < b := by linarith
  constructor
  · rw [tiny_sq,one_mul,sq]
    exact mul_le_of_le_one_left (Turn.size_pos _ _).le (size_le hb' _)
  intro j hij hj
  rw [norm_sub_rev,one_mul]
  exact (hs.tail hK hb hj.le le_rfl ht).trans (mul_le_mul (by linarith)
    (size_anti hb' (Nat.succ_le_succ hij)) (Turn.size_pos _ _).le (by positivity))

def cost (D K a C : ℝ) := (5+2*loss D K a)*(C+1)

theorem cost_pos (hD : 0 < D) (hK : 0 < K) (ha : 0 < a) (hC : 0 < C) :
    0 < cost D K a C := by
  have := loss_pos hD hK ha
  unfold cost
  positivity

theorem Increments.aligned_compare (h : Increments b α a D n y t)
    (hb : 8 ≤ b) (hi : i ≤ n) (hD : 0 < D) (hK : 0 < K) (ha : 0 < a)
    (hC : 0 < C) (hδ : δ ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc 0 (T b))
    (he : Aligned b K δ n i y t) (hM : (y i).admissible c C τ i) :
    ‖residual ((y n).F.e t) ((y n).M t)‖ ≤ cost D K a C*H b i +
      loss D K a*(δ*Turn.size b (i+1))*curl ((y n).M t) := by
  have hb' : 0 < b := by linarith
  have hp := loss_pos hD hK ha
  have hδ' : 0 ≤ δ := hδ.1
  have hS := Turn.size_pos b (i+1)
  let μ := loss D K a*(δ*Turn.size b (i+1))
  have hμ : 0 ≤ μ := by unfold μ; positivity
  have hμ' : μ ≤ loss D K a := mul_le_of_le_one_right hp.le
    ((mul_le_of_le_one_left hS.le hδ.2).trans (size_le hb' _))
  refine (h.compare hb hi ((y n).F.unit _ ht) hμ ?_ (hM.size _ ht)).trans
    (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hμ'] : 5+2*μ ≤ 5+2*loss D K a) (by positivity : 0 ≤ C+1))
      (H_pos _ _).le) le_rfl)
  intro j hij hj
  have h₁ := he.2 j hij hj
  have h₂ := (tiny_antitone hb' (Nat.succ_le_succ hij)).trans he.1
  unfold μ loss
  rw [mul_right_comm _ _ a,div_mul_cancel₀ _ ha.ne']
  linarith only [mul_le_mul_of_nonneg_left h₁ hD.le,mul_le_mul_of_nonneg_left h₂ hD.le]

end GsqgSingular.Causal.Observed.Shear
