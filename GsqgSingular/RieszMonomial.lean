/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszNormalization
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# Mixed derivatives of the plane power

Each differentiation of a monomial times a radial power produces two
monomials of the next homogeneity. The sum of the two absolute
coefficients increases by at most three times the new order. This
argument handles arbitrary sequences of coordinate differentiations.
-/

noncomputable section
open Set Filter Real
namespace GsqgSingular.Riesz

variable {α x y : ℝ}

def mon (α : ℝ) (p q : ℕ) (x y : ℝ) : ℝ :=
  x^p * y^q * (x^2+y^2)^(-(α+p+q)/2)

private theorem mon_h (α : ℝ) (p q : ℕ) (hne : (x,y) ≠ (0,0)) :
    HasDerivAt (fun t => mon α p q t y)
      (p * mon (α+1) (p-1) q x y - (α+p+q)*mon (α+1) (p+1) q x y) x := by
  have hs : 0 < x^2+y^2 := by
    rw [← GraphKernel.radius_sq]
    exact sq_pos_of_pos (GraphKernel.radius_pos hne)
  have hd := ((hasDerivAt_pow p x).mul_const (y^q)).mul
    (((hasDerivAt_pow 2 x).add_const (y^2)).rpow_const
      (p:=-(α+p+q)/2) (Or.inl hs.ne'))
  have he : (p:ℝ) * mon (α+1) (p-1) q x y =
      p * (x^(p-1) * y^q * (x^2+y^2)^(-(α+p+q)/2)) := by
    cases p with
    | zero => simp
    | succ p =>
      simp only [mon,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,show α+1+p = α+(p+1:ℝ) by ring]
  convert hd using 1
  · rfl
  rw [he,mon,Nat.cast_add,Nat.cast_one,pow_succ x p,
    show -(α+1+((p:ℝ)+1)+q)/2 = -(α+p+q)/2-1 by ring]
  norm_num
  ring

private theorem mon_swap (α : ℝ) (p q : ℕ) (x y : ℝ) : mon α p q x y = mon α q p y x := by
  rw [mon,mon,mul_comm (x^p),add_comm (x^2),add_right_comm α]

private theorem mon_v (α : ℝ) (p q : ℕ) (hne : (x,y) ≠ (0,0)) :
    HasDerivAt (fun t => mon α p q x t)
      (q * mon (α+1) p (q-1) x y - (α+p+q)*mon (α+1) p (q+1) x y) y := by
  have hn : (y,x) ≠ (0,0) := fun e => hne (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
  have he : (fun t => mon α p q x t) = fun t => mon α q p t x := funext (mon_swap α p q x)
  rw [he,mon_swap (α+1) p (q-1),mon_swap (α+1) p (q+1),add_right_comm α]
  exact mon_h α _ _ hn

/-- Coordinate order in a list of differentiations. -/
inductive Axis where
  | h
  | v
  deriving DecidableEq

/-- The letters are applied from left to right. -/
def powerJet : List Axis → ℝ → ℕ → ℕ → ℝ → ℝ → ℝ
  | [], α, p, q, x, y => mon α p q x y
  | .h :: w, α, p, q, x, y => p * powerJet w (α+1) (p-1) q x y -
      (α+p+q)*powerJet w (α+1) (p+1) q x y
  | .v :: w, α, p, q, x, y => q * powerJet w (α+1) p (q-1) x y -
      (α+p+q)*powerJet w (α+1) p (q+1) x y

theorem powerJet_deriv (w : List Axis) (α : ℝ) (p q : ℕ) (hne : (x,y) ≠ (0,0)) :
    HasDerivAt (fun t => powerJet w α p q t y) (powerJet (w ++ [.h]) α p q x y) x ∧
    HasDerivAt (fun t => powerJet w α p q x t) (powerJet (w ++ [.v]) α p q x y) y := by
  induction w generalizing α p q with
  | nil => exact ⟨mon_h α p q hne,mon_v α p q hne⟩
  | cons a w ih =>
    cases a with
    | h =>
      obtain ⟨h₁,h₂⟩ := ih (α+1) (p-1) q
      obtain ⟨h₃,h₄⟩ := ih (α+1) (p+1) q
      exact ⟨(h₁.const_mul (p:ℝ)).sub (h₃.const_mul (α+p+q)),(h₂.const_mul (p:ℝ)).sub (h₄.const_mul (α+p+q))⟩
    | v =>
      obtain ⟨h₁,h₂⟩ := ih (α+1) p (q-1)
      obtain ⟨h₃,h₄⟩ := ih (α+1) p (q+1)
      exact ⟨(h₁.const_mul (q:ℝ)).sub (h₃.const_mul (α+p+q)),(h₂.const_mul (q:ℝ)).sub (h₄.const_mul (α+p+q))⟩

private theorem mon_bound (α : ℝ) (p q : ℕ) (hne : (x,y) ≠ (0,0)) :
    |mon α p q x y| ≤ PV.radius (x,y)^(-α) := by
  have hr := GraphKernel.radius_pos hne
  rw [mon,abs_mul,abs_mul,abs_pow,abs_pow,GraphKernel.rpow_radius,
    abs_of_pos (rpow_pos_of_pos hr _)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) (GraphKernel.abs_first_le_radius x y) p)
      (pow_le_pow_left₀ (abs_nonneg y) (GraphKernel.abs_second_le_radius x y) q)
      (by positivity) (by positivity)) (by positivity)).trans_eq ?_
  rw [← rpow_natCast,← rpow_natCast,← rpow_add hr,← rpow_add hr]
  congr 1
  ring

private def cost (d n : ℕ) : ℝ :=
  3^n * ((d+n).factorial:ℝ) / d.factorial

private theorem cost_nonneg (d n : ℕ) : 0 ≤ cost d n := by unfold cost; positivity

private theorem cost_step (d n : ℕ) : (3*(d+1:ℝ))*cost (d+1) n = cost d (n+1) := by
  unfold cost
  rw [show d+1+n=d+(n+1) by omega,Nat.factorial_succ d,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,pow_succ]
  have hd : 0 < (d.factorial:ℝ) := by positivity
  field_simp

private theorem cost_combine {d n : ℕ} {R a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b ≤ 3*(d+1:ℝ)) (hR : 0 ≤ R)
    (hA : |A| ≤ cost (d+1) n * R) (hB : |B| ≤ cost (d+1) n * R) :
    |a*A-b*B| ≤ cost d (n+1) * R := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,← cost_step]
  refine (add_le_add (mul_le_mul_of_nonneg_left hA ha)
    (mul_le_mul_of_nonneg_left hB hb)).trans ?_
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab (cost_nonneg _ _)) hR

private theorem word_bound (w : List Axis) (p q d : ℕ) (ha : 0 ≤ α)
    (hc : α+2*p+2*q ≤ 3*(d+1:ℝ)) (hne : (x,y) ≠ (0,0)) :
    |powerJet w α p q x y| ≤ cost d w.length * PV.radius (x,y) ^ (-α-(w.length:ℝ)) := by
  have hr := GraphKernel.radius_pos hne
  induction w generalizing α p q d with
  | nil =>
    have he : cost d 0 = 1 := by
      simp [cost,div_self (by positivity : (d.factorial:ℝ) ≠ 0)]
    simpa only [List.length_nil,powerJet,he,one_mul,Nat.cast_zero,sub_zero] using mon_bound α p q hne
  | cons a w ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,show -α-((w.length:ℝ)+1) =
      -(α+1)-(w.length:ℝ) by ring]
    have hp := Nat.cast_nonneg (α:=ℝ) p
    have hq := Nat.cast_nonneg (α:=ℝ) q
    cases a with
    | h =>
      rw [powerJet]
      have hp' : ((p-1:ℕ):ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
      exact cost_combine hp (by positivity) (by linarith) (by positivity)
        (ih (p-1) q (d+1) (by linarith) (by push_cast; linarith))
        (ih (p+1) q (d+1) (by linarith) (by push_cast; linarith))
    | v =>
      rw [powerJet]
      have hq' : ((q-1:ℕ):ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
      exact cost_combine hq (by positivity) (by linarith) (by positivity)
        (ih p (q-1) (d+1) (by linarith) (by push_cast; linarith))
        (ih p (q+1) (d+1) (by linarith) (by push_cast; linarith))

/-- Plane potential and all its ordered coordinate derivatives. -/
def planeJet (α : ℝ) (w : List Axis) (x y : ℝ) :=
  GraphKernel.greenConstant α * powerJet w α 0 0 x y

@[simp] theorem planeJet_nil (α x y : ℝ) : planeJet α [] x y = G α x y := by
  simp [planeJet,powerJet,mon,G,GraphKernel.potential]

theorem planeJet_deriv (α : ℝ) (w : List Axis) (hne : (x,y) ≠ (0,0)) :
    HasDerivAt (fun t => planeJet α w t y) (planeJet α (w ++ [.h]) x y) x ∧
    HasDerivAt (fun t => planeJet α w x t) (planeJet α (w ++ [.v]) x y) y := by
  obtain ⟨h₁,h₂⟩ := powerJet_deriv w α 0 0 hne
  exact ⟨h₁.const_mul _,h₂.const_mul _⟩

theorem planeJet_bound (ha : 1 < α) (hb : α < 2) (w : List Axis)
    (hne : (x,y) ≠ (0,0)) :
    |planeJet α w x y| ≤ GraphKernel.greenConstant α * (3^w.length * w.length.factorial)
      * PV.radius (x,y) ^ (-α-(w.length:ℝ)) := by
  have hc := GraphKernel.greenConstant_pos ha hb
  have he : cost 0 w.length = 3^w.length * w.length.factorial := by simp [cost]
  have h := word_bound (α:=α) w 0 0 0 (by linarith) (by norm_num; linarith) hne
  rw [planeJet,abs_mul,abs_of_pos hc,mul_assoc,← he]
  exact mul_le_mul_of_nonneg_left h hc.le

end GsqgSingular.Riesz
