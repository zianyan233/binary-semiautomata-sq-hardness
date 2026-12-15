module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Uniform finite averages, an elementary Bessel inequality, and adaptive STAT trees. -/
noncomputable section
open Finset
namespace BinarySQ

variable {X Y A : Type} [Fintype X] [Fintype A]

def mean (f : X → ℝ) := (∑ x, f x) / (Fintype.card X : ℝ)

theorem mean_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem mean_const [Nonempty X] (c : ℝ) : mean (fun _ : X => c) = c := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]

theorem mean_add (f g : X → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp [mean, sum_add_distrib, add_div]

theorem mean_sub (f g : X → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  simp [mean, sum_sub_distrib, sub_div]

theorem mean_scale (c : ℝ) (f : X → ℝ) : mean (fun x => c * f x) = c * mean f := by
  rw [mean, mean, ← mul_sum, mul_div_assoc]

theorem mean_sum (f : A → X → ℝ) :
    mean (fun x => ∑ a, f a x) = ∑ a, mean (f a) := by
  simp only [mean, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

/-- No normalization division by the squared norm is needed, even with idle states. -/
theorem bessel [Nonempty X] (s : A → X → ℝ) (g : X → ℝ)
    (off : ∀ i j, i ≠ j → mean (fun x => s i x * s j x) = 0)
    (diag : ∀ i, mean (fun x => s i x * s i x) ≤ 1)
    (hg : ∀ x, g x ^ 2 ≤ 1) :
    ∑ i, mean (fun x => s i x * g x) ^ 2 ≤ 1 := by
  classical
  let c (i : A) := mean (fun x => s i x * g x)
  let p (x : X) := ∑ j, c j * s j x
  have cross (f : X → ℝ) :
      mean (fun x => p x * f x) = ∑ i, c i * mean (fun x => s i x * f x) := by
    simp only [p, sum_mul, mul_assoc]
    rw [mean_sum (fun i x => c i * (s i x * f x))]
    simp only [mean_scale]
  have proj (i : A) :
      mean (fun x => s i x * p x) = c i * mean (fun x => s i x * s i x) := by
    simp_rw [mul_comm (s i _) (p _)]
    rw [cross, sum_eq_single i]
    · intro j _ hji
      rw [off j i hji, mul_zero]
    · simp
  have pp : mean (fun x => p x * p x) ≤ ∑ i, c i ^ 2 := by
    rw [cross]
    apply sum_le_sum
    intro i _
    rw [proj, ← mul_assoc, ← sq]
    exact mul_le_of_le_one_right (sq_nonneg _) (diag i)
  have pg : mean (fun x => p x * g x) = ∑ i, c i ^ 2 := by
    rw [cross]
    simp only [c, sq]
  have h := mean_mono (f := fun x => 2 * (p x * g x))
    (g := fun x => p x * p x + 1) (fun x => by nlinarith [hg x, sq_nonneg (p x - g x)])
  rw [mean_scale, pg, mean_add, mean_const] at h
  change (∑ i, c i ^ 2) ≤ 1
  linarith

structure Query (X Y : Type) where
  val : X → Y → ℝ
  bound : ∀ x y, |val x y| ≤ 1

def expect (h : Query X Y) (f : X → Y) := mean fun x => h.val x (f x)

def valid (τ : ℝ) (f : X → Y) (o : Query X Y → ℝ) : Prop :=
  ∀ h, |o h - expect h f| ≤ τ

variable [DecidableEq Y]

def err (f g : X → Y) := mean fun x => if f x = g x then (0 : ℝ) else 1

theorem triangle (f g h : X → Y) : err f g ≤ err f h + err g h := by
  unfold err
  rw [← mean_add]
  apply mean_mono
  intro x
  by_cases e : f x = h x <;> by_cases d : g x = h x <;> simp [e, d] <;>
    split <;> norm_num

/-- A deterministic adaptive strategy, with a uniform query budget. -/
inductive Tree (X Y : Type) : ℕ → Type
  | done {q : ℕ} (h : X → Y) : Tree X Y q
  | ask {q : ℕ} (stat : Query X Y) (cont : ℝ → Tree X Y q) : Tree X Y (q + 1)

def play {q : ℕ} (o : Query X Y → ℝ) : Tree X Y q → (X → Y)
  | .done h => h
  | .ask stat cont => play o (cont (o stat))

def win (f g : X → Y) : ℝ := if err f g < 1/8 then 1 else 0

/-- Use the reference answer whenever legal, otherwise return the exact value. -/
def reply (τ : ℝ) (r : Query X Y → ℝ) (f : X → Y) (h : Query X Y) :=
  if |r h - expect h f| ≤ τ then r h else expect h f

omit [DecidableEq Y] in
theorem reply_valid {τ : ℝ} (ht : 0 ≤ τ) (r : Query X Y → ℝ) (f : X → Y) :
    valid τ f (reply τ r f) := by
  intro h
  unfold reply
  split
  · assumption
  · simpa using ht

/-- Separation limits the number of successful targets at a common leaf. -/
theorem leaf (F : A → X → Y) (sep : ∀ i j, i ≠ j → 1/4 ≤ err (F i) (F j))
    (g : X → Y) : ∑ a, win (F a) g ≤ 1 := by
  classical
  by_cases e : ∃ i, err (F i) g < 1/8
  · obtain ⟨i, hi⟩ := e
    rw [sum_eq_single i]
    · exact le_of_eq (if_pos hi)
    · intro j _ hji
      have hj : ¬ err (F j) g < 1/8 := by linarith [sep j i hji, triangle (F j) (F i) g]
      exact if_neg hj
    · simp
  · replace e := not_exists.mp e
    have hz (i : A) : win (F i) g = 0 := if_neg (e i)
    simp [hz]

/-- Charge at most one unit of squared bias for each reference-path query. -/
theorem adaptive (F : A → X → Y) (r : Query X Y → ℝ)
    (sep : ∀ i j, i ≠ j → 1/4 ≤ err (F i) (F j))
    (energy : ∀ h, ∑ a, (r h - expect h (F a)) ^ 2 ≤ 1)
    {τ : ℝ} (ht : 0 < τ) {q : ℕ} (t : Tree X Y q) :
    τ ^ 2 * (∑ a, win (F a) (play (reply τ r (F a)) t)) ≤ τ ^ 2 + q := by
  induction t with
  | @done q g =>
    change τ ^ 2 * (∑ a, win (F a) g) ≤ _
    exact (mul_le_of_le_one_right (sq_nonneg τ) (leaf F sep g)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg q))
  | @ask q h next ih =>
    let W (a : A) (u : Tree X Y q) := win (F a) (play (reply τ r (F a)) u)
    have step (a : A) :
        τ ^ 2 * W a (next (reply τ r (F a) h)) ≤
        (r h - expect h (F a)) ^ 2 + τ ^ 2 * W a (next (r h)) := by
      by_cases e : |r h - expect h (F a)| ≤ τ
      · rw [show reply τ r (F a) h = r h by simp only [reply, if_pos e]]
        exact le_add_of_nonneg_left (sq_nonneg _)
      have b : τ ^ 2 ≤ (r h - expect h (F a)) ^ 2 := by
        rw [← sq_abs (r h - _)]
        exact pow_le_pow_left₀ ht.le (not_le.mp e).le 2
      have hi (u : Tree X Y q) : W a u ≤ 1 := by unfold W win; split <;> norm_num
      have lo (u : Tree X Y q) : 0 ≤ W a u := by unfold W win; split <;> norm_num
      exact (mul_le_of_le_one_right (sq_nonneg τ) (hi _)).trans
        (b.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (lo _))))
    have bound := sum_le_sum (s := univ) (fun a _ => step a)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at bound
    refine bound.trans ?_
    have rest : τ ^ 2 * (∑ a, W a (next (r h))) ≤ τ ^ 2 + q := ih (r h)
    rw [Nat.cast_succ]
    linarith [energy h]

end BinarySQ

/-! Binary permutation semiautomata. A state is either idle or contains a copy
number, a clock phase and an accumulator. The input includes the starting state. -/

noncomputable section
namespace BinarySQ
open Finset Fin.NatCast

abbrev Word (t : ℕ) := Fin t → Bool
abbrev State (m c r : ℕ) := (Fin c × Fin m × Bool) ⊕ Fin r
abbrev Sample (m c r t : ℕ) := State m c r × Word t

variable {m c r t : ℕ} [NeZero m]

def step (a : Word m) : State m c r → Bool → State m c r
  | .inl (k,i,b), z => .inl (k, i+1, b ^^ (a i && z))
  | .inr j, _ => .inr j

def run {Q : Type} (δ : Q → Bool → Q) : {t : ℕ} → Q → Word t → Q
  | 0, q, _ => q
  | _+1, q, w => run δ (δ q (w 0)) (fun j => w j.succ)

def target (a : Word m) (x : Sample m c r t) := run (step a) x.1 x.2

theorem permutes (a : Word m) (z : Bool) :
    Function.Bijective (fun q : State m c r => step a q z) := by
  let inv : State m c r → State m c r
    | .inl (k,i,b) => .inl (k,i-1,b ^^ (a (i-1) && z))
    | .inr j => .inr j
  have hl : Function.LeftInverse inv (fun q => step a q z) := by
    rintro (⟨k,i,b⟩|j) <;> simp [step, inv]
  have hr : Function.RightInverse inv (fun q => step a q z) := by
    rintro (⟨k,i,b⟩|j) <;> simp [step, inv]
  exact ⟨hl.injective, hr.surjective⟩

def signB (z : Bool) : ℝ := if z then -1 else 1

theorem sign_xor (b z : Bool) : signB (b ^^ z) = signB b * signB z := by
  cases b <;> cases z <;> norm_num [signB]

def wave (a : Word m) : {t : ℕ} → Fin m → Word t → ℝ
  | 0, _, _ => 1
  | _+1, i, w => signB (a i && w 0) * wave a (i+1) (fun j => w j.succ)

theorem run_clock (a : Word m) (k : Fin c) (i : Fin m) (b : Bool) (w : Word t) :
    ∃ d : Bool, run (step a) (Sum.inl (k,i,b) : State m c r) w =
      Sum.inl (k,i+(t : Fin m),d) ∧ signB b * wave a i w = signB d := by
  induction t generalizing i b with
  | zero => exact ⟨b, by simp [run], by simp [wave]⟩
  | succ t ih =>
    obtain ⟨d, e, s⟩ := ih (i+1) (b ^^ (a i && w 0)) (fun j => w j.succ)
    refine ⟨d, ?_, ?_⟩
    · rw [run, step, e, Nat.cast_succ]
      rw [add_assoc, add_comm (1 : Fin m)]
    · rw [wave, ← mul_assoc, ← sign_xor]
      exact s

@[simp] theorem run_idle (a : Word m) (j : Fin r) (w : Word t) :
    run (step a) (Sum.inr j : State m c r) w = Sum.inr j := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, step, ih]

/-- Cancellation at a position where the masks differ. -/
theorem wave_cancel (a b : Word m) (i : Fin m) (k : ℕ) (hk : k < t)
    (hne : a (i + (k : Fin m)) ≠ b (i + (k : Fin m))) :
    ∑ w : Word t, wave a i w * wave b i w = 0 := by
  induction t generalizing i k with
  | zero => omega
  | succ t ih =>
    let e : (Bool × Word t) ≃ Word (t+1) := Fin.consEquiv fun _ => Bool
    let tailSum := ∑ v : Word t, wave a (i+1) v * wave b (i+1) v
    have part (z : Bool) :
        ∑ v : Word t, wave a i (e (z,v)) * wave b i (e (z,v)) =
        (signB (a i && z) * signB (b i && z)) * tailSum := by
      unfold tailSum
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      change wave a i (Fin.cons z v : Word (t+1)) * wave b i (Fin.cons z v : Word (t+1)) = _
      simp only [wave, Fin.cons_zero, Fin.cons_succ]
      ring
    rw [← Equiv.sum_comp e (fun w => wave a i w * wave b i w), Fintype.sum_prod_type]
    simp only [part]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, add_zero] at hne
      rw [Fintype.sum_bool]
      cases h1 : a i <;> cases h2 : b i <;> simp [h1, h2, signB] at hne ⊢
    | succ k =>
      rw [Nat.cast_succ, add_comm (k : Fin m), ← add_assoc] at hne
      have hz : tailSum = 0 := ih (i+1) k (by omega) hne
      simp [hz]

theorem wave_orthogonal (ht : m ≤ t) {a b : Word m} (hab : a ≠ b) (i : Fin m) :
    ∑ w : Word t, wave a i w * wave b i w = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hab
  apply wave_cancel a b i (j-i).val (lt_of_lt_of_le (j-i).isLt ht)
  simpa only [Fin.cast_val_eq_self, add_sub_cancel] using hj

def signal (a : Word m) : Sample m c r t → ℝ
  | (.inl (_,i,b),w) => signB b * wave a i w
  | (.inr _,_) => 0

def possible (d : Bool) : Sample m c r t → State m c r
  | (.inl (k,i,_),_) => .inl (k,i+(t : Fin m),d)
  | (.inr j,_) => .inr j

theorem orthogonal (ht : m ≤ t) {a b : Word m} (hab : a ≠ b) :
    mean (fun x : Sample m c r t => signal a x * signal b x) = 0 := by
  rw [mean, Fintype.sum_prod_type]
  suffices h : ∀ q : State m c r, (∑ w : Word t, signal a (q,w) * signal b (q,w)) = 0 by
    simp [h]
  rintro (⟨k,i,d⟩|j)
  · cases d <;> simp [signal, signB, wave_orthogonal ht hab i]
  · simp [signal]

def active : Sample m c r t → ℝ
  | (.inl _, _) => 1
  | (.inr _, _) => 0

theorem norm_identity (a : Word m) (x : Sample m c r t) :
    signal a x * signal a x = active x := by
  rcases x with ⟨(⟨k,i,b⟩|j), w⟩
  · obtain ⟨d, _, h⟩ := run_clock (r := r) a k i b w
    simp only [signal, h, active]
    cases d <;> norm_num [signB]
  · simp [signal, active]

theorem err_identity (a b : Word m) :
    2 * err (target a : Sample m c r t → State m c r) (target b) =
    mean (active : Sample m c r t → ℝ) -
      mean (fun x : Sample m c r t => signal a x * signal b x) := by
  unfold err
  rw [← mean_scale, ← mean_sub]
  congr 1
  funext x
  rcases x with ⟨(⟨k,i,d⟩|j), w⟩
  · obtain ⟨u, e, h⟩ := run_clock (r := r) a k i d w
    obtain ⟨v, f, g⟩ := run_clock (r := r) b k i d w
    simp only [target, e, f, active, signal, h, g]
    cases u <;> cases v <;> norm_num [signB]
  · simp [target, signal, active]

def base (h : Query (Sample m c r t) (State m c r)) :=
  mean (fun x => (h.val x (possible false x) + h.val x (possible true x)) / 2)

def gap (h : Query (Sample m c r t) (State m c r)) (x : Sample m c r t) :=
  (h.val x (possible true x) - h.val x (possible false x)) / 2

theorem bias (h : Query (Sample m c r t) (State m c r)) (a : Word m) :
    base h - expect h (target a) = mean (fun x => signal a x * gap h x) := by
  rw [base, expect, ← mean_sub]
  congr 1
  funext x
  rcases x with ⟨(⟨k,i,b⟩|j), w⟩
  · obtain ⟨d, e, s⟩ := run_clock (r := r) a k i b w
    simp only [target, e, gap, possible, signal, s]
    cases d <;> simp only [signB, Bool.false_eq_true, if_true, if_false] <;> ring
  · simp only [target, run_idle, gap, possible, signal]
    ring

variable [NeZero c]

theorem energy_bound (ht : m ≤ t) (h : Query (Sample m c r t) (State m c r)) :
    ∑ a : Word m, (base h - expect h (target a)) ^ 2 ≤ 1 := by
  simp only [bias]
  apply bessel signal (gap h)
  · exact fun _ _ => orthogonal ht
  · intro a
    simp only [norm_identity]
    rw [← mean_const (X := Sample m c r t) 1]
    apply mean_mono
    rintro ⟨(p|j), w⟩ <;> simp [active]
  · intro x
    have hf := abs_le.mp (h.bound x (possible false x))
    have ht' := abs_le.mp (h.bound x (possible true x))
    have e : |gap h x| ≤ 1 := abs_le.mpr (by unfold gap; constructor <;> linarith)
    nlinarith [sq_abs (gap h x), abs_nonneg (gap h x)]

omit [NeZero m] [NeZero c] in
theorem card_state : Fintype.card (State m c r) = c * (m * 2) + r := by
  simp [State]

theorem active_mass (hr : r ≤ c * (m * 2)) :
    1/2 ≤ mean (active : Sample m c r t → ℝ) := by
  let L := Fin c × Fin m × Bool
  have ha : (∑ x : Sample m c r t, active x) =
      (Fintype.card L : ℝ) * (Fintype.card (Word t) : ℝ) := by
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp [active, L]
  have hs : Fintype.card (Sample m c r t) =
      (Fintype.card L + r) * Fintype.card (Word t) := by
    simp [Sample, State, L]
  have hc : (r : ℝ) ≤ (Fintype.card L : ℝ) := by
    exact_mod_cast (show r ≤ Fintype.card L by simpa [L] using hr)
  have hpos : 0 < (Fintype.card (Sample m c r t) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mean, ha, le_div_iff₀ hpos, hs, Nat.cast_mul, Nat.cast_add]
  nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) (Fintype.card (Word t)))]

theorem separation (ht : m ≤ t) (hr : r ≤ c * (m * 2)) (a b : Word m) (hab : a ≠ b) :
    1/4 ≤ err (target a : Sample m c r t → State m c r) (target b) := by
  have e := err_identity (c := c) (r := r) (t := t) a b
  rw [orthogonal ht hab] at e
  linarith [active_mass (t := t) hr]

theorem binary (ht : m ≤ t) (hr : r ≤ c * (m * 2)) {τ : ℝ} (hτ : 0 < τ)
    {q : ℕ} (u : Tree (Sample m c r t) (State m c r) q)
    (good : ∀ (a : Word m) o, valid τ (target a) o → err (target a) (play o u) < 1/8) :
    τ ^ 2 * ((2 : ℝ) ^ m - 1) ≤ q := by
  have h := adaptive target base (separation ht hr) (energy_bound ht) hτ u
  have w (a : Word m) :
      win (target a) (play (reply τ base (target a)) u) = 1 :=
    if_pos (good a _ (reply_valid hτ.le base (target a)))
  simp only [w, sum_const, card_univ, nsmul_eq_mul, mul_one, Word, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  linarith

/-- Average over an arbitrary finite distribution of adaptive strategies. -/
theorem randomized (ht : m ≤ t) (hr : r ≤ c * (m * 2)) {τ p : ℝ} (hτ : 0 < τ)
    {q : ℕ} {S : Type} [Fintype S] (wt : S → ℝ) (nn : ∀ z, 0 ≤ wt z)
    (total : ∑ z, wt z = 1) (u : S → Tree (Sample m c r t) (State m c r) q)
    (good : ∀ (a : Word m) o, valid τ (target a) o →
      p ≤ ∑ z, wt z * win (target a) (play o (u z))) :
    τ ^ 2 * (p * (2 : ℝ) ^ m - 1) ≤ q := by
  let W (z : S) (a : Word m) := win (target a) (play (reply τ base (target a)) (u z))
  have low : (∑ _ : Word m, p) ≤ ∑ a : Word m, ∑ z, wt z * W z a :=
    sum_le_sum (fun a _ => good a _ (reply_valid hτ.le _ _))
  rw [sum_comm (f := fun a z => wt z * W z a)] at low
  have upper : τ ^ 2 * (∑ z, ∑ a, wt z * W z a) ≤ ∑ z, wt z * (τ ^ 2 + q) := by
    rw [mul_sum]
    apply sum_le_sum
    intro z _
    rw [← mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (adaptive target base (separation ht hr) (energy_bound ht) hτ (u z)) (nn z)
  rw [← sum_mul, total, one_mul] at upper
  have all := (mul_le_mul_of_nonneg_left low (sq_nonneg τ)).trans upper
  simp only [sum_const, card_univ, nsmul_eq_mul, Word, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at all
  linarith

/-- Choose copies and idle states for any prescribed state count. -/
theorem packing {N : ℕ} (hm : 2 * m ≤ N) :
    ∃ c r : ℕ, 0 < c ∧ r ≤ c * (m * 2) ∧ c * (m * 2) + r = N := by
  have hm' : m * 2 ≤ N := by omega
  have hc := Nat.div_pos hm' (by have := NeZero.ne m; omega)
  have hr := Nat.mod_lt N (show 0 < m * 2 by have := NeZero.ne m; omega)
  refine ⟨N / (m*2), N % (m*2), hc, ?_, ?_⟩
  · exact hr.le.trans (Nat.le_mul_of_pos_left _ hc)
  · rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

end BinarySQ

namespace BinarySQ
variable {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y]

def probe (x : X) (y : Y) : Query X Y where
  val u v := if u = x ∧ v = y then 1 else 0
  bound u v := by split <;> norm_num

theorem probe_mean (f : X → Y) (x : X) (y : Y) :
    expect (probe x y) f = (if f x = y then 1 else 0) / (Fintype.card X : ℝ) := by
  unfold expect mean
  congr 1
  rw [Finset.sum_eq_single x]
  · simp [probe]
  · intro u _ h
    simp [probe, h]
  · simp

/-- The unary word at a prescribed length is unique. Table lookup uses one
query per input-label pair, even for an arbitrary function on the support. -/
theorem table (f : X → Y) {τ : ℝ} (ht : τ < 1 / (2 * (Fintype.card X : ℝ)))
    {o : Query X Y → ℝ} (ho : valid τ f o) (x : X) (y : Y) :
    1 / (2 * (Fintype.card X : ℝ)) < o (probe x y) ↔ f x = y := by
  have e := ho (probe x y)
  rw [probe_mean] at e
  have hh : 1 / (Fintype.card X : ℝ) = 2 * (1 / (2 * (Fintype.card X : ℝ))) := by ring
  by_cases h : f x = y
  · rw [if_pos h, hh] at e
    exact iff_of_true (by linarith [(abs_le.mp e).1]) h
  · rw [if_neg h, zero_div] at e
    exact iff_of_false (by linarith [(abs_le.mp e).2]) h

end BinarySQ

namespace BinarySQ

/-- An exact state count and a lower bound for every admissible mask length.
Specialize to the minimum of the word length and half the state count. -/
theorem prescribed {N m t : ℕ} [NeZero m] (hm : 2 * m ≤ N) (ht : m ≤ t) :
    ∃ c r : ℕ, Fintype.card (State m c r) = N ∧
      ∀ {τ : ℝ}, 0 < τ → ∀ {q : ℕ} (u : Tree (Sample m c r t) (State m c r) q),
      (∀ (a : Word m) o, valid τ (target a) o → err (target a) (play o u) < 1/8) →
      τ ^ 2 * ((2 : ℝ) ^ m - 1) ≤ q := by
  obtain ⟨c,r,hc,hr,hsize⟩ := packing hm
  have : NeZero c := ⟨hc.ne'⟩
  refine ⟨c,r,card_state.trans hsize,?_⟩
  intro τ hτ q u good
  exact binary ht hr hτ u good

/-- In the unary case the domain has size N, independent of the word length. -/
theorem unary {N t : ℕ} [NeZero N] (f : Fin N × (Fin t → Unit) → Fin N)
    {o : Query (Fin N × (Fin t → Unit)) (Fin N) → ℝ}
    (ho : valid (1 / (3 * (N : ℝ))) f o) (x : Fin N × (Fin t → Unit)) (y : Fin N) :
    1 / (2 * (N : ℝ)) < o (probe x y) ↔ f x = y := by
  have size : Fintype.card (Fin N × (Fin t → Unit)) = N := by simp
  have pos : 0 < (N : ℝ) := by exact_mod_cast (NeZero.pos N)
  have h : 1 / (3 * (N : ℝ)) < 1 / (2 * (Fintype.card (Fin N × (Fin t → Unit)) : ℝ)) := by
    rw [size]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  simpa only [size] using table f h ho x y

end BinarySQ

#print axioms BinarySQ.prescribed
#print axioms BinarySQ.unary
#print axioms BinarySQ.bessel
#print axioms BinarySQ.adaptive
#print axioms BinarySQ.reply_valid
#print axioms BinarySQ.permutes
#print axioms BinarySQ.run_clock
#print axioms BinarySQ.orthogonal
#print axioms BinarySQ.energy_bound
#print axioms BinarySQ.separation
#print axioms BinarySQ.card_state
#print axioms BinarySQ.packing
#print axioms BinarySQ.binary
#print axioms BinarySQ.randomized
#print axioms BinarySQ.table
