import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.ModEq

/-! Zero-based suffix, length n-1. A state (i,t) has filled [0,t] except i.
    Terminal (m,m) is allowed. D is the maximum block length. -/
namespace Audit
open Finset
abbrev Pair := ℕ × ℕ
def Valid (m D i t : ℕ) := i ≤ t ∧ t ≤ m ∧ t < i+D ∧ (t = m → i = m)
def Filled (i t x : ℕ) := x ≤ t ∧ x ≠ i
inductive Reach (m D : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
| refl (i t) : Reach m D i t i t
| close {i t} (h : i ≤ t) (ht : t < m) : Reach m D i t (t+1) (t+1)
| skip {i t} (h : i ≤ t) (ht : t+1 < m) (hd : t+1 < i+D) : Reach m D i t i (t+1)
| trans {i t j u k v} : Reach m D i t j u → Reach m D j u k v → Reach m D i t k v

variable {m D i t j u : ℕ}
lemma monoFill (r : Reach m D i t j u) : ∀ x, Filled i t x → Filled j u x := by
  induction r with
  | refl => exact fun _ h => h
  | trans _ _ a b => exact fun x h => b x (a x h)
  | close | skip => unfold Filled; intros; omega

lemma march (h : i ≤ j) (hj : j ≤ m) : Reach m D i i j j := by
  induction j, h using Nat.le_induction with
  | base => exact .refl _ _
  | succ j h ih => exact .trans (ih (by omega)) (.close (by omega) (by omega))

lemma hold (h : i ≤ t) (ht : t ≤ u) (hu : u < m) (hd : u < i+D) :
    Reach m D i t i u := by
  induction u, ht using Nat.le_induction with
  | base => exact .refl _ _
  | succ u h' ih =>
    exact .trans (ih (by omega) (by omega)) (.skip (by omega) (by omega) (by omega))

theorem bridge (a : Valid m D i t) (b : Valid m D j u) :
    Reach m D i t j u ↔ ∀ x, Filled i t x → Filled j u x := by
  refine ⟨monoFill, fun h => ?_⟩
  unfold Valid at a b
  unfold Filled at h
  have hj := h j
  have ht := h t
  by_cases g : i = j
  · subst j
    by_cases z : t = u
    · subst u; exact .refl _ _
    exact hold (by omega) (by omega) (by omega) (by omega)
  have tj : t < j := by omega
  apply Reach.trans (Reach.close a.1 (by omega))
  apply Reach.trans (march (by omega : t+1 ≤ j) (by omega))
  by_cases z : j = u
  · subst u; exact .refl _ _
  exact hold (by omega) (by omega) (by omega) (by omega)

lemma block (b : 1 ≤ t) (c : t ≤ D) (d : i+t ≤ m) :
    Reach m D i i i (i+t-1) ∧ Reach m D i (i+t-1) (i+t) (i+t) := by
  constructor
  · exact hold (by omega) (by omega) (by omega) (by omega)
  · have eq : i+t-1+1 = i+t := by omega
    simpa only [eq] using (Reach.close (D:=D) (m:=m) (i:=i) (t:=i+t-1)
      (by omega) (by omega))

abbrev Label := Σ _ : ℕ, ℕ
def labels (n D lo : ℕ) : Finset Label :=
  (Icc lo D).sigma fun d => range (min d (n-d))
def W (n D lo : ℕ) := ∑ d ∈ Icc lo D, min d (n-d)
lemma size (n D lo) : (labels n D lo).card = W n D lo := by
  simp [labels, W, card_sigma]

def Adm (n D lo : ℕ) (b : Pair) :=
  lo ≤ b.2 ∧ b.2 ≤ D ∧ b.1 + b.2 < n
def color (b : Pair) : Label := ⟨b.2,b.1 % b.2⟩
def Cover (n D lo : ℕ) (s : Label) (b : Pair) := Adm n D lo b ∧ color b = s
def Apart (b c : Pair) := b.1+b.2 ≤ c.1 ∨ c.1+c.2 ≤ b.1
variable {n lo : ℕ} {b c : Pair}

theorem covered (l : 1 ≤ lo) (h : Adm n D lo b) :
    ∃ s ∈ labels n D lo, Cover n D lo s b := by
  have h₁ : b.1 % b.2 < b.2 := Nat.mod_lt _ (by unfold Adm at h; omega)
  have h₂ := Nat.mod_le b.1 b.2
  refine ⟨color b, ?_, h, rfl⟩
  unfold Adm at h
  simp only [labels, color, mem_sigma, mem_Icc, mem_range]
  omega

lemma distance {x y d : ℕ} (h : x < y) (e : x ≡ y [MOD d]) : x+d ≤ y := by
  have s := Nat.ModEq.sub (show x ≤ x from le_rfl) h.le e (Nat.ModEq.refl x)
  rw [Nat.sub_self] at s
  have z : d ∣ y-x := Nat.dvd_of_mod_eq_zero (by
    change (0:ℕ)%d = (y-x)%d at s
    simpa using s.symm)
  have := Nat.le_of_dvd (by omega) z
  omega

theorem disjointBlocks (h : color b = color c) (ne : b ≠ c) : Apart b c := by
  rcases b with ⟨x,d⟩
  rcases c with ⟨y,e⟩
  have de : d = e := congrArg Sigma.fst h
  subst e
  have eq : x ≡ y [MOD d] := congrArg (fun v : Label => v.2) h
  change x+d ≤ y ∨ y+d ≤ x
  by_cases a : x < y
  · exact .inl (distance a eq)
  · exact .inr (distance (by simp at ne; omega) eq.symm)

-- Each skip with next index t+1 is exercised by the indicated longer block.
theorem skipCovered (l : 1 ≤ lo) (ll : lo ≤ 2) (a : i ≤ t) (b : t+2 < n)
    (d : t+1 < i+D) :
    ∃ s ∈ labels n D lo, Cover n D lo s (i,t+2-i) ∧
       Reach (n-1) D i i i t ∧ Reach (n-1) D i t i (t+1) := by
  obtain ⟨s,hs,c⟩ := covered (n:=n) (D:=D) (b:=(i,t+2-i)) l
    (by simp only [Adm]; omega)
  exact ⟨s,hs,c,hold le_rfl a (by omega) (by omega),.skip a (by omega) d⟩

def witness (n : ℕ) (s : Label) : Pair := (n/2-s.1+s.2,s.1)
def Cross (n : ℕ) (b : Pair) := b.1 < n/2 ∧ n/2 ≤ b.1+b.2
theorem central {s : Label} (h : s ∈ labels n D lo) :
    Adm n D lo (witness n s) ∧ Cross n (witness n s) := by
  simp only [labels, mem_sigma, mem_Icc, mem_range] at h
  simp only [Adm, Cross, witness]
  omega

lemma injWitness (n : ℕ) : Function.Injective (witness n) := by
  rintro ⟨d,r⟩ ⟨e,q⟩ h
  simp only [witness, Prod.mk.injEq] at h
  obtain ⟨h,rfl⟩ := h
  have : r = q := by omega
  subst q; rfl

-- After one closure the entire initial segment is present.
def Before (b c : Pair) := ∀ x, x < b.1 + b.2 → Filled c.1 (c.1+c.2-1) x
lemma incompatible (h : Cross n b) (g : Cross n c) : ¬ Before b c := by
  intro z
  unfold Cross at h g
  exact (z c.1 (by omega)).2 rfl

theorem necessary {T : Type} (tests : Finset T) (hit : T → Pair → Prop)
    (ordered : ∀ a ∈ tests, ∀ b c, hit a b → hit a c →
      b = c ∨ Before b c ∨ Before c b)
    (all : ∀ b, Adm n D lo b → ∃ a ∈ tests, hit a b) :
    W n D lo ≤ tests.card := by
  classical
  rw [← size]
  by_cases he : tests.Nonempty
  · let _ : Nonempty T := ⟨he.choose⟩
    choose! f hf hg using fun s (h : s ∈ labels n D lo) =>
      all _ (central h).1
    refine card_le_card_of_injOn f (fun s h => hf s h) ?_
    intro s hs t ht e
    have a := hg s hs
    rw [e] at a
    rcases ordered _ (hf t ht) _ _ a (hg t ht) with r|r|r
    · exact injWitness _ r
    · exact (incompatible (central hs).2 (central ht).2 r).elim
    · exact (incompatible (central ht).2 (central hs).2 r).elim
  · have empty : labels n D lo = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s hs
      obtain ⟨a,ha,_⟩ := all _ (central hs).1
      exact he ⟨a,ha⟩
    simp [empty]

theorem adjacent (n : ℕ) (hn : 2 ≤ n) : W n 2 1 = min 3 (n-1) := by
  have eq : Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  simp [W,eq]
  omega

theorem anchored (hn : 2 ≤ n) (h : 1 ≤ D) : W n D 1 = 1 + W n D 2 := by
  have eq : Icc 1 D = insert 1 (Icc 2 D) := by ext; simp; omega
  unfold W
  rw [eq,sum_insert (by simp)]
  rw [min_eq_left (by omega : 1 ≤ n-1)]

theorem unrestricted (n : ℕ) : W n (n-1) 1 = n*n/4 := by
  rw [← size]
  let R := (range (n/2)) ×ˢ (Ico (n/2) n)
  let f : Label → Pair := fun s => ((witness n s).1,(witness n s).1+s.1)
  have eq : (labels n (n-1) 1).card = R.card := by
    apply card_bij (fun s _ => f s)
    · intro s hs
      have ⟨a,b⟩ := central hs
      simp only [R,mem_product,mem_range,mem_Ico,f]
      unfold Cross at b
      unfold Adm at a
      change _ ∧ _ ≤ (witness n s).1 + (witness n s).2 ∧
        (witness n s).1 + (witness n s).2 < _
      omega
    · intro s _ t _ e
      apply injWitness n
      simp only [f,Prod.mk.injEq] at e
      exact Prod.ext e.1 (show s.1 = t.1 by omega)
    · rintro ⟨i,j⟩ hij
      simp only [R,mem_product,mem_range,mem_Ico] at hij
      refine ⟨⟨j-i,i-(n/2-(j-i))⟩,?_,?_⟩
      · simp only [labels,mem_sigma,mem_Icc,mem_range]; omega
      · simp only [f,witness,Prod.mk.injEq]; omega
  rw [eq]
  simp only [R,card_product,card_range,Nat.card_Ico]
  have h : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  rcases h with h|h
  · have a : n-n/2 = n/2 := by omega
    have b : n*n = 4*(n/2*(n/2)) := by nlinarith
    rw [a,b,Nat.mul_div_cancel_left _ (by decide)]
  · have a : n-n/2 = n/2+1 := by omega
    have b : n*n = 4*(n/2*(n/2+1))+1 := by nlinarith
    rw [a,b]; omega

-- Each entry is a closing cost plus, when d>1, the final skip cost.
-- The seed can be charged to (0,1). Straight costs vanish for an anchor.
theorem auditBound (l : 1 ≤ lo) (B : Finset Pair)
    (ha : ∀ b ∈ B, Adm n D lo b) (policy fixed : Pair → ℝ) (M : ℝ)
    (dom : ∀ b ∈ B, policy b ≤ fixed b)
    (test : ∀ s ∈ labels n D lo, (∑ b ∈ B with color b = s, fixed b) ≤ M) :
    ∑ b ∈ B, policy b ≤ (W n D lo : ℝ) * M := by
  have hm : ∀ b ∈ B, color b ∈ labels n D lo := by
    intro b hb
    obtain ⟨s,hs,_,e⟩ := covered l (ha b hb)
    exact e.symm ▸ hs
  apply (sum_le_sum dom).trans
  rw [← sum_fiberwise_of_maps_to hm fixed]
  apply (sum_le_sum test).trans
  simp [size]

-- On the middle cut, every nonzero active comparison has exactly the common cost.
theorem equalHits (a : ℝ) (p : Label → ℝ)
    (pos : ∀ s ∈ labels n D lo, 0 < p s) :
    (∑ s ∈ labels n D lo, p s * (a / p s)) = (W n D lo : ℝ)*a := by
  trans ∑ _ ∈ labels n D lo, a
  · exact sum_congr rfl (fun s hs => mul_div_cancel₀ _ (pos s hs).ne')
  · simp [size]

theorem fixedBound (F : Finset Label) (sub : F ⊆ labels n D lo)
    (ord : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → Before (witness n s) (witness n t))
    (a : ℝ) (p : Label → ℝ) (non : 0 ≤ a) (pos : ∀ s ∈ F, 0 < p s) :
    ∑ s ∈ F, p s * (a / p s) ≤ a := by
  have one : F.card ≤ 1 := card_le_one.mpr (by
    intro s hs t ht
    by_contra ne
    exact incompatible (central (sub hs)).2 (central (sub ht)).2 (ord s hs t ht ne))
  have h : (∑ s ∈ F, p s * (a / p s)) = ∑ _ ∈ F, a :=
    sum_congr rfl (fun s hs => mul_div_cancel₀ _ (pos s hs).ne')
  rw [h,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left non (by exact_mod_cast one)

noncomputable section
def bern (p : ℝ) (v : Bool) := if v then p else 1-p
def KL (p q : ℝ) :=
  p*Real.log (p/q) + (1-p)*Real.log ((1-p)/(1-q))

lemma logTerm {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p - q ≤ p*Real.log (p/q) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
  rw [mul_sub,mul_div_cancel₀ _ hp.ne',mul_one,Real.log_div hq.ne' hp.ne'] at h
  rw [Real.log_div hp.ne' hq.ne']
  linarith

theorem KL_nonneg {p q : ℝ} (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    0 ≤ KL p q := by
  unfold KL
  linarith [logTerm hp hq,logTerm (sub_pos.mpr hp') (sub_pos.mpr hq')]

theorem tune {p b a : ℝ} (hp : 0 < p) (pb : p ≤ b) (hb : b < 1)
    (ha : 0 ≤ a) (le : a ≤ KL p b) : ∃ q ∈ Set.Icc p b, KL p q = a := by
  have h : ContinuousOn (KL p) (Set.Icc p b) := by
    unfold KL
    have hp' : 0 < 1-p := by linarith
    have f : ∀ x ∈ Set.Icc p b, 0 < x := fun x hx => hp.trans_le hx.1
    have g : ∀ x ∈ Set.Icc p b, 0 < 1-x := fun x hx =>
      sub_pos.mpr (hx.2.trans_lt hb)
    exact (continuousOn_const.mul ((continuousOn_const.div continuousOn_id
      (fun x hx => (f x hx).ne')).log (fun x hx => (div_pos hp (f x hx)).ne'))).add
      (continuousOn_const.mul ((continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun x hx => (g x hx).ne')).log (fun x hx => (div_pos hp' (g x hx)).ne')))
  have z : KL p p = 0 := by
    simp [KL,div_self hp.ne',div_self (show 1-p ≠ 0 by linarith)]
  exact intermediate_value_Icc pb h ⟨by rwa [z],le⟩

variable {X R : Type} [Fintype X] [Fintype R]
-- R indexes all labelled rows, including the visible content. The mass
-- hypotheses are cylinder identities, not inequalities on log losses.
theorem decompose (P Q : X → ℝ) (p q w : R → ℝ)
    (take : X → R → Bool) (bit : X → R → Bool)
    (pr : ∀ x r, 0 < bern (p r) (bit x r))
    (qr : ∀ x r, 0 < bern (q r) (bit x r))
    (pathP : ∀ x, P x = ∏ r, if take x r then bern (p r) (bit x r) else 1)
    (pathQ : ∀ x, Q x = ∏ r, if take x r then bern (q r) (bit x r) else 1)
    (mass : ∀ r v, (∑ x, if take x r && bit x r == v then P x else 0) =
      w r * bern (p r) v) :
    (∑ x, P x * Real.log (P x / Q x)) = ∑ r, w r * KL (p r) (q r) := by
  let cost := fun (r : R) (v : Bool) => Real.log (bern (p r) v / bern (q r) v)
  have row (x : X) : Real.log (P x / Q x) =
      ∑ r, if take x r then cost r (bit x r) else 0 := by
    rw [pathP,pathQ,← prod_div_distrib, Real.log_prod]
    · apply sum_congr rfl
      intro r _
      cases e : take x r <;> simp [cost]
    · intro r _
      cases e : take x r <;> simp [(pr x r).ne',(qr x r).ne']
  simp_rw [row,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  have h (x : X) : P x * (if take x r then cost r (bit x r) else 0) =
      (if take x r && bit x r == true then P x else 0) * cost r true +
      (if take x r && bit x r == false then P x else 0) * cost r false := by
    cases e : take x r <;> cases z : bit x r <;> simp
  simp_rw [h]
  rw [sum_add_distrib,← sum_mul,← sum_mul,mass,mass]
  simp [cost,bern,KL,mul_add,mul_assoc]

theorem visitedBound (p q w : R → ℝ) (useRow : R → Bool)
    (hp : ∀ r, 0 < p r ∧ p r < 1) (hq : ∀ r, 0 < q r ∧ q r < 1)
    (hw : ∀ r, 0 ≤ w r) :
    (∑ r, (if useRow r then w r else 0)*KL (p r) (q r)) ≤
      ∑ r, w r * KL (p r) (q r) := by
  apply sum_le_sum
  intro r _
  exact mul_le_mul_of_nonneg_right (by split <;> simp [hw r])
    (KL_nonneg (hp r).1 (hp r).2 (hq r).1 (hq r).2)

def wt (P : X → ℝ) (f : X → Bool) := ∑ x, if f x then P x else 0

lemma splitWt (P : X → ℝ) (c b : X → Bool) :
    wt P (fun x => c x && b x) + wt P (fun x => c x && !b x) = wt P c := by
  unfold wt
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases hc : c x <;> cases hb : b x <;> simp [hc,hb]

theorem cylinders (P : X → ℝ) (c b : X → Bool) (flag : Bool) (p : ℝ)
    (pos : 0 < wt P c) (cond : p = wt P (fun x => c x && b x) / wt P c)
    (v : Bool) :
    (∑ x, if (c x && flag) && b x == v then P x else 0) =
       (if flag then wt P c else 0) * bern p v := by
  cases flag
  · simp
  have h : wt P c * p = wt P (fun x => c x && b x) := by
    rw [cond,mul_div_cancel₀ _ pos.ne']
  cases v
  · have e := eq_sub_of_add_eq' (splitWt P c b)
    rw [← h] at e
    simpa [wt,bern,mul_sub] using e
  · simpa [wt,bern] using h.symm

theorem finiteKL (P Q : X → ℝ) (p q : R → ℝ)
    (c bit : R → X → Bool) (flag : R → Bool)
    (pr : ∀ x r, 0 < bern (p r) (bit r x))
    (qr : ∀ x r, 0 < bern (q r) (bit r x))
    (pathP : ∀ x, P x = ∏ r, if c r x && flag r then bern (p r) (bit r x) else 1)
    (pathQ : ∀ x, Q x = ∏ r, if c r x && flag r then bern (q r) (bit r x) else 1)
    (pos : ∀ r, 0 < wt P (c r))
    (cond : ∀ r, p r = wt P (fun x => c r x && bit r x) / wt P (c r)) :
    (∑ x, P x * Real.log (P x / Q x)) =
      ∑ r, (if flag r then wt P (c r) else 0) * KL (p r) (q r) :=
  decompose P Q p q _ (fun x r => c r x && flag r) (fun x r => bit r x)
    pr qr pathP pathQ (fun r => cylinders P _ _ _ _ (pos r) (cond r))

-- Telescoping likelihood on a fixed output word, with a potential equal
-- to the mass of its partially filled cylinder.
theorem telescope (a : ℕ → ℝ) (h : ∀ i, 0 < a i) (one : a 0 = 1) (n : ℕ) :
    (∏ i ∈ range n, a (i+1) / a i) = a n := by
  induction n with
  | zero => simp [one]
  | succ n ih => rw [prod_range_succ,ih,mul_div_cancel₀ _ (h n).ne']

-- Normalization of a finite labelled decision tree by a split induction.
inductive Generates (X : Type) : Finset X → (X → ℝ) → Prop
| leaf (x : X) (f : X → ℝ) (h : f x = 1) : Generates X {x} f
| fork {s t : Finset X} {f g : X → ℝ} (h : Generates X s f) (k : Generates X t g)
    (sep : Disjoint s t) (p : ℝ) (l : X → ℝ) (a : ∀ x ∈ s, l x = p * f x)
    (b : ∀ x ∈ t, l x = (1-p) * g x) [DecidableEq X] :
    Generates X (s ∪ t) l

omit [Fintype X] in
theorem normalize {s : Finset X} {f : X → ℝ} (h : Generates X s f) :
    ∑ x ∈ s, f x = 1 := by
  induction h with
  | leaf x f h => simpa
  | fork h k sep p l a b ih ik =>
    rw [sum_union sep, sum_congr rfl a, sum_congr rfl b,← mul_sum,← mul_sum,ih,ik]
    ring

-- Weighted mixtures of later conditional biases, with a common margin.
theorem greedy {I : Type} (A : Finset I) (weight future : I → ℝ)
    (now gap : ℝ) (pos : ∀ i ∈ A, 0 ≤ weight i)
    (unit : ∑ i ∈ A, weight i = 1)
    (later : ∀ i ∈ A, future i ≤ now - gap) :
    (∑ i ∈ A, weight i * future i) ≤ now - gap := by
  calc
    _ ≤ ∑ i ∈ A, weight i * (now - gap) := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (later i hi) (pos i hi)
    _ = _ := by rw [← sum_mul,unit,one_mul]

-- Simultaneous KL comparison on the same finite row space.
theorem testBound (p q w : R → ℝ) (useRow : R → Bool)
    (test : Label → R → Bool) (cap : ℝ)
    (hp : ∀ r, 0 < p r ∧ p r < 1) (hq : ∀ r, 0 < q r ∧ q r < 1)
    (hw : ∀ r, 0 ≤ w r)
    (covers : ∀ r, useRow r = true → p r ≠ q r → ∃ s ∈ labels n D lo, test s r = true)
    (budget : ∀ s ∈ labels n D lo,
      ∑ r, (if test s r then w r else 0)*KL (p r) (q r) ≤ cap) :
    (∑ r, (if useRow r then w r else 0)*KL (p r) (q r)) ≤ (W n D lo : ℝ) * cap := by
  let f := fun s r => (if test s r then w r else 0)*KL (p r) (q r)
  have g (s : Label) (r : R) : 0 ≤ f s r := by
    exact mul_nonneg (by split <;> simp [hw])
      (KL_nonneg (hp r).1 (hp r).2 (hq r).1 (hq r).2)
  trans ∑ s ∈ labels n D lo, ∑ r, f s r
  · rw [sum_comm (s:=labels n D lo)]
    apply sum_le_sum
    intro r _
    by_cases a : useRow r = true
    · by_cases e : p r = q r
      · have z : KL (p r) (q r) = 0 := by
          rw [e]
          simp [KL,div_self (hq r).1.ne',div_self (sub_pos.mpr (hq r).2).ne']
        simp only [z,mul_zero]
        exact sum_nonneg fun s _ => g s r
      obtain ⟨s,hs,hsr⟩ := covers r a e
      have z := single_le_sum (f:=fun s => f s r) (fun s _ => g s r) hs
      simpa only [f,hsr,a,if_true] using z
    · simp only [if_neg a,zero_mul]
      exact sum_nonneg fun s _ => g s r
  · exact (sum_le_sum budget).trans (by simp [size])

-- One bounded binary adjustment per cut edge, with positive visit weights.
theorem simultaneous (p w : Label → ℝ) (b a : ℝ) (hb : b < 1)
    (ha : 0 ≤ a)
    (ok : ∀ s ∈ labels n D lo, 0 < p s ∧ p s ≤ b ∧ 0 < w s ∧ a ≤ KL (p s) b * w s) :
    ∃ q : Label → ℝ, (∀ s ∈ labels n D lo, p s ≤ q s ∧ q s ≤ b ∧ w s * KL (p s) (q s) = a) ∧
      (∑ s ∈ labels n D lo, w s * KL (p s) (q s)) = (W n D lo : ℝ) * a ∧
      ∀ F ⊆ labels n D lo, (∀ s ∈ F, ∀ t ∈ F, s ≠ t → Before (witness n s) (witness n t)) →
        ∑ s ∈ F, w s * KL (p s) (q s) ≤ a := by
  classical
  have ex (s) (h : s ∈ labels n D lo) :
      ∃ y ∈ Set.Icc (p s) b, KL (p s) y = a / w s := by
    obtain ⟨hp,hb',hw,z⟩ := ok s h
    exact tune hp hb' hb (div_nonneg ha hw.le) ((div_le_iff₀ hw).2 z)
  choose! q hq he using ex
  have pos := fun s h => (ok s h).2.2.1
  refine ⟨q,?_,?_,?_⟩
  · intro s hs
    exact ⟨(hq s hs).1,(hq s hs).2,by rw [he s hs,mul_div_cancel₀ _ (pos s hs).ne']⟩
  · rw [← equalHits a w pos]
    exact sum_congr rfl (fun s hs => by rw [he s hs])
  · intro F sub ord
    apply le_trans _ (fixedBound F sub ord a w ha (fun s hs => pos s (sub hs)))
    exact le_of_eq <| sum_congr rfl (fun s hs => by rw [he s (sub hs)])
end
-- H is the chronological bit string. A policy may be represented by a
-- function of H because a word can be replayed from its visible coordinates.
abbrev Policy := List Bool → ℕ
def Trace (a : Policy) (x : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | t+1 => let h := Trace a x t; x (a h) :: h

def SameOn (a : Policy) (x y : ℕ → Bool) (t : ℕ) :=
  ∀ j < t, x (a (Trace a x j)) = y (a (Trace a x j))

theorem replay (a : Policy) (x y : ℕ → Bool) (t : ℕ) (h : SameOn a x y t) :
    Trace a x t = Trace a y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have z := ih fun j hj => h j (by omega)
    simp only [Trace]
    rw [h t (by omega),z]

def Fresh (a : Policy) (t : ℕ) := ∀ x j k, j < k → k < t →
    a (Trace a x j) ≠ a (Trace a x k)

theorem everyWord (a : Policy) (h : List Bool) (valid : Fresh a h.length) :
    ∃ x, Trace a x h.length = h := by
  induction h with
  | nil => exact ⟨fun _ => false,rfl⟩
  | cons b h ih =>
    obtain ⟨x,hx⟩ := ih (fun y j k hj hk => valid y j k hj (by simp; omega))
    let y := Function.update x (a (Trace a x h.length)) b
    have s : SameOn a x y h.length := by
      intro j hj
      exact (Function.update_of_ne (valid x _ _ hj (by simp)) b x).symm
    refine ⟨y,?_⟩
    rw [List.length_cons,Trace,← replay a x y _ s]
    simp [y,hx]

-- Arbitrary score vectors on the middle cut. Each minimum suite tests
-- exactly one of these edges on each path.
theorem vectorTune (p w z : Label → ℝ) (b : ℝ) (hb : b < 1)
    (ok : ∀ s ∈ labels n D lo, 0 < p s ∧ p s ≤ b ∧ 0 < w s ∧
      0 ≤ z s ∧ z s ≤ KL (p s) b * w s) :
    ∃ q : Label → ℝ, (∀ s ∈ labels n D lo, p s ≤ q s ∧ q s ≤ b ∧ w s * KL (p s) (q s) = z s) ∧
      (∑ s ∈ labels n D lo, w s * KL (p s) (q s)) = ∑ s ∈ labels n D lo, z s := by
  classical
  have ex (s) (h : s ∈ labels n D lo) :
      ∃ y ∈ Set.Icc (p s) b, KL (p s) y = z s / w s := by
    obtain ⟨hp,hb',hw,hz,le⟩ := ok s h
    exact tune hp hb' hb (div_nonneg hz hw.le) ((div_le_iff₀ hw).2 le)
  choose! q hq he using ex
  have same (s) (hs : s ∈ labels n D lo) : w s * KL (p s) (q s) = z s := by
    rw [he s hs,mul_div_cancel₀ _ (ok s hs).2.2.1.ne']
  exact ⟨q,fun s hs => ⟨(hq s hs).1,(hq s hs).2,same s hs⟩,sum_congr rfl same⟩

-- Extremal allocation to visited rows of an edge. A and B are the
-- intervals of attainable costs on visited and missed cylinders.
theorem allocate {a b c d z : ℝ} (ab : a ≤ b) (cd : c ≤ d)
    (lo : a+c ≤ z) (hi : z ≤ b+d) :
    let u := min b (z-c)
    a ≤ u ∧ u ≤ b ∧ c ≤ z-u ∧ z-u ≤ d ∧
    ∀ v, v ≤ b → c ≤ z-v → v ≤ u := by
  dsimp
  have low : a ≤ z-c := by linarith
  have v := min_le_right b (z-c)
  refine ⟨le_min ab low, min_le_left _ _, by linarith, ?_, ?_⟩
  · have : z-d ≤ min b (z-c) := le_min (by linarith) (by linarith)
    linarith
  · intro r h k
    exact le_min h (by linarith)

-- Integer capacity step for balanced routing. New histories get all
-- unused parents. Each old cohort sends exactly its reservation.
theorem reserve (t : ℕ) (count need : ℕ → ℕ)
    (avail : ∀ i ∈ range t, need i ≤ count i)
    (capacity : ∑ i ∈ range (t+1), need i ≤ ∑ i ∈ range t, count i) :
    2 * need t ≤ ∑ i ∈ range t, 2 * (count i - need i) := by
  rw [← mul_sum]
  have h : (∑ i ∈ range t, (count i - need i)) + ∑ i ∈ range t, need i =
      ∑ i ∈ range t, count i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i hi => Nat.sub_add_cancel (avail i hi))
  rw [sum_range_succ] at capacity
  omega

noncomputable section
-- A labelled row represents a location together with one visible assignment.
-- compat is the chain-rule product for the reference along each full word.
structure Reference (Y S : Type) [Fintype Y] [Fintype S] where
  P : Y → ℝ
  p : S → ℝ
  c : S → Y → Bool
  bit : S → Y → Bool
  hp : ∀ r, 0 < p r ∧ p r < 1
  pos : ∀ r, 0 < wt P (c r)
  cond : ∀ r, p r = wt P (fun x => c r x && bit r x) / wt P (c r)

variable {X R : Type} [Fintype X] [Fintype R] (A : Reference X R)
def joint (q : R → ℝ) (flag : R → Bool) (x : X) :=
  ∏ r, if A.c r x && flag r then bern (q r) (A.bit r x) else 1
def compat (flag : R → Bool) := ∀ x, A.P x = joint A A.p flag x
def score (q : R → ℝ) (flag : R → Bool) :=
  ∑ x, A.P x * Real.log (A.P x / joint A q flag x)

theorem identityKL (q : R → ℝ) (flag : R → Bool) (h : compat A flag)
    (hq : ∀ r, 0 < q r ∧ q r < 1) :
    score A q flag = ∑ r, (if flag r then wt A.P (A.c r) else 0) * KL (A.p r) (q r) := by
  apply finiteKL A.P _ _ _ A.c A.bit flag _ _ h (fun _ => rfl) A.pos A.cond
  · intro x r
    unfold bern
    split
    · exact (A.hp r).1
    · exact sub_pos.mpr (A.hp r).2
  · intro x r
    unfold bern
    split
    · exact (hq r).1
    · exact sub_pos.mpr (hq r).2

theorem outputBound (q : R → ℝ) (flag : R → Bool) (test : Label → R → Bool)
    (h : compat A flag) (ht : ∀ s ∈ labels n D lo, compat A (test s))
    (hq : ∀ r, 0 < q r ∧ q r < 1)
    (covers : ∀ r, flag r = true → A.p r ≠ q r →
      ∃ s ∈ labels n D lo, test s r = true) :
    score A q flag ≤ ∑ s ∈ labels n D lo, score A q (test s) := by
  rw [identityKL A q flag h hq]
  have eq := sum_congr (show labels n D lo = labels n D lo from rfl)
    (fun s hs => identityKL A q (test s) (ht s hs) hq)
  rw [eq,sum_comm (s:=labels n D lo)]
  apply sum_le_sum
  intro r _
  let f := fun s => (if test s r then wt A.P (A.c r) else 0)*KL (A.p r) (q r)
  have g (s : Label) : 0 ≤ f s := by
    exact mul_nonneg (by split; exact (A.pos r).le; exact le_rfl)
      (KL_nonneg (A.hp r).1 (A.hp r).2 (hq r).1 (hq r).2)
  by_cases a : flag r = true
  · by_cases e : A.p r = q r
    · have z : KL (A.p r) (q r) = 0 := by
        rw [e]
        simp [KL,div_self (hq r).1.ne',div_self (sub_pos.mpr (hq r).2).ne']
      simp [z]
    obtain ⟨s,hs,hsr⟩ := covers r a e
    have z := single_le_sum (f:=f) (fun s _ => g s) hs
    simpa only [f,hsr,a,if_true] using z
  · simp only [if_neg a,zero_mul]
    exact sum_nonneg fun s _ => g s

-- Allocate an arbitrary nonnegative loss to one binary row. The explicit
-- endpoint follows by bounding the first KL summand below by p-b.
theorem unboundedTune {p z : ℝ} (hp : 0 < p) (lt : p < 1) (hz : 0 ≤ z) :
    ∃ q, p ≤ q ∧ q < 1 ∧ KL p q = z := by
  let t := (z+1)/(1-p)
  let b := 1 - (1-p)/Real.exp t
  have g : 0 < 1-p := sub_pos.mpr lt
  have tp : 0 < t := div_pos (by linarith) g
  have ex := Real.exp_pos t
  have pb : p ≤ b := by
    have h := div_le_self g.le (Real.one_le_exp_iff.mpr tp.le)
    unfold b; linarith
  have hb : b < 1 := sub_lt_self _ (div_pos g ex)
  have bound : z ≤ KL p b := by
    have h := logTerm hp (hp.trans_le pb)
    have r : (1-p)/(1-b) = Real.exp t := by
      unfold b
      rw [sub_sub_cancel,div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ g.ne']
    have s : (1-p)*t = z+1 := mul_div_cancel₀ _ g.ne'
    unfold KL
    rw [r,Real.log_exp,s]
    linarith
  obtain ⟨q,mem,eq⟩ := tune hp pb hb hz bound
  exact ⟨q,mem.1,mem.2.trans_lt hb,eq⟩

-- Any pattern of nonnegative labelled-row costs is simultaneously attainable.
-- For every compatible policy the resulting OUTPUT divergence is its row sum.
theorem realize (z : R → ℝ) (hz : ∀ r, 0 ≤ z r) :
    ∃ q : R → ℝ, (∀ r, A.p r ≤ q r ∧ q r < 1 ∧ (z r = 0 → q r = A.p r)) ∧
    ∀ flag, compat A flag → score A q flag = ∑ r, if flag r then z r else 0 := by
  classical
  have ex (r : R) : ∃ y, A.p r ≤ y ∧ y < 1 ∧ (z r = 0 → y = A.p r) ∧
      KL (A.p r) y = z r / wt A.P (A.c r) := by
    by_cases zero : z r = 0
    · exact ⟨A.p r,le_rfl,(A.hp r).2,fun _ => rfl,by
        simp [zero,KL,div_self (A.hp r).1.ne',div_self (sub_pos.mpr (A.hp r).2).ne']⟩
    obtain ⟨q,l,u,e⟩ := unboundedTune (A.hp r).1 (A.hp r).2
      (div_nonneg (hz r) (A.pos r).le)
    exact ⟨q,l,u,fun he => (zero he).elim,e⟩
  choose q l u eq cost using ex
  refine ⟨q,fun r => ⟨l r,u r,eq r⟩,?_⟩
  intro flag h
  rw [identityKL A q flag h (fun r => ⟨(A.hp r).1.trans_le (l r),u r⟩)]
  apply sum_congr rfl
  intro r _
  rw [cost]
  split
  · exact mul_div_cancel₀ _ (A.pos r).ne'
  · simp

-- One charged assignment for each crossing closure. All flags below are
-- rows, so membership refers to testing that edge on that assignment.
theorem onCut (pick : Label → R) (b : Label → ℝ)
    (positive : ∀ i ∈ labels n D lo, 0 ≤ b i) :
    ∃ q : R → ℝ, (∀ r, A.p r ≤ q r ∧ q r < 1 ∧
      ((∀ i ∈ labels n D lo, pick i ≠ r) → q r = A.p r)) ∧
    ∀ flag, compat A flag →
      score A q flag = ∑ i ∈ labels n D lo, if flag (pick i) then b i else 0 := by
  classical
  let z := fun r => ∑ i ∈ labels n D lo, if pick i = r then b i else 0
  have hz (r) : 0 ≤ z r := sum_nonneg fun i hi => by split <;> simp [positive i hi]
  obtain ⟨q,good,law⟩ := realize A z hz
  refine ⟨q,fun r => ⟨(good r).1,(good r).2.1,?_⟩,?_⟩
  · intro miss
    apply (good r).2.2
    exact sum_eq_zero (fun i hi => if_neg (miss i hi))
  · intro flag h
    rw [law flag h]
    trans ∑ r, ∑ i ∈ labels n D lo, if pick i = r then
      (if flag r then b i else 0) else 0
    · apply sum_congr rfl
      intro r _
      cases he : flag r <;> simp [z]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp

def Ordered (f : R → Bool) (pick : Label → R) (n D lo : ℕ) :=
  ∀ i ∈ labels n D lo, ∀ j ∈ labels n D lo,
    f (pick i) = true → f (pick j) = true →
    i = j ∨ Before (witness n i) (witness n j) ∨ Before (witness n j) (witness n i)

omit [Fintype X] [Fintype R] in
theorem atMostOne (f : R → Bool) (pick : Label → R) (h : Ordered f pick n D lo) :
    ((labels n D lo).filter fun i => f (pick i) = true).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,ai⟩ := mem_filter.mp hi
  obtain ⟨hj,aj⟩ := mem_filter.mp hj
  rcases h i hi j hj ai aj with e|e|e
  · exact e
  · exact (incompatible (central hi).2 (central hj).2 e).elim
  · exact (incompatible (central hj).2 (central hi).2 e).elim

theorem sharpOutput (pick : Label → R) (a : R → Bool) (ha : compat A a)
    (reachable : ∀ i ∈ labels n D lo, a (pick i) = true)
    (b : Label → ℝ) (pos : ∀ i ∈ labels n D lo, 0 ≤ b i) :
    ∃ q : R → ℝ, (∀ r, A.p r ≤ q r ∧ q r < 1 ∧
      ((∀ i ∈ labels n D lo, pick i ≠ r) → q r = A.p r)) ∧
      score A q a = ∑ i ∈ labels n D lo, b i ∧
      (∀ f, compat A f → Ordered f pick n D lo →
        (∀ M : ℝ, 0 ≤ M → (∀ i ∈ labels n D lo, b i ≤ M) → score A q f ≤ M) ∧
        (∀ j ∈ labels n D lo, f (pick j) = true → score A q f = b j)) := by
  classical
  obtain ⟨q,hq,law⟩ := onCut A pick b pos
  refine ⟨q,hq,?_,?_⟩
  · rw [law a ha]
    exact sum_congr rfl fun i hi => if_pos (reachable i hi)
  intro f hf ord
  rw [law f hf,← sum_filter]
  have h := atMostOne f pick ord
  constructor
  · intro M hM hm
    apply (sum_le_card_nsmul _ _ M (fun i hi => hm i (mem_filter.mp hi).1)).trans
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left hM (by exact_mod_cast h)
  · intro j hj hit
    have mem : j ∈ (labels n D lo).filter (fun i => f (pick i) = true) :=
      mem_filter.mpr ⟨hj,hit⟩
    rw [sum_eq_single_of_mem j mem]
    intro i hi ne
    exact (ne (card_le_one.mp h i hi j mem)).elim

theorem outputFactor (q : R → ℝ) (flag : R → Bool) (test : Label → R → Bool)
    (h : compat A flag) (ht : ∀ s ∈ labels n D lo, compat A (test s))
    (hq : ∀ r, 0 < q r ∧ q r < 1)
    (covers : ∀ r, flag r = true → A.p r ≠ q r →
      ∃ s ∈ labels n D lo, test s r = true)
    (M : ℝ) (budget : ∀ s ∈ labels n D lo, score A q (test s) ≤ M) :
    score A q flag ≤ (W n D lo : ℝ)*M := by
  apply (outputBound A q flag test h ht hq covers).trans
  exact (sum_le_sum budget).trans (by simp [size])

end
-- Integer inequalities for the balanced routing construction.
theorem grows (k : ℕ) (hk : 8 ≤ k) : k*(k+1) ≤ 2^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [show k+1-1=k-1+1 by omega,pow_succ]
    nlinarith

theorem slack {t k : ℕ} (hk : 8 ≤ k) (ht : 4 ≤ t) (tk : t < k) :
    t*k ≤ 2^(t-1)*(k-t) := by
  by_cases h : t < 8
  · have : t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> norm_num <;> omega
  · apply le_trans _ (Nat.mul_le_mul_right (k-t) (grows t (by omega)))
    have r : k ≤ (t+1)*(k-t) := by
      have := Nat.mul_le_mul_left t (show 1 ≤ k-t by omega)
      nlinarith [show k-t+t=k by omega]
    rw [mul_assoc]
    exact Nat.mul_le_mul_left t r

-- Rounded demand per group is the least integer whose scaled capacity fits.
def demand (v scale : ℕ) := (v+scale-1)/scale
lemma fits {v s a : ℕ} (p : 0 < s) : demand v s ≤ a ↔ v ≤ a*s := by
  unfold demand
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul p, Nat.succ_mul]
  omega

lemma nextDemand (v s : ℕ) (p : 0 < s) : demand v s ≤ 2 * demand v (2*s) := by
  have l := (fits (v:=v) (a:=demand v (2*s)) (by omega : 0 < 2*s)).mp le_rfl
  rw [fits p]
  exact l.trans (le_of_eq (by ring))

theorem demandTotal {k t : ℕ} (hk : 8 ≤ k) (ht : 4 ≤ t) (tk : t < k)
    (v : ℕ → ℕ) (s : ℕ) (p : 0 < s)
    (avg : (∑ i ∈ range t, v i) * k ≤ t * 2^(t-1) * s) :
    ∑ i ∈ range t, demand (v i) s ≤ 2^(t-1) := by
  have up (i : ℕ) : demand (v i) s * s ≤ v i + s := by
    unfold demand
    exact (Nat.div_mul_le_self _ _).trans (by omega)
  have bd := sum_le_sum (s:=range t) (fun i _ => up i)
  rw [← sum_mul,sum_add_distrib,sum_const,card_range,smul_eq_mul] at bd
  have h := Nat.mul_le_mul_right k bd
  have hs := Nat.mul_le_mul_right s (slack hk ht tk)
  have r := Nat.sub_add_cancel tk.le
  apply Nat.le_of_mul_le_mul_right _ p
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
  apply h.trans
  rw [add_mul]
  apply (Nat.add_le_add_right avg _).trans
  calc
    _ = t * 2^(t-1) * s + t*k*s := by ring
    _ ≤ t * 2^(t-1) * s + 2^(t-1)*(k-t)*s := Nat.add_le_add_left hs _
    _ = 2^(t-1)*s*((k-t)+t) := by ring
    _ = _ := by rw [r]

-- Deepest masks for a set of consecutive starts are pairwise incomparable.
theorem deepest {x y m D : ℕ} (xy : x < y) (ym : y < m) (span : y < x+D) :
    ¬ (∀ z, Filled x (min (m-1) (x+D-1)) z → Filled y (min (m-1) (y+D-1)) z) ∧
    ¬ (∀ z, Filled y (min (m-1) (y+D-1)) z → Filled x (min (m-1) (x+D-1)) z) := by
  unfold Filled
  constructor
  · intro h; have := h y; omega
  · intro h; have := h x; omega

noncomputable section
variable {X R : Type} [Fintype X] [Fintype R] (A : Reference X R)

-- Successive visible cylinders for a full word x. Appending r is allowed
-- when its conditioning event is exactly the current cylinder.
inductive Chain (x : X) : Finset R → (X → Bool) → Prop
  | start : Chain x ∅ (fun _ => true)
  | extend {s : Finset R} {r : R} [DecidableEq R]
      (old : Chain x s (A.c r)) (fresh : r ∉ s) :
      Chain x (insert r s) (fun y => A.c r y && A.bit r y == A.bit r x)

theorem chainProduct (unit : ∑ x, A.P x = 1) {x : X} {s : Finset R}
    {c : X → Bool} (h : Chain A x s c) :
    (∏ r ∈ s, bern (A.p r) (A.bit r x)) = wt A.P c := by
  induction h with
  | start => simp [wt,unit]
  | @extend s r _ _ fresh ih =>
    rw [prod_insert fresh,ih,mul_comm]
    simpa only [Bool.and_true, if_true,wt] using
      (cylinders A.P (A.c r) (A.bit r) true (A.p r) (A.pos r) (A.cond r) (A.bit r x)).symm

def Reads (a : R → Bool) := ∀ x, ∃ c : X → Bool,
  Chain A x (univ.filter fun r => A.c r x && a r) c ∧ (∀ y, c y = true ↔ y = x)

theorem compatible (unit : ∑ x, A.P x = 1) {a : R → Bool} (h : Reads A a) :
    compat A a := by
  classical
  intro x
  obtain ⟨c,path,last⟩ := h x
  unfold joint
  rw [← prod_filter,chainProduct A unit path]
  simp [wt,last]

-- Rows used by a policy are assigned to blocks. Every test includes all
-- the rows assigned to its block color, and may use additional rows.
theorem legalBound (unit : ∑ x, A.P x = 1) (l : 1 ≤ lo)
    (q : R → ℝ) (flag : R → Bool) (test : Label → R → Bool)
    (h : Reads A flag) (ht : ∀ s ∈ labels n D lo, Reads A (test s))
    (hq : ∀ r, 0 < q r ∧ q r < 1)
    (tag : R → Pair)
    (active : ∀ r, flag r = true → A.p r ≠ q r → Adm n D lo (tag r))
    (runs : ∀ s ∈ labels n D lo, ∀ r, Cover n D lo s (tag r) →
      flag r = true → A.p r ≠ q r → test s r = true)
    (M : ℝ) (budget : ∀ s ∈ labels n D lo, score A q (test s) ≤ M) :
    score A q flag ≤ (∑ i ∈ Icc lo D, min i (n-i) : ℕ) * M := by
  refine outputFactor A q flag test (compatible A unit h)
    (fun s hs => compatible A unit (ht s hs)) hq ?_ M budget
  intro r f e
  obtain ⟨s,hs,c⟩ := covered l (active r f e)
  exact ⟨s,hs,runs s hs r c f e⟩

theorem legalSharp (unit : ∑ x, A.P x = 1)
    (pick : Label → R) (a : R → Bool) (ha : Reads A a)
    (reachable : ∀ i ∈ labels n D lo, a (pick i) = true)
    (b : Label → ℝ) (pos : ∀ i ∈ labels n D lo, 0 ≤ b i) :
    ∃ q : R → ℝ, (∀ r, A.p r ≤ q r ∧ q r < 1 ∧
      ((∀ i ∈ labels n D lo, pick i ≠ r) → q r = A.p r)) ∧
      score A q a = ∑ i ∈ labels n D lo, b i ∧
      (∀ f, Reads A f → Ordered f pick n D lo →
        (∀ M : ℝ, 0 ≤ M → (∀ i ∈ labels n D lo, b i ≤ M) → score A q f ≤ M) ∧
        (∀ j ∈ labels n D lo, f (pick j) = true → score A q f = b j)) := by
  obtain ⟨q,hq,e,t⟩ := sharpOutput A pick a (compatible A unit ha) reachable b pos
  exact ⟨q,hq,e,fun f hf => t f (compatible A unit hf)⟩
end
-- A second cover for the capped-loss argument. D tiled runs, truncated
-- at the end, serve every skip. Early closures use the short color classes.
theorem truncation (i d m D : ℕ) (h : d ≤ D) (g : i+d ≤ m) :
    d ≤ min D (m-i) := by omega

theorem widthFloor (n D : ℕ) (hn : D < n) (hd : 2 ≤ D) :
    D*D ≤ 4*(W n D 1 - 1) := by
  have h : W (D+1) D 1 ≤ W n D 1 := by
    apply sum_le_sum
    intro i hi
    omega
  have e := unrestricted (D+1)
  rw [Nat.add_sub_cancel] at e
  rw [e] at h
  rw [show (D+1)*(D+1) = D*D + 2*D + 1 by ring] at h
  by_cases h2 : D = 2
  · subst D; omega
  omega

theorem shortCount (D r C : ℕ) (large : 32 ≤ D) (round : 5*r ≤ D+4)
    (lb : D*D ≤ 4*C) :
    8*(2*D+(r-1)*r/2) ≤ 3*C := by
  have hd : 32*D ≤ D*D := Nat.mul_le_mul_right D large
  have hr : 4*(r-1) ≤ D := by omega
  have h := Nat.mul_le_mul hr (by omega : 4*r ≤ D)
  nlinarith [Nat.div_mul_le_self ((r-1)*r) 2]

theorem halfFactor {A M K n D r H C : ℝ} (aa : 0 ≤ A)
    (hm : 0 ≤ M) (hd : 0 < D) (hr : D ≤ 5*r) (short : 8*H ≤ 3*C)
    (near : C*M ≤ 2*A) (split : r*A ≤ r*(H*M) + n*K) :
    A ≤ 20*n*K/D := by
  have g := mul_le_mul_of_nonneg_right short hm
  have z : 4*(H*M) ≤ 3*A := by linarith
  have rr : 0 ≤ r := by linarith
  rw [le_div_iff₀ hd]
  nlinarith [mul_le_mul_of_nonneg_left z rr, mul_le_mul_of_nonneg_left hr aa]

theorem pack (n D L : ℕ) (hn : L ≤ n) (hl : 0 < L) (hs : L ≤ 16*D) :
    n ≤ n/L * (32*D) := by
  have a := Nat.div_add_mod n L
  have b := Nat.mod_lt n hl
  have c : 1 ≤ n/L := (Nat.le_div_iff_mul_le hl).mpr (by simpa)
  have d := Nat.mul_le_mul_left L c
  have e := Nat.mul_le_mul_right (n/L) hs
  nlinarith

-- If block charges are capped, long closes have a deterministic budget.
theorem longBudget {I : Type} (S : Finset I) (length cost : I → ℝ)
    (K r N : ℝ) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (len : ∀ i ∈ S, r ≤ length i) (cap : ∀ i ∈ S, cost i ≤ K)
    (budget : ∑ i ∈ S, length i ≤ N) :
    r * ∑ i ∈ S, cost i ≤ N*K := by
  rw [mul_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right budget hK)
  rw [sum_mul]
  exact sum_le_sum (fun i hi => (mul_le_mul_of_nonneg_left (cap i hi) hr).trans
    (mul_le_mul_of_nonneg_right (len i hi) hK))

-- The count on long enough segments is independent of the segment length.
theorem longSegment (n m D lo : ℕ) (hn : 2*D ≤ n) (hm : 2*D ≤ m) :
    W n D lo = W m D lo := by
  apply sum_congr rfl
  intro d hd
  have := mem_Icc.mp hd
  omega

-- Generic upper bound for a hindsight path score. In particular replay
-- can be evaluated on the reference without a union over all policies.
theorem hindsight {X I : Type} [Fintype X] (P : X → ℝ)
    (pick : X → I) (cost : X → I → ℝ) (U : X → ℝ)
    (pos : ∀ x, 0 ≤ P x) (upper : ∀ x i, cost x i ≤ U x) :
    ∑ x, P x * cost x (pick x) ≤ ∑ x, P x * U x :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (upper x (pick x)) (pos x)
-- A program lists selected blocks, with straight steps in gaps. The third
-- and fourth arguments are the cursor and the finite set still to execute.
-- Each head is a straight march, skips holding its start, and a closure.
inductive Program (m D : ℕ) : ℕ → Finset Pair → Prop
| finish {u : ℕ} (tail : Reach m D u u m m) : Program m D u ∅
| step {u i d : ℕ} {B : Finset Pair} (width : 1 ≤ d ∧ d ≤ D)
    (pad : Reach m D u u i i)
    (extend : Reach m D i i i (i+d-1))
    (close : Reach m D i (i+d-1) (i+d) (i+d))
    (tail : Program m D (i+d) B) :
    Program m D u (insert (i,d) B)

theorem complete {B : Finset Pair} (l : 1 ≤ lo)
    (valid : ∀ b ∈ B, Adm (m+1) D lo b)
    (sep : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → Apart b c)
    (start : u ≤ m) (after : ∀ b ∈ B, u ≤ b.1) :
    Program m D u B := by
  classical
  induction B using Finset.strongInductionOn generalizing u with
  | _ B ih =>
    by_cases nz : B.Nonempty
    · obtain ⟨⟨i,d⟩,mem,least⟩ := exists_min_image B Prod.fst nz
      have v := valid _ mem
      have a := after _ mem
      simp only [Adm] at v
      simp only at a
      obtain ⟨f,g⟩ := block (m:=m) (D:=D) (i:=i) (t:=d)
        (by omega) (by omega) (by omega)
      rw [← insert_erase mem]
      refine Program.step ⟨by omega,by omega⟩ (march a (by omega)) f g ?_
      refine ih _ (erase_ssubset mem)
        (fun b hb => valid b (mem_of_mem_erase hb))
        (fun b hb c hc => sep b (mem_of_mem_erase hb) c (mem_of_mem_erase hc))
        (by omega) ?_
      intro c hc
      obtain ⟨ne,hc⟩ := mem_erase.mp hc
      have s := sep _ mem c hc (Ne.symm ne)
      have j := least c hc
      have w := valid c hc
      simp only [Apart] at s
      simp only [Adm] at w
      simp only at j
      omega
    · rw [not_nonempty_iff_eq_empty.mp nz]
      exact .finish (march start le_rfl)

noncomputable def suite (m D lo : ℕ) (s : Label) : Finset Pair := by
  classical
  exact ((range m) ×ˢ (range (D+1))).filter (fun b => Cover (m+1) D lo s b)

lemma suite_mem (l : 1 ≤ lo) (s : Label) :
    b ∈ suite m D lo s ↔ Cover (m+1) D lo s b := by
  classical
  simp only [suite,mem_filter,mem_product,mem_range]
  refine ⟨And.right,fun c => ⟨?_,c⟩⟩
  have v := c.1
  unfold Adm at v
  omega

theorem executable (m D lo : ℕ) (l : 1 ≤ lo) :
    (∀ s ∈ labels (m+1) D lo, Program m D 0 (suite m D lo s)) ∧
    (∀ b, Adm (m+1) D lo b → ∃ s ∈ labels (m+1) D lo, b ∈ suite m D lo s) := by
  constructor
  · intro s _
    refine complete l (fun _ h => ((suite_mem l s).mp h).1) ?_
      (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    intro b hb c hc ne
    have q := ((suite_mem l s).mp hb).2.trans ((suite_mem l s).mp hc).2.symm
    exact disjointBlocks q ne
  · intro b h
    obtain ⟨s,hs,g⟩ := covered l h
    exact ⟨s,hs,(suite_mem l s).mpr g⟩
-- Two rational supporting lines for a uniform KL capacity bound. Splitting
-- the logarithm into 64 copies plus a remainder keeps the constants rational.
theorem tangent {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) :
    p - q*t^64 + p*64*((t-1)/t) ≤ p*Real.log (p/q) := by
  have po := pow_pos ht 64
  have a := logTerm hp (mul_pos hq po)
  rw [Real.log_div hp.ne' (mul_pos hq po).ne', Real.log_mul hq.ne' po.ne',
      Real.log_pow] at a
  have b := logTerm ht (show 0 < (1:ℝ) by norm_num)
  rw [div_one] at b
  have c : (t-1)/t ≤ Real.log t := (div_le_iff₀ ht).2 (by rw [mul_comm]; exact b)
  have e := mul_le_mul_of_nonneg_left c
    (show 0 ≤ p*64 from mul_nonneg hp.le (by norm_num))
  rw [Real.log_div hp.ne' hq.ne']
  norm_num at a
  linarith only [a,e]

set_option maxHeartbeats 800000 in
theorem capacityKL {p : ℝ} (l : 1/2 ≤ p) (u : p ≤ 501/1000) :
    (14:ℝ)/100 ≤ KL p (3/4) := by
  have a := tangent (show 0 < p by linarith)
    (show (0:ℝ) < 3/4 by norm_num) (show (0:ℝ) < 159/160 by norm_num)
  have b := tangent (show 0 < 1-p by linarith)
    (show (0:ℝ) < 1-3/4 by norm_num) (show (0:ℝ) < 93/92 by norm_num)
  unfold KL
  norm_num at a b ⊢
  linarith only [a,b,u,l]

theorem boundedRow {p w a : ℝ} (l : 1/2 ≤ p) (u : p ≤ 501/1000)
    (hw : 0 < w) (ha : 0 ≤ a) (le : a ≤ 14/100*w) :
    ∃ q ∈ Set.Icc p (3/4), w * KL p q = a := by
  have dev := le.trans (mul_le_mul_of_nonneg_right (capacityKL l u) hw.le)
  obtain ⟨q,g,h⟩ := tune (show 0 < p by linarith) (show p ≤ 3/4 by linarith)
    (by norm_num) (div_nonneg ha hw.le) ((div_le_iff₀ hw).2 dev)
  exact ⟨q,g,by rw [h,mul_div_cancel₀ _ hw.ne']⟩
noncomputable section
variable {X R : Type} [Fintype X] [Fintype R] (A : Reference X R)

-- Simultaneous bounded adjustments on multiple rows per edge. No assumption
-- on the size of an individual cylinder is needed.
theorem boundedRealize (unit : ∑ x, A.P x = 1)
    (base : ∀ r, 1/4 ≤ A.p r ∧ A.p r ≤ 3/4)
    (z : R → ℝ) (hz : ∀ r, 0 ≤ z r)
    (rangeP : ∀ r, z r ≠ 0 → 1/2 ≤ A.p r ∧ A.p r ≤ 501/1000)
    (limit : ∀ r, z r ≤ 14/100 * wt A.P (A.c r)) :
    ∃ q : R → ℝ, (∀ r, A.p r ≤ q r ∧ 1/4 ≤ q r ∧ q r ≤ 3/4 ∧ (z r = 0 → q r = A.p r)) ∧
    ∀ flag, Reads A flag → score A q flag = ∑ r, if flag r then z r else 0 := by
  classical
  have ex (r : R) : ∃ y, A.p r ≤ y ∧ y ≤ 3/4 ∧ (z r = 0 → y = A.p r) ∧
      wt A.P (A.c r) * KL (A.p r) y = z r := by
    by_cases zero : z r = 0
    · exact ⟨A.p r,le_rfl,(base r).2,fun _ => rfl,by
        simp [zero,KL,div_self (A.hp r).1.ne',div_self (sub_pos.mpr (A.hp r).2).ne']⟩
    obtain ⟨q,g,e⟩ := boundedRow (rangeP r zero).1 (rangeP r zero).2
      (A.pos r) (hz r) (limit r)
    exact ⟨q,g.1,g.2,fun he => (zero he).elim,e⟩
  choose q l u eq cost using ex
  refine ⟨q,fun r => ⟨l r,(base r).1.trans (l r),u r,eq r⟩,?_⟩
  intro flag h
  rw [identityKL A q flag (compatible A unit h)
    (fun r => ⟨(A.hp r).1.trans_le (l r),(u r).trans_lt (by norm_num)⟩)]
  apply sum_congr rfl
  intro r _
  split
  · exact cost r
  · simp

-- Group rows by crossed edge. The mass bound is only on each group.
omit [Fintype R] in
theorem groupBudget {I : Type} [Fintype I] [DecidableEq I] (S : Finset R)
    (w : R → ℝ) (positive : ∀ r, 0 < w r) (tag : R → I) (a : ℝ)
    (ha : 0 < a) (funded : ∀ i : I, a ≤ 14/100 * ∑ r ∈ S with tag r = i, w r) :
    ∃ z : R → ℝ, (∀ r, 0 ≤ z r ∧ z r ≤ 14/100 * w r ∧ (r ∉ S → z r = 0)) ∧
    (∀ i : I, (∑ r ∈ S with tag r = i, z r) = a) ∧
    ∑ r ∈ S, z r = Fintype.card I * a := by
  classical
  let mass := fun i => ∑ r ∈ S with tag r = i, w r
  have pos (i : I) : 0 < mass i := by
    have h : a ≤ 14/100 * mass i := funded i
    linarith
  let z := fun r => if r ∈ S then a / mass (tag r) * w r else 0
  have grp (i : I) : (∑ r ∈ S with tag r = i, z r) = a := by
    trans ∑ r ∈ S with tag r = i, a / mass i * w r
    · apply sum_congr rfl
      intro r hr
      obtain ⟨m,e⟩ := mem_filter.mp hr
      simp [z,m,e]
    rw [← mul_sum]
    exact div_mul_cancel₀ a (pos i).ne'
  refine ⟨z,?_,grp,?_⟩
  · intro r
    by_cases m : r ∈ S
    · have b : a / mass (tag r) ≤ 14/100 := (div_le_iff₀ (pos _)).2 (funded _)
      refine ⟨?_,?_,fun e => (e m).elim⟩
      · simpa only [z, if_pos m] using
          (mul_nonneg (div_nonneg ha.le (pos (tag r)).le) (positive r).le)
      · simpa only [z, if_pos m] using mul_le_mul_of_nonneg_right b (positive r).le
    · simp [z,m, (show 0 ≤ 14/100*w r by nlinarith [positive r])]
  · rw [← sum_fiberwise S tag z]
    simp_rw [grp]
    simp
end

-- Check each proved statement, including its transitive dependencies.
#print axioms monoFill
#print axioms march
#print axioms hold
#print axioms bridge
#print axioms block
#print axioms size
#print axioms covered
#print axioms distance
#print axioms disjointBlocks
#print axioms skipCovered
#print axioms central
#print axioms injWitness
#print axioms incompatible
#print axioms necessary
#print axioms adjacent
#print axioms anchored
#print axioms unrestricted
#print axioms auditBound
#print axioms equalHits
#print axioms fixedBound
#print axioms logTerm
#print axioms KL_nonneg
#print axioms tune
#print axioms decompose
#print axioms visitedBound
#print axioms splitWt
#print axioms cylinders
#print axioms finiteKL
#print axioms telescope
#print axioms normalize
#print axioms greedy
#print axioms testBound
#print axioms simultaneous
#print axioms replay
#print axioms everyWord
#print axioms vectorTune
#print axioms allocate
#print axioms reserve
#print axioms identityKL
#print axioms outputBound
#print axioms unboundedTune
#print axioms realize
#print axioms onCut
#print axioms atMostOne
#print axioms sharpOutput
#print axioms outputFactor
#print axioms grows
#print axioms slack
#print axioms fits
#print axioms nextDemand
#print axioms demandTotal
#print axioms deepest
#print axioms chainProduct
#print axioms compatible
#print axioms legalBound
#print axioms legalSharp
#print axioms truncation
#print axioms widthFloor
#print axioms shortCount
#print axioms halfFactor
#print axioms pack
#print axioms longBudget
#print axioms longSegment
#print axioms hindsight
#print axioms complete
#print axioms suite_mem
#print axioms executable
#print axioms tangent
#print axioms capacityKL
#print axioms boundedRow
#print axioms boundedRealize
#print axioms groupBudget
end Audit
