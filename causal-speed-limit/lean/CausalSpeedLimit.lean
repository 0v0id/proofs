/-
  Anticipation Is Bounded by Reach
  --------------------------------
  Formalisation of the results of the companion paper, in Lean 4, with NO
  dependency on Mathlib: only `Nat`, `Int`, `Bool` and the core `omega` tactic
  are used.

  Build:
      lake build        (from the `lean/` directory)

  Contents:
    §1   Framework: neighbourhood, locality, causal cone, iteration
    §2   Theorem 1 — the causal cone determines the future
    §3   Internal predictors (intrinsic definition, no Turing machine)
    §4   Theorem 2 — information barrier
    §5   Theorem 3 — non-predictability from a sensitivity witness
    §6   Theorem 4 — space-time trade-off: anticipation never exceeds reach
    §7   Rule 110: a Turing-complete automaton that saturates its cone
    §8   Rule 90: saturated although computationally reducible
    §9   The shift: the trade-off bound is attained
    §10  A wider declared neighbourhood leaves the cone unsaturated
    §11  The sequential light cone of a single-tape machine

  Distances are expressed combinatorially, as membership of an iterated
  neighbourhood, rather than through a graph metric; this keeps the development
  free of any order-theoretic infrastructure (suprema, infima) and hence free of
  Mathlib.

  Hypotheses deliberately NOT used anywhere: homogeneity, finiteness of the
  neighbourhood, symmetry of the neighbourhood, computability of the dynamics,
  computability of the predictor, Turing-completeness.
-/

namespace CausalSpeedLimit

/-! ## §1 Framework -/

/-- Iteration. By definition `iter f (n+1) x = iter f n (f x)`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0,     x => x
  | n + 1, x => iter f n (f x)

variable {L S : Type}

-- Throughout, `N p q` reads "q is a neighbour of p", i.e. `q ∈ N(p)`.

/-- Locality: the future value of a cell depends only on its neighbourhood. -/
def IsLocal (N : L → L → Prop) (φ : (L → S) → (L → S)) : Prop :=
  ∀ (x y : L → S) (p : L), (∀ q, N p q → x q = y q) → φ x p = φ y p

/-- Causal cone of a point: `cone N n p q` ⟺ `q ∈ N^(n)(p)`. -/
def cone (N : L → L → Prop) : Nat → L → L → Prop
  | 0,     p, q => q = p
  | n + 1, p, q => ∃ r, cone N n p r ∧ N r q

/-- Causal cone of a region: `coneSet N n A q` ⟺ `q ∈ N^(n)(A)`. -/
def coneSet (N : L → L → Prop) (n : Nat) (A : L → Prop) (q : L) : Prop :=
  ∃ p, A p ∧ cone N n p q

/-- Cone growth. Reflexivity of the neighbourhood is required here only. -/
theorem cone_succ {N : L → L → Prop} (hrefl : ∀ p, N p p)
    (n : Nat) (p q : L) (h : cone N n p q) : cone N (n + 1) p q :=
  show ∃ r, cone N n p r ∧ N r q from ⟨q, h, hrefl q⟩

theorem cone_mono {N : L → L → Prop} (hrefl : ∀ p, N p p) :
    ∀ {n n' : Nat}, n ≤ n' → ∀ p q, cone N n p q → cone N n' p q := by
  intro n n' h
  induction h with
  | refl => intro p q hq; exact hq
  | @step k hk ih => intro p q hq; exact cone_succ hrefl k p q (ih p q hq)

/-- Cones compose: a path of length `a` followed by one of length `b`. -/
theorem cone_trans {N : L → L → Prop} :
    ∀ (b a : Nat) (p r q : L), cone N a p r → cone N b r q → cone N (a + b) p q := by
  intro b
  induction b with
  | zero =>
      intro a p r q h1 h2
      have hqr : q = r := h2
      subst hqr
      exact h1
  | succ b ih =>
      intro a p r q h1 h2
      obtain ⟨s, hs, hsq⟩ := h2
      exact show ∃ t, cone N (a + b) p t ∧ N t q from ⟨s, ih a p r s h1 hs, hsq⟩

theorem coneSet_mono_set {N : L → L → Prop} {A B : L → Prop}
    (hAB : ∀ c, A c → B c) (n : Nat) (q : L) (h : coneSet N n A q) :
    coneSet N n B q := by
  obtain ⟨p, hp, hpq⟩ := h
  exact ⟨p, hAB p hp, hpq⟩

theorem coneSet_trans {N : L → L → Prop} (A : L → Prop) (j m : Nat) (q : L)
    (h : coneSet N m (coneSet N j A) q) : coneSet N (j + m) A q := by
  obtain ⟨c, hc, hcq⟩ := h
  obtain ⟨p, hp, hpc⟩ := hc
  exact ⟨p, hp, cone_trans m j p c q hpc hcq⟩

/-- `Reach N D R j` : every cell of the device lies within `j` steps of the
    target. It is the combinatorial form of ``the device reaches at most `j`
    cells beyond `R`''. -/
def Reach (N : L → L → Prop) (D R : L → Prop) (j : Nat) : Prop :=
  ∀ c, D c → coneSet N j R c

theorem reach_cone {N : L → L → Prop} {D R : L → Prop} {j : Nat}
    (h : Reach N D R j) (m : Nat) (q : L) (hq : coneSet N m D q) :
    coneSet N (j + m) R q :=
  coneSet_trans R j m q (coneSet_mono_set h m q hq)

/-! ## §2 Theorem 1 — causal cone -/

/-- **Theorem 1.** Two configurations agreeing on `N^(n)(p)` have the same value
    at `p` after `n` steps. -/
theorem cone_determines {N : L → L → Prop} {φ : (L → S) → (L → S)}
    (hloc : IsLocal N φ) :
    ∀ (n : Nat) (x y : L → S) (p : L),
      (∀ q, cone N n p q → x q = y q) → iter φ n x p = iter φ n y p := by
  intro n
  induction n with
  | zero =>
      intro x y p h
      exact h p rfl
  | succ n ih =>
      intro x y p h
      show iter φ n (φ x) p = iter φ n (φ y) p
      refine ih (φ x) (φ y) p (fun q hq => hloc x y q (fun r hr => ?_))
      exact h r (show ∃ s, cone N n p s ∧ N s r from ⟨q, hq, hr⟩)

/-- Region version of Theorem 1. -/
theorem coneSet_determines {N : L → L → Prop} {φ : (L → S) → (L → S)}
    (hloc : IsLocal N φ) (n : Nat) (A : L → Prop) (x y : L → S)
    (h : ∀ q, coneSet N n A q → x q = y q) :
    ∀ p, A p → iter φ n x p = iter φ n y p :=
  fun p hp => cone_determines hloc n x y p (fun q hq => h q ⟨p, hp, hq⟩)

/-! ## §3 Internal predictors

A predictor is an *arbitrary* device occupying a region `D` of the system, whose
answer is read at time `m`. No assumption of computability, sequentiality or
structure is made on the readout `dec`: the theorems below therefore also cover
a massively parallel device with an uncomputable readout. -/

structure Predictor (L S : Type) where
  /-- Region occupied by the device. -/
  D : L → Prop
  /-- Time at which the answer is read. -/
  m : Nat
  /-- Readout of the answer from the state of the system. -/
  dec : (L → S) → (L → S)
  /-- The readout consults the region `D` only. -/
  dec_local : ∀ u v, (∀ c, D c → u c = v c) → dec u = dec v

/-- `P` predicts region `R` at horizon `n`: reading `D` at time `m` yields the
    exact state of `R` at time `n`, for every configuration. -/
def Predicts (φ : (L → S) → (L → S)) (P : Predictor L S)
    (R : L → Prop) (n : Nat) : Prop :=
  ∀ (x : L → S) (p : L), R p → P.dec (iter φ P.m x) p = iter φ n x p

/-- An *anticipating* predictor answers strictly before the event.

    This is exactly the condition `k · τ < n`: if the device is a Turing machine
    simulated with time factor `k` and halting after `τ` steps, its answer is
    inscribed in `D` at time `m = k · τ`. -/
def Anticipates (P : Predictor L S) (n : Nat) : Prop := P.m < n

/-! ## §4 Theorem 2 — information barrier -/

/-- **Theorem 2.** A predictor cannot distinguish two configurations agreeing on
    `N^(m)(D)`; their futures on `R` at horizon `n` are therefore equal. -/
theorem barrier {N : L → L → Prop} {φ : (L → S) → (L → S)}
    (hloc : IsLocal N φ) (P : Predictor L S) (R : L → Prop) (n : Nat)
    (hP : Predicts φ P R n) (x y : L → S)
    (hagree : ∀ q, coneSet N P.m P.D q → x q = y q) :
    ∀ p, R p → iter φ n x p = iter φ n y p := by
  intro p hp
  have h1 : ∀ c, P.D c → iter φ P.m x c = iter φ P.m y c :=
    fun c hc => cone_determines hloc P.m x y c (fun q hq => hagree q ⟨c, hc, hq⟩)
  have h2 : P.dec (iter φ P.m x) = P.dec (iter φ P.m y) := P.dec_local _ _ h1
  have e1 : P.dec (iter φ P.m x) p = iter φ n x p := hP x p hp
  have e2 : P.dec (iter φ P.m y) p = iter φ n y p := hP y p hp
  rw [← e1, ← e2, h2]

/-! ## §5 Theorem 3 — non-predictability -/

/-- **Theorem 3.** If two configurations are indistinguishable to the device at
    time `m` yet have different futures on `R`, then no predictor of the form
    `(D, m, ·)` works. -/
theorem no_predictor {N : L → L → Prop} {φ : (L → S) → (L → S)}
    (hloc : IsLocal N φ) (P : Predictor L S) (R : L → Prop) (n : Nat)
    (x y : L → S) (hagree : ∀ q, coneSet N P.m P.D q → x q = y q)
    (p : L) (hp : R p) (hne : iter φ n x p ≠ iter φ n y p) :
    ¬ Predicts φ P R n :=
  fun hP => hne (barrier hloc P R n hP x y hagree p hp)

/-- **Theorem 3'** (usable form). A *sensitivity witness* is a pair of
    configurations differing at the single cell `s` whose futures on the target
    differ. If `s` is out of the device's reach (`s ∉ N^(m)(D)`), prediction is
    impossible. -/
theorem no_predictor_of_witness {N : L → L → Prop} {φ : (L → S) → (L → S)}
    (hloc : IsLocal N φ) (P : Predictor L S) (R : L → Prop) (n : Nat)
    (x y : L → S) (s : L)
    (hdiff : ∀ q, q ≠ s → x q = y q)
    (hout : ¬ coneSet N P.m P.D s)
    (p : L) (hp : R p) (hne : iter φ n x p ≠ iter φ n y p) :
    ¬ Predicts φ P R n := by
  refine no_predictor hloc P R n x y (fun q hq => ?_) p hp hne
  by_cases hqs : q = s
  · subst hqs
    exact absurd hq hout
  · exact hdiff q hqs

/-! ## §6 Theorem 4 — the space-time trade-off

The metric statement `m ≥ ρ(R,n) − j` of the paper is rendered here
combinatorially. ``The sensitive cell `s` lies further than `k` from the
target'' becomes `¬ coneSet N k R s`, and ``the device reaches at most `j`
beyond the target'' becomes `Reach N P.D R j`. -/

/-- **Theorem 4.** A device of reach `j` answering at time `m` cannot be
    sensitive to a cell lying outside `N^(j+m)(R)`. -/
theorem tradeoff {N : L → L → Prop} {φ : (L → S) → (L → S)}
    (hloc : IsLocal N φ) (P : Predictor L S) (R : L → Prop) (n j : Nat)
    (hreach : Reach N P.D R j)
    (x y : L → S) (s : L)
    (hdiff : ∀ q, q ≠ s → x q = y q)
    (hout : ¬ coneSet N (j + P.m) R s)
    (p : L) (hp : R p) (hne : iter φ n x p ≠ iter φ n y p) :
    ¬ Predicts φ P R n :=
  no_predictor_of_witness hloc P R n x y s hdiff
    (fun hc => hout (reach_cone hreach P.m s hc)) p hp hne

/-- **Theorem 4, anticipation form.** If the system is saturated at `(R,n)` ---
    that is, some sensitive cell lies outside every cone `N^(k)(R)` with
    `k < n` --- then `n ≤ j + m`: the anticipation `n − m` never exceeds the
    reach `j`. -/
theorem anticipation_le_reach {N : L → L → Prop} {φ : (L → S) → (L → S)}
    (hloc : IsLocal N φ) (P : Predictor L S) (R : L → Prop) (n j : Nat)
    (hP : Predicts φ P R n) (hreach : Reach N P.D R j)
    (x y : L → S) (s : L)
    (hdiff : ∀ q, q ≠ s → x q = y q)
    (hsat : ∀ k, k < n → ¬ coneSet N k R s)
    (p : L) (hp : R p) (hne : iter φ n x p ≠ iter φ n y p) :
    n ≤ j + P.m := by
  by_cases hle : n ≤ j + P.m
  · exact hle
  · have hk : j + P.m < n := by omega
    exact absurd hP
      (tradeoff hloc P R n j hreach x y s hdiff (hsat (j + P.m) hk) p hp hne)

/-- A device contained in its own target has reach `0`, hence no anticipation. -/
theorem no_anticipation_of_contained {N : L → L → Prop} {φ : (L → S) → (L → S)}
    (hloc : IsLocal N φ) (P : Predictor L S) (R : L → Prop) (n : Nat)
    (hP : Predicts φ P R n) (hD : ∀ c, P.D c → R c)
    (x y : L → S) (s : L)
    (hdiff : ∀ q, q ≠ s → x q = y q)
    (hsat : ∀ k, k < n → ¬ coneSet N k R s)
    (p : L) (hp : R p) (hne : iter φ n x p ≠ iter φ n y p) :
    n ≤ P.m := by
  have hreach : Reach N P.D R 0 := fun c hc => ⟨c, hD c hc, rfl⟩
  have := anticipation_le_reach hloc P R n 0 hP hreach x y s hdiff hsat p hp hne
  omega

/-! ## §7 Rule 110

Rule 110 is Turing-complete (Cook 2004): an imported fact, not formalised here.
We show that its cone is *saturated*, so no device contained in the target can
anticipate, however parallel and however uncomputable its readout.

Cells are the integers. We write `Int` rather than an abbreviation for it,
because `omega` matches the arithmetic operations syntactically on `Int` and
does not see through a type abbreviation. -/

/-- Radius-1 neighbourhood on `ℤ`. -/
def N110 (p q : Int) : Prop := q = p - 1 ∨ q = p ∨ q = p + 1

theorem N110_refl (p : Int) : N110 p p := Or.inr (Or.inl rfl)

/-- Local table of Rule 110 (Wolfram numbering). -/
def psi110 : Bool → Bool → Bool → Bool
  | true,  true,  true  => false
  | true,  true,  false => true
  | true,  false, true  => true
  | true,  false, false => false
  | false, true,  true  => true
  | false, true,  false => true
  | false, false, true  => true
  | false, false, false => false

def phi110 (x : Int → Bool) : Int → Bool :=
  fun p => psi110 (x (p - 1)) (x p) (x (p + 1))

theorem phi110_local : IsLocal N110 phi110 := by
  intro x y p h
  show psi110 (x (p - 1)) (x p) (x (p + 1))
     = psi110 (y (p - 1)) (y p) (y (p + 1))
  rw [h (p - 1) (Or.inl rfl), h p (Or.inr (Or.inl rfl)),
      h (p + 1) (Or.inr (Or.inr rfl))]

/-- A radius-1 cone does not extend more than one cell to the right per step. -/
theorem cone110_right :
    ∀ (n : Nat) (p q : Int), cone N110 n p q → q ≤ p + (n : Int) := by
  intro n
  induction n with
  | zero =>
      intro p q h
      have hq : q = p := h
      omega
  | succ n ih =>
      intro p q h
      obtain ⟨r, hr, hrq⟩ := h
      have h1 : r ≤ p + (n : Int) := ih p r hr
      rcases hrq with e | e | e <;> omega

/-- The same to the left. -/
theorem cone110_left :
    ∀ (n : Nat) (p q : Int), cone N110 n p q → p - (n : Int) ≤ q := by
  intro n
  induction n with
  | zero =>
      intro p q h
      have hq : q = p := h
      omega
  | succ n ih =>
      intro p q h
      obtain ⟨r, hr, hrq⟩ := h
      have h1 : p - (n : Int) ≤ r := ih p r hr
      rcases hrq with e | e | e <;> omega

/-! ### The left-front lemma, for any rule that is quiescent and signals left

Both Rule 110 and Rule 90 satisfy the two conditions below, so the lemma is
proved once for an abstract `φ` and instantiated twice. -/

/-- `LeftFront x l`: cell `l` is on and everything strictly to its left is off. -/
def LeftFront (x : Int → Bool) (l : Int) : Prop :=
  x l = true ∧ ∀ q, q < l → x q = false

theorem LeftFront_congr {x : Int → Bool} {a b : Int}
    (h : a = b) (hx : LeftFront x a) : LeftFront x b := by
  subst h; exact hx

/-- The left front advances by exactly one cell per step. -/
theorem front_step_of {φ : (Int → Bool) → (Int → Bool)}
    (hzero : ∀ (x : Int → Bool) (p : Int),
      x (p - 1) = false → x p = false → x (p + 1) = false → φ x p = false)
    (hone : ∀ (x : Int → Bool) (p : Int),
      x (p - 1) = false → x p = false → x (p + 1) = true → φ x p = true)
    (x : Int → Bool) (l : Int) (h : LeftFront x l) :
    LeftFront (φ x) (l - 1) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · refine hone x (l - 1) (h2 (l - 1 - 1) (by omega)) (h2 (l - 1) (by omega)) ?_
    have e : l - 1 + 1 = l := by omega
    rw [e]
    exact h1
  · intro q hq
    exact hzero x q (h2 (q - 1) (by omega)) (h2 q (by omega))
      (h2 (q + 1) (by omega))

theorem front_iter_of {φ : (Int → Bool) → (Int → Bool)}
    (hstep : ∀ (x : Int → Bool) (l : Int), LeftFront x l → LeftFront (φ x) (l - 1)) :
    ∀ (n : Nat) (x : Int → Bool) (l : Int),
      LeftFront x l → LeftFront (iter φ n x) (l - (n : Int)) := by
  intro n
  induction n with
  | zero =>
      intro x l h
      show LeftFront x (l - ((0 : Nat) : Int))
      exact LeftFront_congr (by omega) h
  | succ n ih =>
      intro x l h
      have hs := ih (φ x) (l - 1) (hstep x l h)
      show LeftFront (iter φ n (φ x)) (l - ((n + 1 : Nat) : Int))
      exact LeftFront_congr (by omega) hs

/-! ### Witness configurations -/

def zeroCfg : Int → Bool := fun _ => false

/-- The configuration that is on exactly at `s`. -/
def spike (s : Int) : Int → Bool := fun q => decide (q = s)

theorem spike_front (s : Int) : LeftFront (spike s) s := by
  constructor
  · show decide (s = s) = true
    exact decide_eq_true rfl
  · intro q hq
    show decide (q = s) = false
    exact decide_eq_false (by omega)

theorem spike_diff (s : Int) : ∀ q, q ≠ s → spike s q = zeroCfg q := by
  intro q hq
  show decide (q = s) = false
  exact decide_eq_false hq

/-- Generic saturation statement: if `φ` is quiescent and signals left, then
    perturbing the single cell `p + n` changes the value at `p` after `n`
    steps. -/
theorem saturates_of {φ : (Int → Bool) → (Int → Bool)}
    (hzero : ∀ (x : Int → Bool) (p : Int),
      x (p - 1) = false → x p = false → x (p + 1) = false → φ x p = false)
    (hone : ∀ (x : Int → Bool) (p : Int),
      x (p - 1) = false → x p = false → x (p + 1) = true → φ x p = true)
    (n : Nat) (p : Int) :
    iter φ n (spike (p + (n : Int))) p = true ∧ iter φ n zeroCfg p = false := by
  have hstep := front_step_of hzero hone
  constructor
  · have h := front_iter_of hstep n (spike (p + (n : Int))) (p + (n : Int))
               (spike_front (p + (n : Int)))
    exact (LeftFront_congr (by omega) h).1
  · have hz : ∀ (k : Nat), iter φ k zeroCfg = zeroCfg := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
          have hfix : φ zeroCfg = zeroCfg := by
            funext q
            exact hzero zeroCfg q rfl rfl rfl
          show iter φ k (φ zeroCfg) = zeroCfg
          rw [hfix]
          exact ihk
    rw [hz n]
    rfl

/-! ### Rule 110 instantiated -/

theorem phi110_zero (x : Int → Bool) (p : Int)
    (h1 : x (p - 1) = false) (h2 : x p = false) (h3 : x (p + 1) = false) :
    phi110 x p = false := by
  show psi110 (x (p - 1)) (x p) (x (p + 1)) = false
  rw [h1, h2, h3]
  rfl

theorem phi110_one (x : Int → Bool) (p : Int)
    (h1 : x (p - 1) = false) (h2 : x p = false) (h3 : x (p + 1) = true) :
    phi110 x p = true := by
  show psi110 (x (p - 1)) (x p) (x (p + 1)) = true
  rw [h1, h2, h3]
  rfl

/-- **Sensitivity witness at distance exactly `n` for Rule 110.** -/
theorem rule110_witness (n : Nat) (p : Int) :
    iter phi110 n (spike (p + (n : Int))) p = true
    ∧ iter phi110 n zeroCfg p = false :=
  saturates_of phi110_zero phi110_one n p

/-- Saturation, geometric half: the witness cell `p + n` lies outside every
    cone `N^(k)({p})` with `k < n`. This depends on the neighbourhood only, not
    on the rule, so it serves Rule 90 as well. -/
theorem spike_outside_cone (n : Nat) (p : Int) :
    ∀ k, k < n → ¬ coneSet N110 k (fun q => q = p) (p + (n : Int)) := by
  intro k hk hc
  obtain ⟨c, hc1, hc2⟩ := hc
  have hcp : c = p := hc1
  rw [hcp] at hc2
  have := cone110_right k p (p + (n : Int)) hc2
  omega

/-- **Theorem (no anticipation in Rule 110).** Any device whose compute region
    is contained in the target cell `p` must answer at time `m ≥ n`. -/
theorem rule110_no_anticipation
    (P : Predictor Int Bool) (p : Int) (n : Nat)
    (hP : Predicts phi110 P (fun q => q = p) n)
    (hD : ∀ c, P.D c → c = p) :
    n ≤ P.m := by
  obtain ⟨htrue, hfalse⟩ := rule110_witness n p
  refine no_anticipation_of_contained phi110_local P (fun q => q = p) n hP hD
    (spike (p + (n : Int))) zeroCfg (p + (n : Int)) (spike_diff _)
    (spike_outside_cone n p) p rfl ?_
  rw [htrue, hfalse]
  exact fun hc => Bool.noConfusion hc

/-- **Corollary (space-time trade-off for Rule 110).** A device of reach `j`
    predicting cell `p` at horizon `n` must answer at a time `m` with
    `n ≤ j + m`: anticipation never exceeds reach. -/
theorem rule110_reach_bound
    (P : Predictor Int Bool) (p : Int) (n j : Nat)
    (hP : Predicts phi110 P (fun q => q = p) n)
    (hreach : Reach N110 P.D (fun q => q = p) j) :
    n ≤ j + P.m := by
  obtain ⟨htrue, hfalse⟩ := rule110_witness n p
  refine anticipation_le_reach phi110_local P (fun q => q = p) n j hP hreach
    (spike (p + (n : Int))) zeroCfg (p + (n : Int)) (spike_diff _)
    (spike_outside_cone n p) p rfl ?_
  rw [htrue, hfalse]
  exact fun hc => Bool.noConfusion hc

/-! ## §8 Rule 90

Rule 90 is linear: the value of a cell after `n` steps is the exclusive-or of
the cells whose binomial coefficient is odd, so when `n` is a power of two only
two cells matter and the future is computable in `O(log n)` arithmetic. That
computational shortcut is not formalised here (it is verified exhaustively in
the companion scripts). What matters for the separation is that Rule 90 is
nevertheless saturated, which is proved below: being cheap to compute buys no
anticipation at all. -/

def psi90 : Bool → Bool → Bool → Bool
  | true,  _, true  => false
  | true,  _, false => true
  | false, _, true  => true
  | false, _, false => false

def phi90 (x : Int → Bool) : Int → Bool :=
  fun p => psi90 (x (p - 1)) (x p) (x (p + 1))

theorem phi90_local : IsLocal N110 phi90 := by
  intro x y p h
  show psi90 (x (p - 1)) (x p) (x (p + 1))
     = psi90 (y (p - 1)) (y p) (y (p + 1))
  rw [h (p - 1) (Or.inl rfl), h p (Or.inr (Or.inl rfl)),
      h (p + 1) (Or.inr (Or.inr rfl))]

theorem phi90_zero (x : Int → Bool) (p : Int)
    (h1 : x (p - 1) = false) (h2 : x p = false) (h3 : x (p + 1) = false) :
    phi90 x p = false := by
  show psi90 (x (p - 1)) (x p) (x (p + 1)) = false
  rw [h1, h2, h3]
  rfl

theorem phi90_one (x : Int → Bool) (p : Int)
    (h1 : x (p - 1) = false) (h2 : x p = false) (h3 : x (p + 1) = true) :
    phi90 x p = true := by
  show psi90 (x (p - 1)) (x p) (x (p + 1)) = true
  rw [h1, h2, h3]
  rfl

theorem rule90_witness (n : Nat) (p : Int) :
    iter phi90 n (spike (p + (n : Int))) p = true
    ∧ iter phi90 n zeroCfg p = false :=
  saturates_of phi90_zero phi90_one n p

/-- **Rule 90 admits no anticipation**, despite being computationally
    reducible. -/
theorem rule90_no_anticipation
    (P : Predictor Int Bool) (p : Int) (n : Nat)
    (hP : Predicts phi90 P (fun q => q = p) n)
    (hD : ∀ c, P.D c → c = p) :
    n ≤ P.m := by
  obtain ⟨htrue, hfalse⟩ := rule90_witness n p
  refine no_anticipation_of_contained phi90_local P (fun q => q = p) n hP hD
    (spike (p + (n : Int))) zeroCfg (p + (n : Int)) (spike_diff _)
    (spike_outside_cone n p) p rfl ?_
  rw [htrue, hfalse]
  exact fun hc => Bool.noConfusion hc

/-! ## §9 The shift: the trade-off bound is attained

The shift `φ(x)(p) = x(p+1)` is saturated, and a device sitting `j` cells to the
right of the target predicts it with anticipation exactly `j`. So `n ≤ j + m` of
§6 is an equality here, and no better bound is possible in general. -/

def shift (x : Int → Bool) : Int → Bool := fun p => x (p + 1)

theorem shift_local : IsLocal N110 shift := by
  intro x y p h
  show x (p + 1) = y (p + 1)
  exact h (p + 1) (Or.inr (Or.inr rfl))

theorem iter_shift :
    ∀ (n : Nat) (x : Int → Bool) (p : Int),
      iter shift n x p = x (p + (n : Int)) := by
  intro n
  induction n with
  | zero =>
      intro x p
      show x p = x (p + ((0 : Nat) : Int))
      have e : p + ((0 : Nat) : Int) = p := by omega
      rw [e]
  | succ n ih =>
      intro x p
      have e : p + (n : Int) + 1 = p + ((n + 1 : Nat) : Int) := by omega
      calc iter shift n (shift x) p
          = (shift x) (p + (n : Int)) := ih (shift x) p
        _ = x (p + (n : Int) + 1) := rfl
        _ = x (p + ((n + 1 : Nat) : Int)) := by rw [e]

/-- The cone of radius 1 reaches `p + j` in `j` steps. -/
theorem cone110_plus : ∀ (j : Nat) (p : Int), cone N110 j p (p + (j : Int)) := by
  intro j
  induction j with
  | zero =>
      intro p
      show p + ((0 : Nat) : Int) = p
      omega
  | succ j ih =>
      intro p
      have e : p + ((j + 1 : Nat) : Int) = (p + (j : Int)) + 1 := by omega
      refine show ∃ r, cone N110 j p r ∧ N110 r (p + ((j + 1 : Nat) : Int)) from
        ⟨p + (j : Int), ih p, ?_⟩
      rw [e]
      exact Or.inr (Or.inr rfl)

/-- The device: a single cell `j` sites to the right of the target, read at
    time `t`, whose readout simply copies that cell. -/
def shiftPredictor (p : Int) (j t : Nat) : Predictor Int Bool where
  D := fun c => c = p + (j : Int)
  m := t
  dec := fun u => fun _ => u (p + (j : Int))
  dec_local := by
    intro u v h
    funext q
    show u (p + (j : Int)) = v (p + (j : Int))
    exact h (p + (j : Int)) rfl

theorem shiftPredictor_predicts (p : Int) (j t : Nat) :
    Predicts shift (shiftPredictor p j t) (fun q => q = p) (j + t) := by
  intro x q hq
  have hqp : q = p := hq
  rw [hqp]
  show iter shift t x (p + (j : Int)) = iter shift (j + t) x p
  rw [iter_shift t x (p + (j : Int)), iter_shift (j + t) x p]
  have e : p + (j : Int) + (t : Int) = p + ((j + t : Nat) : Int) := by omega
  rw [e]

theorem shiftPredictor_reach (p : Int) (j t : Nat) :
    Reach N110 (shiftPredictor p j t).D (fun q => q = p) j := by
  intro c hc
  have hcp : c = p + (j : Int) := hc
  subst hcp
  exact ⟨p, rfl, cone110_plus j p⟩

/-- **Proposition (the bound is attained).** For the shift, a device of reach
    `j` answering at time `t` predicts the target at horizon `j + t`. Together
    with `anticipation_le_reach` this makes `n ≤ j + m` an equality, so no
    sharper bound holds in general. -/
theorem shift_attains (p : Int) (j t : Nat) :
    Predicts shift (shiftPredictor p j t) (fun q => q = p) (j + t)
    ∧ Reach N110 (shiftPredictor p j t).D (fun q => q = p) j
    ∧ (shiftPredictor p j t).m = t :=
  ⟨shiftPredictor_predicts p j t, shiftPredictor_reach p j t, rfl⟩

/-! ## §10 A wider declared neighbourhood leaves the cone unsaturated

Locality is a statement about a *declared* neighbourhood, and a local rule is
free to ignore some of its arguments. Declaring radius 3 for Rule 110 therefore
changes neither the dynamics nor its computational power, yet the declared cone
now reaches `3n` while influence still travels only `n`. Turing-completeness
cannot imply saturation. -/

def N110_3 (p q : Int) : Prop :=
  q = p - 3 ∨ q = p - 2 ∨ q = p - 1 ∨ q = p ∨ q = p + 1 ∨ q = p + 2 ∨ q = p + 3

/-- The very same dynamics is local for the wider neighbourhood. -/
theorem phi110_local_wide : IsLocal N110_3 phi110 := by
  intro x y p h
  show psi110 (x (p - 1)) (x p) (x (p + 1))
     = psi110 (y (p - 1)) (y p) (y (p + 1))
  rw [h (p - 1) (Or.inr (Or.inr (Or.inl rfl))),
      h p (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      h (p + 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]

/-- The declared cone reaches distance `3n` in `n` steps. -/
theorem cone110_3_reach :
    ∀ (n : Nat) (p : Int), cone N110_3 n p (p + 3 * (n : Int)) := by
  intro n
  induction n with
  | zero =>
      intro p
      show p + 3 * ((0 : Nat) : Int) = p
      omega
  | succ n ih =>
      intro p
      have e : p + 3 * ((n + 1 : Nat) : Int) = (p + 3 * (n : Int)) + 3 := by omega
      refine show ∃ r, cone N110_3 n p r ∧ N110_3 r (p + 3 * ((n + 1 : Nat) : Int))
        from ⟨p + 3 * (n : Int), ih p, ?_⟩
      rw [e]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

/-- Influence nevertheless stays within distance `n`: only the cells of
    `[p-n, p+n]` can affect `p` after `n` steps. -/
theorem phi110_influence_bounded (n : Nat) (p : Int) (x y : Int → Bool)
    (h : ∀ q, p - (n : Int) ≤ q → q ≤ p + (n : Int) → x q = y q) :
    iter phi110 n x p = iter phi110 n y p :=
  cone_determines phi110_local n x y p
    (fun q hq => h q (cone110_left n p q hq) (cone110_right n p q hq))

/-! ## §11 The sequential light cone of a single-tape machine

A single-tape machine whose head moves by at most one cell per step has a light
cone of its own. It cannot react to a change at tape position `s` until its head
has travelled there, so a perturbation at distance `d` costs at least `d` steps.
This is the sequential counterpart of §6, and it is what the Turing-machine
model genuinely contributes. The cardinality bound of the paper (the head must
visit every sensitive cell, hence `τ ≥ |S| − 1`) follows from
`head_must_visit` by counting; the counting step is left to the prose. -/

section Sequential

variable {Q Γ : Type}

structure Machine (Q Γ : Type) where
  /-- New state, symbol written, head displacement. -/
  trans : Q → Γ → Q × Γ × Int

structure Conf (Q Γ : Type) where
  state : Q
  tape : Int → Γ
  head : Int

def stepM (M : Machine Q Γ) (c : Conf Q Γ) : Conf Q Γ :=
  { state := (M.trans c.state (c.tape c.head)).1,
    tape := fun i =>
      if i = c.head then (M.trans c.state (c.tape c.head)).2.1 else c.tape i,
    head := c.head + (M.trans c.state (c.tape c.head)).2.2 }

def runM (M : Machine Q Γ) (c : Conf Q Γ) (t : Nat) : Conf Q Γ :=
  iter (stepM M) t c

/-- Heads move by at most one cell per step. -/
def Moves1 (M : Machine Q Γ) : Prop :=
  ∀ q g, -1 ≤ (M.trans q g).2.2 ∧ (M.trans q g).2.2 ≤ 1

/-- If the head never visits `s`, the run is blind to the tape content at `s`. -/
theorem run_agrees (M : Machine Q Γ) (s : Int) :
    ∀ (t : Nat) (c c' : Conf Q Γ),
      c.state = c'.state → c.head = c'.head →
      (∀ i, i ≠ s → c.tape i = c'.tape i) →
      (∀ k, k < t → (runM M c k).head ≠ s) →
      (runM M c t).state = (runM M c' t).state
      ∧ (runM M c t).head = (runM M c' t).head
      ∧ (∀ i, i ≠ s → (runM M c t).tape i = (runM M c' t).tape i) := by
  intro t
  induction t with
  | zero =>
      intro c c' hs hh ht _
      exact ⟨hs, hh, ht⟩
  | succ t ih =>
      intro c c' hs hh ht hvis
      have hhead : c.head ≠ s := hvis 0 (Nat.zero_lt_succ t)
      have hread : c.tape c.head = c'.tape c'.head := by
        rw [← hh]
        exact ht c.head hhead
      have hst : (stepM M c).state = (stepM M c').state := by
        show (M.trans c.state (c.tape c.head)).1
           = (M.trans c'.state (c'.tape c'.head)).1
        rw [hs, hread]
      have hhd : (stepM M c).head = (stepM M c').head := by
        show c.head + (M.trans c.state (c.tape c.head)).2.2
           = c'.head + (M.trans c'.state (c'.tape c'.head)).2.2
        rw [hs, hread, hh]
      have htp : ∀ i, i ≠ s → (stepM M c).tape i = (stepM M c').tape i := by
        intro i hi
        show (if i = c.head then (M.trans c.state (c.tape c.head)).2.1
              else c.tape i)
           = (if i = c'.head then (M.trans c'.state (c'.tape c'.head)).2.1
              else c'.tape i)
        rw [hs, hread, hh]
        by_cases hic : i = c'.head
        · rw [if_pos hic]
          rw [if_pos hic]
        · rw [if_neg hic]
          rw [if_neg hic]
          exact ht i hi
      have hvis' : ∀ k, k < t → (runM M (stepM M c) k).head ≠ s := by
        intro k hk
        exact hvis (k + 1) (Nat.succ_lt_succ hk)
      exact ih (stepM M c) (stepM M c') hst hhd htp hvis'

/-- If the outputs differ at a position other than `s`, the head visited `s`. -/
theorem head_must_visit (M : Machine Q Γ) (s o : Int) (hos : o ≠ s) (T : Nat)
    (c c' : Conf Q Γ)
    (hst : c.state = c'.state) (hhd : c.head = c'.head)
    (htp : ∀ i, i ≠ s → c.tape i = c'.tape i)
    (hdiff : (runM M c T).tape o ≠ (runM M c' T).tape o) :
    ∃ k, k < T ∧ (runM M c k).head = s := by
  by_cases hex : ∃ k, k < T ∧ (runM M c k).head = s
  · exact hex
  · have hvis : ∀ k, k < T → (runM M c k).head ≠ s := by
      intro k hk hEq
      exact hex ⟨k, hk, hEq⟩
    exact absurd ((run_agrees M s T c c' hst hhd htp hvis).2.2 o hos) hdiff

/-- The head's own light cone: after `t` steps it has moved at most `t` cells. -/
theorem head_dist (M : Machine Q Γ) (hM : Moves1 M) :
    ∀ (t : Nat) (c : Conf Q Γ),
      (runM M c t).head - c.head ≤ (t : Int)
      ∧ c.head - (runM M c t).head ≤ (t : Int) := by
  intro t
  induction t with
  | zero =>
      intro c
      show c.head - c.head ≤ ((0 : Nat) : Int)
        ∧ c.head - c.head ≤ ((0 : Nat) : Int)
      omega
  | succ t ih =>
      intro c
      have h1 := ih (stepM M c)
      have h2 := hM c.state (c.tape c.head)
      have e : (stepM M c).head = c.head + (M.trans c.state (c.tape c.head)).2.2 :=
        rfl
      show (runM M (stepM M c) t).head - c.head ≤ ((t + 1 : Nat) : Int)
        ∧ c.head - (runM M (stepM M c) t).head ≤ ((t + 1 : Nat) : Int)
      omega

/-- **Theorem (sequential light cone).** A single-tape machine cannot react to a
    change at tape position `s` in fewer than `|s − head|` steps. -/
theorem seq_distance (M : Machine Q Γ) (hM : Moves1 M) (s o : Int) (hos : o ≠ s)
    (T : Nat) (c c' : Conf Q Γ)
    (hst : c.state = c'.state) (hhd : c.head = c'.head)
    (htp : ∀ i, i ≠ s → c.tape i = c'.tape i)
    (hdiff : (runM M c T).tape o ≠ (runM M c' T).tape o) :
    s - c.head ≤ (T : Int) ∧ c.head - s ≤ (T : Int) := by
  obtain ⟨k, hk, hks⟩ := head_must_visit M s o hos T c c' hst hhd htp hdiff
  have h := head_dist M hM k c
  rw [hks] at h
  omega

end Sequential

/-! ## Axiom audit

Uncomment to confirm that nothing depends on `sorryAx`. The expected output
lists only `propext`, `Classical.choice` and `Quot.sound`. -/

-- #print axioms barrier
-- #print axioms anticipation_le_reach
-- #print axioms rule110_no_anticipation
-- #print axioms rule90_no_anticipation
-- #print axioms shift_attains
-- #print axioms seq_distance

end CausalSpeedLimit
