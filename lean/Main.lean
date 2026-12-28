/- SPDX-License-Identifier: MIT
   Copyright (c) 2026 dIHlHIb -/
import Std

namespace Words
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

abbrev Word := List Nat
abbrev Row := Word → Int

-- Letter 2*i or 2*i+1 denotes the negative or positive unit at position i.
def words (q : Nat) : Nat → List Word
  | 0 => [[]]
  | d+1 => (List.range q).flatMap fun a => (words q d).map (a :: ·)

theorem word_spec (x : Word) (q d : Nat) :
    x ∈ words q d ↔ x.length = d ∧ ∀ a ∈ x, a < q := by
  induction d generalizing x with
  | zero => simp [words]; intro h; simp [h]
  | succ d ih =>
    cases x with
    | nil => simp [words]
    | cons a x =>
      simp [words, ih, and_comm, and_assoc, and_left_comm]

def sum {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum
private theorem sum_nil {α : Type} (f : α → Nat) : sum [] f = 0 := rfl
private theorem sum_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sum (x::xs) f = f x + sum xs f := by simp [sum]
private theorem add_sum (as bs : List Nat) : (as ++ bs).sum = as.sum + bs.sum := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih, Nat.add_assoc]
private theorem sum_flat {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    sum (xs.flatMap g) f = sum xs (fun x => sum (g x) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold sum at *
    rw [List.flatMap_cons, List.map_append, add_sum, ih, List.map_cons, List.sum_cons]
private theorem sum_const {α : Type} (xs : List α) (n : Nat) :
    sum xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih => simp [sum_cons, ih, Nat.succ_mul, Nat.add_comm]
private theorem sum_mul {α : Type} (xs : List α) (f : α → Nat) (n : Nat) :
    sum xs (fun x => f x * n) = sum xs f * n := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih => rw [sum_cons, sum_cons, ih, Nat.add_mul]
private theorem mul_sum {α : Type} (xs : List α) (f : α → Nat) (n : Nat) :
    sum xs (fun x => n * f x) = n * sum xs f := by
  simp only [Nat.mul_comm n, sum_mul]
private theorem sum_mono {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : sum xs f ≤ sum xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [sum_cons, sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem word_count (q d : Nat) : (words q d).length = q^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [words, List.length_flatMap]
    simp only [List.length_map, ih]
    exact (sum_const (List.range q) (q^d)).trans (by simp [Nat.pow_succ, Nat.mul_comm])

-- Hamming distance and the exact squared distance of signed blocks,
-- in units of the square of the common nonzero amplitude.
def changes : Word → Word → Nat
  | a::x, b::y => (if a = b then 0 else 1) + changes x y
  | _, _ => 0

def square : Word → Word → Nat
  | a::x, b::y => (if a = b then 0 else if a/2 = b/2 then 4 else 2) + square x y
  | _, _ => 0

theorem separation (x y : Word) : 2 * changes x y ≤ square x y := by
  induction x generalizing y with
  | nil => simp [changes, square]
  | cons a x ih =>
    cases y with
    | nil => simp [changes, square]
    | cons b y =>
      have := ih y
      rw [changes, square]
      split <;> simp <;> try split <;> omega
      omega

-- Unnormalized product mass. Denominator per block is 4*(q-1).
def mass (q : Nat) : Word → Word → Nat
  | a::x, b::y => (if a = b then 3*(q-1) else 1) * mass q x y
  | _, _ => 1

private theorem letterSum (a w n : Nat) :
    sum (List.range n) (fun b => if a = b then w else 1) =
      if a < n then n-1+w else n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [List.range_succ]
    unfold sum at *
    rw [List.map_append, add_sum, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split <;> split <;> split <;> omega

theorem mass_sum (q d : Nat) (x : Word) (hx : x ∈ words q d) :
    sum (words q d) (mass q x) = (4*(q-1))^d := by
  induction d generalizing x with
  | zero => simp [words] at hx; simp [hx,words,sum,mass]
  | succ d ih =>
    cases x with
    | nil => simp [words] at hx
    | cons a x =>
      have h := (word_spec _ _ _).mp hx
      have ha := h.2 a (by simp)
      have hx' : x ∈ words q d :=
        (word_spec _ _ _).mpr ⟨by simpa using h.1,fun b hb => h.2 b (by simp [hb])⟩
      rw [words, sum_flat]
      have term (b : Nat) :
          sum ((words q d).map (b :: ·)) (mass q (a::x)) =
            (if a = b then 3*(q-1) else 1) * (4*(q-1))^d := by
        rw [← ih x hx', ← mul_sum]
        simp [sum,List.map_map,Function.comp_def,mass]
      simp only [term, sum_mul, letterSum, if_pos ha]
      rw [Nat.pow_succ, Nat.mul_comm ((4*(q-1))^d)]
      congr 1
      omega

private theorem mass_formula (q : Nat) (x y : Word) (h : x.length = y.length) :
    mass q x y = (3*(q-1))^(x.length - changes x y) ∧ changes x y ≤ x.length := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [mass,changes]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      obtain ⟨e,l⟩ := ih y (by simpa using h)
      rw [mass, changes, e, List.length_cons]
      by_cases he : a = b
      · simp only [he, if_true, Nat.zero_add]
        rw [show x.length+1-changes x y = (x.length-changes x y)+1 by omega,
          Nat.pow_succ, Nat.mul_comm]
        exact ⟨rfl,by omega⟩
      · simp only [if_neg he, Nat.one_mul]
        rw [show x.length+1-(1+changes x y) = x.length-changes x y by omega]
        exact ⟨rfl,by omega⟩

-- This is the per-coordinate constant after taking the twentieth power.
theorem letter_bound (q : Nat) (hq : q = 2 ∨ 4 ≤ q) :
    (4*(q-1))^20 ≤ (q^18) * (3*(q-1))^15 := by
  rcases hq with rfl | hq
  · decide
  have h : 4^20 ≤ q^13 * 3^15 := Nat.le_trans (by decide : 4^20 ≤ 4^13 * 3^15)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 13))
  rw [Nat.mul_pow, Nat.mul_pow, show 20 = 5 + 15 from rfl] 
  calc
    _ = 4^20 * (q-1)^5 * (q-1)^15 := by rw [Nat.mul_assoc, ← Nat.pow_add]
    _ ≤ (q^13 * 3^15) * q^5 * (q-1)^15 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.sub_le q 1) 5))
    _ = _ := by rw [show q^18 = q^13 * q^5 from Nat.pow_add q 13 5]; ac_rfl


private theorem filter_le (xs : List Word) (p : Word → Bool) (f : Word → Nat) :
    sum (xs.filter p) f ≤ sum xs f := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filter_cons, sum_cons]
    split
    · rw [sum_cons]; omega
    · omega

private theorem minValue (xs : List Word) (f : Word → Nat) (hn : xs ≠ []) :
    ∃ y ∈ xs, ∀ z ∈ xs, f y ≤ f z := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : xs = []
    · exact ⟨x,by simp,by simp [h]⟩
    obtain ⟨y,hy,hm⟩ := ih h
    by_cases hc : f x ≤ f y
    · exact ⟨x,by simp,by simp; exact fun z hz => Nat.le_trans hc (hm z hz)⟩
    · exact ⟨y,by simp [hy],by simp; exact ⟨by omega,hm⟩⟩

private theorem square_le {a b : Nat} (h : a^2 ≤ b^2) : a ≤ b := by
  by_cases le : a ≤ b
  · exact le
  have hn := Nat.pow_le_pow_left (show b+1 ≤ a by omega) 2
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add,
    Nat.mul_one] at hn h
  omega

-- Any selected sublist contained in one closed Hamming ball. This also
-- includes the boundary when d is divisible by four.
theorem ball_bound (q d : Nat) (hq : q = 2 ∨ 4 ≤ q) (x : Word)
    (hx : x ∈ words q d) (p : Word → Bool)
    (hb : ∀ y ∈ (words q d).filter p, 4 * changes x y ≤ d) :
    ((words q d).filter p).length ^ 10 ≤ (q^d)^9 := by
  let ys := (words q d).filter p
  change ys.length ^ 10 ≤ _
  by_cases he : ys = []
  · simp [he]
  obtain ⟨y,hy,hm⟩ := minValue ys (mass q x) he
  have h1 : ys.length * mass q x y ≤ (4*(q-1))^d := by
    rw [← sum_const ys, ← mass_sum q d x hx]
    exact Nat.le_trans (sum_mono hm) (filter_le _ _ _)
  have lx := ((word_spec _ _ _).mp hx).1
  have ly := ((word_spec _ _ _).mp (List.mem_filter.mp hy).1).1
  have near := hb y hy
  have m := (mass_formula q x y (lx.trans ly.symm)).1
  have pos : 0 < 3*(q-1) := by omega
  have h2 : ((3*(q-1))^15)^d ≤ (mass q x y)^20 := by
    rw [m, ← Nat.pow_mul, ← Nat.pow_mul]
    apply Nat.pow_le_pow_right pos
    omega
  have h3 := Nat.pow_le_pow_left (letter_bound q hq) d
  rw [Nat.mul_pow (q^18), ← Nat.pow_mul q, Nat.mul_comm 18, Nat.pow_mul q] at h3
  apply square_le
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.pow_pos (n := 15) pos) (n := d))
  calc
    _ ≤ ys.length^20 * (mass q x y)^20 := Nat.mul_le_mul_left _ h2
    _ = (ys.length * mass q x y)^20 := (Nat.mul_pow _ _ _).symm
    _ ≤ ((4*(q-1))^d)^20 := Nat.pow_le_pow_left h1 20
    _ = ((4*(q-1))^20)^d := by rw [← Nat.pow_mul, Nat.mul_comm d, Nat.pow_mul]
    _ ≤ _ := h3

def output (rs : List Row) (x : Word) := rs.map (fun r => r x)
def fiber (ws : List Word) (rs : List Row) (z : List Int) :=
  ws.filter fun x => output rs x == z
def collision (ws : List Word) (rs : List Row) (d : Nat) :=
  ∃ x ∈ ws, ∃ y ∈ ws, output rs x = output rs y ∧ d ≤ 4 * changes x y

theorem fiber_bound (q d : Nat) (hq : q = 2 ∨ 4 ≤ q) (rs : List Row)
    (h : ¬ collision (words q d) rs d) (z : List Int) :
    (fiber (words q d) rs z).length ^ 10 ≤ (q^d)^9 := by
  by_cases he : fiber (words q d) rs z = []
  · simp [he]
  obtain ⟨x,hx,_⟩ := minValue _ (fun _ => 0) he
  obtain ⟨hx,hxz⟩ := List.mem_filter.mp hx
  apply ball_bound q d hq x hx
  intro y hy
  obtain ⟨hy,hyz⟩ := List.mem_filter.mp hy
  have hn : ¬ d ≤ 4 * changes x y :=
    fun hd => h ⟨x,hx,y,hy,(beq_iff_eq.mp hxz).trans (beq_iff_eq.mp hyz).symm,hd⟩
  omega

-- Maximum over attained outputs. Empty fibers automatically obey the bound.
def maximum (ws : List Word) (rs : List Row) (xs : List Word) : Nat :=
  xs.foldr (fun x m => max (fiber ws rs (output rs x)).length m) 0

private theorem max_fiber (ws : List Word) (rs : List Row) (z : List Int) :
    (fiber ws rs z).length ≤ maximum ws rs ws := by
  by_cases he : fiber ws rs z = []
  · simp [he]
  obtain ⟨x,hx,_⟩ := minValue _ (fun _ => 0) he
  obtain ⟨hx,hxz⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hxz]
  suffices ∀ xs : List Word, x ∈ xs →
      (fiber ws rs (output rs x)).length ≤ maximum ws rs xs from this ws hx
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro h
    change _ ≤ max _ (maximum ws rs xs)
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem max_bound (q d : Nat) (hq : q = 2 ∨ 4 ≤ q) (rs : List Row)
    (h : ¬ collision (words q d) rs d) (xs : List Word) :
    (maximum (words q d) rs xs)^10 ≤ (q^d)^9 := by
  induction xs with
  | nil => simp [maximum]
  | cons a xs ih =>
    have hb := fiber_bound q d hq rs h (output rs a)
    simp only [maximum, List.foldr_cons] at ih ⊢
    rw [Nat.max_def]
    split <;> assumption


-- Integer AM-GM at any integral upper bound on the mean. Replace
-- a < k < b by k and a+(b-k), preserving the sum and increasing the product.
def product : List Nat → Nat
  | [] => 1
  | x::xs => x * product xs

private theorem prod_append (xs ys : List Nat) :
    product (xs ++ ys) = product xs * product ys := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => simp [product,ih,Nat.mul_assoc]

private theorem extract (x : Nat) (xs : List Nat) (h : x ∈ xs) :
    ∃ ys, xs.length = ys.length + 1 ∧ xs.sum = x + ys.sum ∧
      product xs = x * product ys ∧ ∀ y ∈ xs, y ≠ x → y ∈ ys := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem h
  refine ⟨l ++ r, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · simp [add_sum]; omega
  · simp only [prod_append,product]; ac_rfl
  · simp only [List.mem_append,List.mem_cons]
    rintro y (hl | rfl | hr) ne
    · exact Or.inl hl
    · contradiction
    · exact Or.inr hr

private theorem bounded (xs : List Nat) (k : Nat) (h : ∀ x ∈ xs, x ≤ k) :
    product xs ≤ k^xs.length := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    rw [product, List.length_cons, Nat.pow_succ, Nat.mul_comm (k^xs.length)]
    exact Nat.mul_le_mul (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem integer_amgm (xs : List Nat) (k : Nat) (h : xs.sum ≤ k * xs.length) :
    product xs ≤ k^xs.length := by
  suffices ∀ n (ys : List Nat), ys.length = n → ys.sum ≤ k*n → product ys ≤ k^n from
    this _ xs rfl h
  intro n
  induction n with
  | zero =>
    intro ys e _
    simp [List.length_eq_zero_iff.mp e, product]
  | succ n ih =>
    intro ys len le
    by_cases big : ∃ b ∈ ys, k < b
    · obtain ⟨b,hb,gt⟩ := big
      obtain ⟨zs,lz,sz,pz,_⟩ := extract b ys hb
      have small : ∃ a ∈ zs, a < k := by
        apply Classical.byContradiction
        intro hn
        have ge : ∀ a ∈ zs, k ≤ a := fun a ha => Nat.le_of_not_gt (fun t => hn ⟨a,ha,t⟩)
        have hlo : zs.length * k ≤ zs.sum := by
          rw [← sum_const zs]
          have hm := sum_mono (g := fun x => x) ge
          simpa [sum] using hm
        rw [show zs.length = n by omega, Nat.mul_comm] at hlo
        rw [Nat.mul_succ] at le
        omega
      obtain ⟨a,ha,lt⟩ := small
      obtain ⟨ws,lw,sw,pw,_⟩ := extract a zs ha
      have e : b = k+(b-k) := by omega
      have pivot : b*a ≤ k*(a+(b-k)) := by
        have h' := Nat.mul_le_mul_left (b-k) (Nat.le_of_lt lt)
        calc
          b*a = (k+(b-k))*a := congrArg (· * a) e
          _ ≤ _ := by rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm k (b-k)]; omega
      have recBound := ih ((a+(b-k))::ws) (by simp; omega)
        (by rw [List.sum_cons]; rw [Nat.mul_succ] at le; omega)
      rw [pz,pw,← Nat.mul_assoc,Nat.pow_succ,Nat.mul_comm (k^n)]
      exact Nat.le_trans (Nat.mul_le_mul_right _ pivot)
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k recBound)
    · rw [← len]
      exact bounded ys k (fun b hb => Nat.le_of_not_gt fun gt => big ⟨b,hb,gt⟩)

private theorem sum_add (ws : List Word) (f g : Word → Nat) :
    sum ws (fun x => f x + g x) = sum ws f + sum ws g := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [sum_cons,ih]; omega

private theorem swap_sum (ws vs : List Word) (f : Word → Word → Nat) :
    sum ws (fun x => sum vs (f x)) = sum vs (fun y => sum ws (fun x => f x y)) := by
  induction ws with
  | nil => simp [sum_nil, sum_const]
  | cons w ws ih =>
    simp only [sum_cons, sum_add, ih]

def mult (ws : List Word) (r : Row) (x : Word) :=
  sum ws fun y => if r x = r y then 1 else 0
def weight (ws : List Word) (rs : List Row) (x : Word) :=
  product (rs.map fun r => mult ws r x)

private theorem selectLength (ws : List Word) (p : Word → Bool) :
    sum ws (fun x => if p x then 1 else 0) = (ws.filter p).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [sum_cons,List.filter_cons,ih]
    split <;> simp <;> omega

-- Count independently chosen reference words, one per row. For each
-- output tuple at most F words agree with the whole tuple.
private theorem doubleCount (ws : List Word) (rs : List Row) (p : Word → Bool) (F : Nat)
    (h : ∀ z : List Int, (ws.filter fun x => p x && output rs x == z).length ≤ F) :
    sum ws (fun x => if p x then weight ws rs x else 0) ≤ F * ws.length^rs.length := by
  induction rs generalizing p with
  | nil =>
    have t := h []
    simpa [output,weight,product,selectLength] using
      (show sum ws (fun x => if p x then 1 else 0) ≤ F by
        rw [selectLength]; simpa [output] using t)
  | cons r rs ih =>
    let f := fun x y => if p x && decide (r x = r y) then weight ws rs x else 0
    have eq : (fun x => if p x then weight ws (r :: rs) x else 0) =
        (fun x => sum ws (f x)) := by
      funext x
      cases hp : p x
      · simp [f,hp,sum_const]
      · simp only [hp, if_true, weight,List.map_cons,product,mult,← sum_mul]
        apply congrArg (sum ws)
        funext y
        by_cases e : r x = r y <;> simp [f,hp,e,weight,mult]
    rw [eq,swap_sum, List.length_cons,Nat.pow_succ,← Nat.mul_assoc, Nat.mul_comm _ ws.length,
      ← sum_const ws]
    apply sum_mono
    intro y _
    apply ih (fun x => p x && decide (r x = r y))
    intro z
    have eqp : (fun x => (p x && decide (r x = r y)) && output rs x == z) =
        (fun x => p x && output (r::rs) x == (r y::z)) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [output,and_assoc]
    rw [eqp]
    exact h _


-- Let N = |ws| and P be the product of the row multiplicities over
-- all words. Then sum_i H_i = m log N - log(P)/N (natural logarithms).
def denominator (ws : List Word) (rs : List Row) :=
  product (ws.map (weight ws rs))

private theorem subadd (ws : List Word) (rs : List Row) (hr : 0 < rs.length)
    (F : Nat) (h : ∀ z, (fiber ws rs z).length ≤ F) :
    denominator ws rs ≤ (F * ws.length^(rs.length-1))^ws.length := by
  have eq : F * ws.length^rs.length = (F * ws.length^(rs.length-1)) * ws.length := by
    rw [Nat.mul_assoc, ← Nat.pow_succ, show (rs.length-1).succ = rs.length by omega]
  have z := doubleCount ws rs (fun _ => true) F (by simpa [fiber] using h)
  rw [eq] at z
  have a := integer_amgm (ws.map (weight ws rs)) (F * ws.length^(rs.length-1))
    (by simpa [sum] using z)
  simpa [denominator] using a

-- Exponentiated form of (1). Neither logarithms nor rounded entropies
-- occur in this integer comparison.
theorem information (d width : Nat) (hw : 0 < width) (rs : List Row) (hr : 0 < rs.length)
    (h : ¬ collision (words (2*width) d) rs d) :
    let ws := words (2*width) d
    let n := ws.length
    (denominator ws rs)^10 * n^n ≤ ((n^rs.length)^10)^n := by
  let ws := words (2*width) d
  let n := ws.length
  let F := maximum ws rs ws
  have hf : F^10 ≤ n^9 := by
    change F^10 ≤ ws.length^9
    rw [show ws.length = (2*width)^d from word_count _ _]
    exact max_bound _ _ (by omega) rs h _
  have he : n^rs.length = n * n^(rs.length-1) := by
    rw [Nat.mul_comm, ← Nat.pow_succ,show (rs.length-1).succ = rs.length by omega]
  have ha : (F*n^(rs.length-1))^10 * n ≤ (n^rs.length)^10 := by
    rw [he, Nat.mul_pow,Nat.mul_pow, Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (by simpa [← Nat.pow_succ] using Nat.mul_le_mul_right n hf)
  calc
    _ ≤ ((F*n^(rs.length-1))^n)^10 * n^n := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (subadd ws rs hr F (max_fiber ws rs)) _)
    _ = ((F*n^(rs.length-1))^10 * n)^n := by
      rw [Nat.mul_pow _ n n, ← Nat.pow_mul _ n 10, ← Nat.pow_mul _ 10 n, Nat.mul_comm n 10]
    _ ≤ _ := Nat.pow_le_pow_left ha n

theorem collision_of_low_information (d width : Nat) (hw : 0 < width) (rs : List Row)
    (hr : 0 < rs.length)
    (low : let ws := words (2*width) d
           let n := ws.length
           ((n^rs.length)^10)^n < (denominator ws rs)^10 * n^n) :
    let ws := words (2*width) d
    ∃ x ∈ ws, ∃ y ∈ ws, output rs x = output rs y ∧ d ≤ 2 * square x y := by
  have hc : collision (words (2*width) d) rs d := by
    apply Classical.byContradiction
    exact fun hn => Nat.not_lt_of_ge (information d width hw rs hr hn) low
  obtain ⟨x,hx,y,hy,e,hd⟩ := hc
  have := separation x y
  exact ⟨x,hx,y,hy,e,by omega⟩


-- Row projection in units of the common amplitude. Integer coefficients
-- allow arbitrary rational rows after a common rescaling.
abbrev Block := Nat → Int
def signed (a : Block) (j : Nat) :=
  if j%2 = 0 then -(a (j/2)) else a (j/2)
def projection : List Block → Row
  | a::as, j::x => signed a j + projection as x
  | _, _ => 0
def isum {α : Type} (xs : List α) (f : α → Int) := (xs.map f).sum
def energy (width : Nat) (as : List Block) :=
  isum as fun a => isum (List.range width) fun j => a j * a j
def moment (width : Nat) (as : List Block) :=
  isum (words (2*width) as.length) fun x => projection as x * projection as x

private theorem i_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    isum (x::xs) f = f x + isum xs f := by simp [isum]
private theorem i_append (xs ys : List Int) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]
private theorem i_range (n : Nat) (f : Nat → Int) :
    isum (List.range (n+1)) f = isum (List.range n) f + f n := by
  simp [isum, List.range_succ,i_append]
private theorem i_flat (xs : List Nat) (g : Nat → List Word) (f : Word → Int) :
    isum (xs.flatMap g) f = isum xs (fun x => isum (g x) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold isum at *
    rw [List.flatMap_cons, List.map_append, i_append, ih, List.map_cons, List.sum_cons]
private theorem i_add {α : Type} (xs : List α) (f g : α → Int) :
    isum xs (fun x => f x + g x) = isum xs f + isum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [i_cons,ih]; omega
private theorem i_zero {α : Type} (xs : List α) :
    isum xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [isum]
private theorem i_swap (xs : List Nat) (ws : List Word) (f : Nat → Word → Int) :
    isum xs (fun j => isum ws (f j)) = isum ws (fun y => isum xs (fun j => f j y)) := by
  induction xs with
  | nil => exact (i_zero _).symm
  | cons a xs ih => simp only [i_cons,i_add,ih]
private theorem i_linear (xs : List Word) (f : Word → Int) (u v : Int) :
    isum xs (fun x => u + v * f x) = xs.length * u + v * isum xs f := by
  induction xs with
  | nil => simp [isum]
  | cons a xs ih =>
    simp only [i_cons,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,
      Int.one_mul,Int.mul_add,ih]
    omega

private theorem signs (a : Block) (w : Nat) (u : Int) :
    isum (List.range (2*w)) (fun j => (signed a j + u)*(signed a j + u)) =
      2 * isum (List.range w) (fun i => a i * a i) + (2 * (w : Int)) * (u*u) := by
  induction w with
  | zero => simp [isum]
  | succ w ih =>
    rw [show 2*(w+1) = (2*w+1)+1 by omega, i_range, i_range, ih, i_range]
    have h0 : signed a (2*w) = -a w := by
      simp only [signed,show 2*w%2 = 0 by omega,show 2*w/2 = w by omega,if_true]
    have h1 : signed a (2*w+1) = a w := by
      simp only [signed,show (2*w+1)%2 = 1 by omega,show (2*w+1)/2 = w by omega]
      simp
    rw [h0,h1]
    simp only [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.add_mul,Int.mul_neg,
      Int.neg_mul,Int.neg_neg,Int.mul_one]
    omega

theorem rowMoment (w : Nat) (as : List Block) :
    (w : Int) * moment w as =
      ((words (2*w) as.length).length : Int) * energy w as := by
  induction as with
  | nil => simp [moment,words,projection,isum,energy]
  | cons a as ih =>
    let ws := words (2*w) as.length
    let e := isum (List.range w) (fun i => a i * a i)
    have step : moment w (a::as) = (ws.length : Int)*(2*e) + (2*(w : Int))*moment w as := by
      unfold moment
      rw [List.length_cons, words, i_flat]
      change isum _ (fun j => isum (ws.map (j :: ·)) _) = _
      have eq (j : Nat) :
          isum (ws.map (j :: ·)) (fun x => projection (a::as) x * projection (a::as) x) =
          isum ws (fun x => (signed a j + projection as x)*(signed a j + projection as x)) := by
        simp [isum,List.map_map,Function.comp_def,projection]
      simp only [eq]
      rw [i_swap]
      simp only [signs]
      exact i_linear ws (fun x => projection as x * projection as x) (2*e) (2*w)
    have len : (words (2*w) (a::as).length).length = 2*w*ws.length := by
      simp [ws,word_count,Nat.pow_succ,Nat.mul_comm]
    rw [step,len, Int.natCast_mul,Int.natCast_mul]
    change _ = (2*(w:Int)*ws.length)*(e+energy w as)
    rw [Int.mul_add,Int.mul_add]
    congr 1
    · ac_rfl
    · calc
        _ = 2 * (w:Int) * ((w:Int) * moment w as) := by ac_rfl
        _ = _ := by rw [ih]; unfold ws; ac_rfl


-- For k=K/L and r=A/B, keep both floors in the statement.
def blocks (n K L A B : Nat) :=
  min (n-3) (K*B^2 / (256*L*A^2))

theorem cutoff (n K L A B : Nat) (hn : 6 ≤ n) (hl : 0 < L) (ha : 0 < A)
    (hk : 2*L ≤ K) (hr : 32*A ≤ B) :
    let d := blocks n K L A B
    let w := (n-3)/d
    0 < d ∧ 0 < w ∧ d*w ≤ n-3 ∧ n ≤ 4*(d*w) ∧ d*(256*L*A^2) ≤ K*B^2 := by
  let D := 256*L*A^2
  let d := blocks n K L A B
  have pos : 0 < D := Nat.mul_pos (Nat.mul_pos (by decide) hl) (Nat.pow_pos ha)
  have many : D ≤ K * B^2 := by
    calc
      D ≤ 32^2*L*A^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = L*(32*A)^2 := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hr _)
  have hq : 1 ≤ K * B^2 / D := (Nat.le_div_iff_mul_le pos).mpr (by simpa using many)
  have hd : 0 < d ∧ d ≤ n-3 ∧ d ≤ K*B^2/D := by
    change 0 < min (n-3) (K*B^2/D) ∧ min (n-3) (K*B^2/D) ≤ n-3 ∧
      min (n-3) (K*B^2/D) ≤ K*B^2/D
    omega
  have hw : 1 ≤ (n-3)/d := (Nat.le_div_iff_mul_le hd.1).mpr (by simpa using hd.2.1)
  have lo : d ≤ d*((n-3)/d) := by simpa using Nat.mul_le_mul_left d hw
  have e := Nat.div_add_mod (n-3) d
  have m := Nat.mod_lt (n-3) hd.1
  exact ⟨hd.1, hw, Nat.mul_div_le _ _, by change n ≤ 4*(d*((n-3)/d)); omega,
    (Nat.le_div_iff_mul_le pos).mp hd.2.2⟩

-- Integer comparisons after clearing a common positive denominator.
-- J and u stand for the scaled entropy parameter and row budget.
theorem randomExponent (J u : Nat) (h : 1000*u ≤ J) :
    J + 80*12*u ≤ 2*J := by omega

theorem fixedBudget (J u : Nat) (hj : 0 < J) (h : 2000000*u ≤ J) :
    10*(4*2*12288)*u < J := by omega

def phase (closed : Bool) (threshold base : Int) (a : List Block) : Row :=
  fun x =>
    let v := (base + projection a x).natAbs
    if (if closed then (threshold ≤ (v : Int)) else (threshold < (v : Int))) then 1 else 0
def grid (step offset base : Int) (a : List Block) : Row :=
  fun x => (base + projection a x - offset) / step

-- Positive step uses Euclidean division, including negative projections.
theorem ties :
    let a : List Block := [fun _ => 1]
    phase true 1 0 a [0] = 1 ∧ phase false 1 0 a [0] = 0 ∧
    phase true 1 0 a [1] = 1 ∧ phase false 1 0 a [1] = 0 ∧
    grid 2 0 0 a [0] = -1 ∧ grid 2 1 0 a [1] = 0 := by decide +kernel

def demoRows : List Row :=
  let a : List Block := [fun _ => 1, fun _ => 0, fun _ => 0]
  [phase true 1 0 a, grid 4 0 2 a]

theorem exampleLow :
    let d := blocks 6 2 1 1 32
    let w := (6-3)/d
    let ws := words (2*w) d
    let n := ws.length
    d = 3 ∧ w = 1 ∧ 0 < demoRows.length ∧
      ((n^demoRows.length)^10)^n < (denominator ws demoRows)^10 * n^n ∧
      output demoRows [0,0,0] = output demoRows [1,1,1] ∧
      d ≤ 2 * square [0,0,0] [1,1,1] := by decide +kernel

theorem exampleSeparated :
    ¬ collision (words 4 1) [grid 1 0 0 [fun i => (i:Int)+1]] 1 := by
  simp [collision,words,List.range_succ,output]
  all_goals decide +kernel


-- Membership alone would not exclude duplicated words in the experiment.
theorem multiplicity_one (q d : Nat) (x : Word) (hx : x ∈ words q d) :
    sum (words q d) (fun y => if x = y then 1 else 0) = 1 := by
  induction d generalizing x with
  | zero =>
    simp [words] at hx
    simp [hx,words,sum]
  | succ d ih =>
    cases x with
    | nil => simp [words] at hx
    | cons a x =>
      have h := (word_spec _ _ _).mp hx
      have ha := h.2 a (by simp)
      have hx' : x ∈ words q d :=
        (word_spec _ _ _).mpr ⟨by simpa using h.1,fun b hb => h.2 b (by simp [hb])⟩
      rw [words, sum_flat]
      have eq (j : Nat) :
          sum ((words q d).map (j :: ·)) (fun y => if a::x = y then 1 else 0) =
            if a = j then 1 else 0 := by
        by_cases e : a = j
        · simpa [sum,List.map_map,Function.comp_def,e] using ih x hx'
        · have z := sum_const (words q d) 0
          simpa [sum,List.map_map,Function.comp_def,e] using z
      simp only [eq]
      suffices ∀ n : Nat, sum (List.range n) (fun j => if a = j then 1 else 0) =
          if a < n then 1 else 0 by rw [this q, if_pos ha]
      intro n
      induction n with
      | zero => simp [sum]
      | succ n ih' =>
        rw [List.range_succ]
        unfold sum at *
        rw [List.map_append,add_sum,ih']
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        split <;> split <;> split <;> omega

#print axioms word_spec
#print axioms word_count
#print axioms separation
#print axioms mass_sum
#print axioms letter_bound
#print axioms ball_bound
#print axioms fiber_bound
#print axioms integer_amgm
#print axioms information
#print axioms collision_of_low_information
#print axioms rowMoment
#print axioms cutoff
#print axioms randomExponent
#print axioms fixedBudget
#print axioms ties
#print axioms exampleLow
#print axioms exampleSeparated
#print axioms multiplicity_one

/-! A coordinate realization for the fixed base in the two random models.
The hypotheses are elementary scalar laws, so the statement works over
the reals without requiring a particular construction of the reals. -/
section Geometry
variable {F : Type} [Zero F] [OfNat F 1] [Add F] [Neg F] [Mul F] [LE F]

def sqr (x : F) := x*x

structure ScalarLaws (abs : F → F) : Prop where
  assoc : ∀ x y z : F, x + y + z = x + (y + z)
  comm : ∀ x y : F, x + y = y + x
  addZero : ∀ x : F, x + 0 = x
  cancel : ∀ x : F, x + -x = 0
  negNeg : ∀ x : F, - -x = x
  negZero : -(0 : F) = 0
  mulZero : ∀ x : F, x*0 = 0
  mulComm : ∀ x y : F, x*y = y*x
  distr : ∀ x y z : F, x*(y+z) = x*y + x*z
  negSq : ∀ x : F, sqr (-x) = sqr x
  unitSq : sqr (1 : F) = 1
  sqPos : ∀ x : F, 0 ≤ sqr x
  sqRootOrder : ∀ x y : F, 0 ≤ y → sqr x ≤ sqr y → x ≤ y
  absPos : ∀ x : F, 0 ≤ x → abs x = x
  absNeg : ∀ x : F, abs (-x) = abs x
  refl : ∀ x : F, x ≤ x
  trans : ∀ {x y z : F}, x ≤ y → y ≤ z → x ≤ z
  addLe : ∀ {x y z t : F}, x ≤ y → z ≤ t → x+z ≤ y+t

def copies (x : F) : Nat → F
  | 0 => 0
  | i+1 => x + copies x i

def letter (a : F) (w j : Nat) : List F :=
  (List.range w).map fun i => if i = j/2 then (if j%2 = 0 then -a else a) else 0

def tailVec (a : F) (w : Nat) (x : Word) := x.flatMap (letter a w)
def embed (n w : Nat) (b a : F) (x : Word) :=
  b :: (tailVec a w x ++ List.replicate (n-1-x.length*w) 0)

def normSum (f : F → F) (v : List F) := (v.map f).sum
def pairSum (f : F → F → F) (u v : List F) := (List.zipWith f u v).sum
def minusSq (x y : F) := sqr (x + -y)
def plusSq (x y : F) := sqr (x + y)
def signal (abs : F → F) (n : Nat) (K : F) (v : List F) :=
  v.length = n ∧ normSum sqr v = 1 ∧ normSum abs v ≤ K

def separatedData (abs : F → F) (n : Nat) (K r : F) (obs : List (List F → Int)) :=
  ∃ u v, signal abs n K u ∧ signal abs n K v ∧
    obs.map (fun f => f u) = obs.map (fun f => f v) ∧
    sqr r ≤ copies (pairSum minusSq u v) 2 ∧
    sqr r ≤ copies (pairSum plusSq u v) 2

-- b = sqrt(1-r²), a = r/sqrt(d), K = sqrt k, s = K/16.
-- The radius condition d r² ≤ s² is the unrounded part of the cutoff.
structure Scale (n d w : Nat) (b a K r s : F) : Prop where
  width : 0 < w
  fits : 1 + d*w ≤ n
  base : 0 ≤ b
  amp : 0 ≤ a
  slack : 0 ≤ s
  unit : sqr b + sqr r = 1
  large : sqr r ≤ sqr b
  radius : copies (sqr a) d = sqr r
  cutoff : copies (sqr r) d ≤ sqr s
  budget : 1+s ≤ K

def observations (n w : Nat) (b a : F) (obs : List (List F → Int)) : List Row :=
  obs.map fun f x => f (embed n w b a x)

def Low (d w : Nat) (rs : List Row) :=
  let ws := words (2*w) d
  let N := ws.length
  ((N^rs.length)^10)^N < (denominator ws rs)^10 * N^N

def EmbeddingStatement (abs : F → F) : Prop :=
  ScalarLaws abs → ∀ (n d w : Nat) (b a K r s : F), Scale n d w b a K r s →
    ∀ obs : List (List F → Int), 0 < obs.length →
    Low d w (observations n w b a obs) → separatedData abs n K r obs

variable {abs : F → F} (H : ScalarLaws abs)
include H

private theorem zeroPlus (x : F) : 0 + x = x := by rw [H.comm,H.addZero]
private theorem sqZero : sqr (0 : F) = 0 := H.mulZero _
private theorem cross (x y z : F) : x+(y+z) = y+(x+z) := by
  rw [← H.assoc, H.comm x y, H.assoc]
private theorem addCopies (x : F) (p q : Nat) :
    copies x (p+q) = copies x p + copies x q := by
  induction p with
  | zero => rw [Nat.zero_add,copies,zeroPlus H]
  | succ p ih => rw [Nat.succ_add,copies,ih,copies,H.assoc]
private theorem mulCopies (x y : F) (p : Nat) :
    x * copies y p = copies (x*y) p := by
  induction p with
  | zero => exact H.mulZero _
  | succ p ih => rw [copies,H.distr,ih,copies]
private theorem twiceSq (x : F) : sqr (x+x) = copies (sqr x) 4 := by
  unfold sqr
  rw [H.distr,H.mulComm (x+x) x,H.distr]
  simp only [copies,H.addZero,H.assoc]

private theorem listSum (x y : List F) : (x++y).sum = x.sum + y.sum := by
  induction x <;> simp_all only [List.nil_append,List.sum_nil,zeroPlus H,
    List.cons_append,List.sum_cons,H.assoc]
private theorem splitSum (x : List Nat) (f g : Nat → F) :
    (x.map (fun i => f i + g i)).sum = (x.map f).sum + (x.map g).sum := by
  induction x with
  | nil => exact (H.addZero _).symm
  | cons i x ih =>
    simp only [List.map_cons,List.sum_cons,ih,H.assoc]
    rw [cross H (g i)]
private theorem spike (w j : Nat) (a : F) :
    ((List.range w).map (fun i => if i=j then a else 0)).sum = if j<w then a else 0 := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ,List.map_append,listSum H,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,H.addZero]
    by_cases h : w=j
    · subst w; simp [zeroPlus H]
    · simp only [if_neg h,H.addZero, show j < w+1 ↔ j<w by omega]

private theorem letterWeight (a : F) (w j : Nat) (hj : j < 2*w)
    (f : F → F) (hz : f 0 = 0) (hn : f (-a) = f a) :
    normSum f (letter a w j) = f a := by
  unfold normSum letter
  simp only [List.map_map, Function.comp_def, apply_ite f, hz, hn, spike H,
    if_pos (show j/2<w by omega),ite_self]

private theorem letterDiff (a : F) (w j k : Nat) (hj : j < 2*w) (hk : k < 2*w) :
    pairSum minusSq (letter a w j) (letter a w k) =
      copies (sqr a) (if j=k then 0 else if j/2=k/2 then 4 else 2) := by
  let u := if j%2=0 then -a else a
  let v := if k%2=0 then -a else a
  have ju : sqr u = sqr a := by unfold u; split <;> simp [H.negSq]
  have kv : sqr v = sqr a := by unfold v; split <;> simp [H.negSq]
  unfold pairSum letter
  rw [List.zipWith_map, List.zipWith_self]
  change ((List.range w).map (fun i =>
    minusSq (if i=j/2 then u else 0) (if i=k/2 then v else 0))).sum = _
  have jw : j/2 < w := by omega
  have kw : k/2 < w := by omega
  by_cases h : j/2=k/2
  · have p (i : Nat) : minusSq (if i=j/2 then u else 0) (if i=k/2 then v else 0) =
        if i=j/2 then minusSq u v else 0 := by
      rw [← h]; split <;> simp [minusSq,H.cancel,sqZero H]
    simp only [p,spike H,if_pos jw,if_pos h]
    by_cases he : j=k
    · subst k; simp [u,v,minusSq,H.cancel,sqZero H,copies]
    rw [if_neg he]
    have uv : -v = u := by
      unfold v u
      split <;> split <;> first | omega | exact H.negNeg _ | rfl
    rw [minusSq,uv,twiceSq H,ju]
  · have p (i : Nat) : minusSq (if i=j/2 then u else 0) (if i=k/2 then v else 0) =
        (if i=j/2 then sqr a else 0) + (if i=k/2 then sqr a else 0) := by
      by_cases hi : i=j/2
      · simp [hi, h, minusSq, H.negZero,H.addZero,ju]
      · by_cases hk' : i=k/2
        · rw [if_neg hi,if_neg hi,if_pos hk',if_pos hk']
          simp [minusSq,zeroPlus H,H.negSq,kv]
        · simp [hi,hk',minusSq,zeroPlus H,H.negZero,sqZero H]
    simp only [p, splitSum H, spike H, if_pos jw, if_pos kw, if_neg h,
      if_neg (show j ≠ k by omega),copies,H.addZero]

omit H [OfNat F 1] [Mul F] [LE F] [Zero F] [Neg F] in
private theorem addEq {a b c d : F} (h : a = b) (k : c = d) : a+c = b+d := by rw [h,k]

private theorem tailWeight (a : F) (w : Nat) (x : Word) (hx : ∀ j ∈ x, j < 2*w)
    (f : F → F) (hz : f 0 = 0) (hn : f (-a) = f a) :
    normSum f (tailVec a w x) = copies (f a) x.length := by
  induction x with
  | nil => rfl
  | cons j x ih =>
    simp only [tailVec,List.flatMap_cons,normSum,List.map_append,listSum H]
    rw [List.length_cons,copies]
    exact addEq (letterWeight H _ _ _ (hx j List.mem_cons_self) _ hz hn)
      (ih (fun i hi => hx i (List.mem_cons_of_mem _ hi)))

private theorem tailDiff (a : F) (w : Nat) (x y : Word) (len : x.length = y.length)
    (hx : ∀ j ∈ x, j < 2*w) (hy : ∀ j ∈ y, j < 2*w) :
    pairSum minusSq (tailVec a w x) (tailVec a w y) = copies (sqr a) (square x y) := by
  induction x generalizing y with
  | nil => cases y <;> simp_all only [List.length_cons,List.length_nil,Nat.zero_ne_add_one] <;> rfl
  | cons i x ih =>
    cases y with
    | nil => simp at len
    | cons j y =>
      have h : (letter a w i).length = (letter a w j).length := by simp [letter]
      simp only [tailVec,List.flatMap_cons,pairSum,List.zipWith_append h,listSum H,
        square,addCopies H]
      exact addEq (letterDiff H _ _ _ _ (hx i List.mem_cons_self)
        (hy j List.mem_cons_self)) (ih y (by simpa using len)
          (fun u hu => hx u (List.mem_cons_of_mem _ hu))
          (fun u hu => hy u (List.mem_cons_of_mem _ hu)))

private theorem zeros (f : F → F) (hz : f 0 = 0) (p : Nat) :
    ((List.replicate p (0 : F)).map f).sum = 0 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [List.replicate_succ,List.map_cons,List.sum_cons,ih,hz,H.addZero]

private theorem fullWeight (a b : F) (n w : Nat) (x : Word) (hx : ∀ j ∈ x, j < 2*w)
    (f : F → F) (hz : f 0 = 0) (hn : f (-a) = f a) :
    normSum f (embed n w b a x) = f b + copies (f a) x.length := by
  simp only [embed,normSum,List.map_cons,List.sum_cons,List.map_append,listSum H,
    zeros H f hz,H.addZero]
  rw [← tailWeight H a w x hx f hz hn]
  rfl

omit H [OfNat F 1] [Mul F] [LE F] [Add F] in
private theorem tailLen (a : F) (w : Nat) (x : Word) :
    (tailVec a w x).length = x.length * w := by
  induction x with
  | nil => simp [tailVec]
  | cons i x ih =>
    rw [tailVec,List.flatMap_cons,List.length_append,← tailVec,ih]
    simp [letter,Nat.succ_mul,Nat.add_comm]

private theorem monotoneCopies (x : F) (hx : 0 ≤ x) {i j : Nat} (h : i ≤ j) :
    copies x i ≤ copies x j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; exact H.refl _
  | succ j ih =>
    by_cases hi : i = j+1
    · subst i; exact H.refl _
    have g := H.addLe hx (ih (by omega))
    rw [zeroPlus H] at g
    exact g

private theorem sumPos (xs ys : List F) : 0 ≤ pairSum plusSq xs ys := by
  induction xs generalizing ys with
  | nil => exact H.refl _
  | cons x xs ih =>
    cases ys with
    | nil => exact H.refl _
    | cons y ys =>
      have g := H.addLe (H.sqPos (x+y)) (ih ys)
      rw [H.addZero] at g
      exact g

variable {n d w : Nat} {b a K r s : F}
private theorem inClass (hs : Scale n d w b a K r s) (x : Word)
    (hx : x ∈ words (2*w) d) : signal abs n K (embed n w b a x) := by
  obtain ⟨len,letters⟩ := (word_spec _ _ _).mp hx
  refine ⟨?_,?_,?_⟩
  · simp only [embed,List.length_cons,List.length_append,tailLen,List.length_replicate,len]
    have := hs.fits
    omega
  · rw [fullWeight H _ _ _ _ _ letters _ (sqZero H) (H.negSq _),len,hs.radius,hs.unit]
  · have h1 : (0 : F) ≤ 1 := by simpa only [H.unitSq] using H.sqPos 1
    have hb : b ≤ 1 := by
      apply H.sqRootOrder _ _ h1
      have e := H.addLe (H.refl (sqr b)) (H.sqPos r)
      rwa [H.addZero,hs.unit,← H.unitSq] at e
    have ha : copies a d ≤ s := by
      apply H.sqRootOrder _ _ hs.slack
      rw [sqr,mulCopies H,H.mulComm (copies a d),mulCopies H]
      change copies (copies (sqr a) d) d ≤ _
      rw [hs.radius]
      exact hs.cutoff
    rw [fullWeight H _ _ _ _ _ letters _ (H.absPos 0 (H.refl _)) (H.absNeg _),
      len,H.absPos b hs.base,H.absPos a hs.amp]
    exact H.trans (H.addLe hb ha) hs.budget

private theorem distances (hs : Scale n d w b a K r s) (x y : Word)
    (hx : x ∈ words (2*w) d) (hy : y ∈ words (2*w) d) (diff : d ≤ 2*square x y) :
    let u := embed n w b a x
    let v := embed n w b a y
    sqr r ≤ copies (pairSum minusSq u v) 2 ∧ sqr r ≤ copies (pairSum plusSq u v) 2 := by
  obtain ⟨xl,xx⟩ := (word_spec _ _ _).mp hx
  obtain ⟨yl,yy⟩ := (word_spec _ _ _).mp hy
  have len : (tailVec a w x).length = (tailVec a w y).length := by simp [tailLen,xl,yl]
  dsimp only [embed]
  constructor
  · simp only [pairSum,List.zipWith_cons_cons,List.sum_cons,List.zipWith_append len,
      listSum H,xl,yl,List.zipWith_self]
    have hz : minusSq (0 : F) 0 = 0 := by rw [minusSq,H.cancel,sqZero H]
    rw [zeros H (fun x => minusSq x x) hz,H.addZero,minusSq,H.cancel,sqZero H,zeroPlus H]
    change sqr r ≤ copies (pairSum minusSq _ _) 2
    rw [tailDiff H a w x y (xl.trans yl.symm) xx yy,← hs.radius]
    simp only [copies,H.addZero,← addCopies H]
    exact monotoneCopies H _ (H.sqPos _) (by omega)
  · have base : sqr r ≤ plusSq b b := by
      rw [plusSq,twiceSq H]
      have g := monotoneCopies H _ (H.sqPos b) (show 1 ≤ 4 by decide)
      simp only [copies,H.addZero] at g ⊢
      exact H.trans hs.large g
    have sep (u v : List F) : sqr r ≤ copies (pairSum plusSq (b::u) (b::v)) 2 := by
      have h := H.addLe base (sumPos H u v)
      rw [H.addZero] at h
      have e : sqr r ≤ pairSum plusSq (b::u) (b::v) := h
      have z := H.addLe e (sumPos H (b::u) (b::v))
      simpa only [copies,H.addZero] using z
    exact sep _ _

omit H in
theorem embeddedCollision (magnitude : F → F) : EmbeddingStatement magnitude := by
  intro laws n d w b a K r s hs obs hm low
  obtain ⟨x,hx,y,hy,e,dist⟩ := collision_of_low_information d w hs.width
    (observations n w b a obs) (by simpa [observations] using hm) low
  refine ⟨_,_,inClass laws hs x hx,inClass laws hs y hy,?_,distances laws hs x y hx hy dist⟩
  simpa only [output,observations,List.map_map,Function.comp_def] using e

#print axioms embeddedCollision
end Geometry

/-! Conditional tail theorem. P models nonnegative reals. Root equations
express the one-row exponential of entropy and the desired tail factor,
avoiding any logarithm facts about zero probabilities. -/
section Tail
variable {P : Type} [Zero P] [OfNat P 1] [Mul P] [LE P]
variable {F : Type} [Zero F] [OfNat F 1] [Add F] [Neg F] [Mul F] [LE F]
variable {Ω : Type}

def powerP (x : P) : Nat → P
  | 0 => 1
  | n+1 => powerP x n * x

def prodP {α : Type} (f : α → P) : List α → P
  | [] => 1
  | x::xs => f x * prodP f xs

structure NonnegativeLaws (cast : Nat → P) : Prop where
  one : ∀ x : P, x*1 = x
  assoc : ∀ x y z : P, x*y*z = x*(y*z)
  comm : ∀ x y : P, x*y = y*x
  refl : ∀ x : P, x ≤ x
  trans : ∀ {x y z : P}, x ≤ y → y ≤ z → x ≤ z
  least : ∀ x : P, 0 ≤ x
  mul : ∀ {x y u v : P}, x ≤ y → u ≤ v → x*u ≤ y*v
  cancel : ∀ {x y z : P}, z ≠ 0 → x*z ≤ y*z → x ≤ y
  root : ∀ {x y : P} {k}, 0 < k → powerP x k ≤ powerP y k → x ≤ y
  castOne : cast 1 = 1
  castMul : ∀ i j, cast (i*j) = cast i * cast j
  castLe : ∀ {i j}, i ≤ j → cast i ≤ cast j
  castPos : ∀ {i}, 0 < i → cast i ≠ 0

-- For N uniform words, Z(row) = exp(H(row)/4).
def RowRoot (cast : Nat → P) (ws : List Word) (Z : Row → P) :=
  ∀ f, let N := ws.length
       powerP (Z f) (40*N) * cast ((denominator ws [f])^10) = cast ((N^10)^N)

open Classical in
noncomputable def scaled (event : Ω → Prop) (t : P) (o : Ω) : P :=
  if event o then t else 0

-- Outside integral properties, restricted to the functions being used.
structure IntegralFacts (E : (Ω → P) → P) (prob : (Ω → Prop) → P)
    (event : Ω → Prop) (t : P) (X : Ω → P) : Prop where
  indicator : E (scaled event t) = prob event * t
  monotonicity : (∀ o, scaled event t o ≤ X o) → E (scaled event t) ≤ E X

abbrev Measurement (Ω F : Type) := Ω → List F → Int
def realized (fs : List (Measurement Ω F)) (o : Ω) := fs.map (fun f => f o)
def Failure (abs : F → F) (n : Nat) (K r : F) (fs : List (Measurement Ω F)) (o : Ω) :=
  ¬ separatedData abs n K r (realized fs o)
def score (n w : Nat) (b a : F) (Z : Row → P) (f : Measurement Ω F) (o : Ω) :=
  Z (fun x => f o (embed n w b a x))

-- A = exp(J/80). Independent rows or independent offsets are used
-- through factorization. B supplies a separate upper bound for each row.
def TailStatement (abs : F → F) (cast : Nat → P) (Ω : Type) : Prop :=
  ScalarLaws abs → NonnegativeLaws cast →
  ∀ (n d w : Nat) (b a K r s : F), Scale n d w b a K r s →
  ∀ (fs : List (Measurement Ω F)), 0 < fs.length →
  ∀ (E : (Ω → P) → P) (prob : (Ω → Prop) → P) (Z : Row → P)
    (B : Measurement Ω F → P) (A : P),
  let ws := words (2*w) d
  let N := ws.length
  let z := score n w b a Z
  let X := fun o => prodP (fun f => z f o) fs
  A ≠ 0 → powerP (A*A) (40*N) = cast (N^N) → RowRoot cast ws Z →
  IntegralFacts E prob (Failure abs n K r fs) (A*A) X →
  E X = prodP (fun f => E (z f)) fs →
  (∀ f ∈ fs, E (z f) ≤ B f) → prodP B fs ≤ A →
  prob (Failure abs n K r fs) * A ≤ 1

private theorem denNil (ws : List Word) : denominator ws [] = 1 := by
  have aux (xs : List Word) : product (xs.map (weight ws [])) = 1 := by
    induction xs <;> simp_all [weight,product]
  exact aux ws

private theorem denCons (ws : List Word) (f : Row) (fs : List Row) :
    denominator ws (f::fs) = denominator ws [f] * denominator ws fs := by
  have aux (xs : List Word) :
      product (xs.map (weight ws (f::fs))) =
      product (xs.map (weight ws [f])) * product (xs.map (weight ws fs)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, product, ih]
      simp only [weight,List.map_cons,List.map_nil,product,Nat.mul_one]
      ac_rfl
  exact aux ws

private theorem posMult (ws : List Word) (f : Row) (x : Word) (h : x ∈ ws) :
    0 < mult ws f x := by
  induction ws with
  | nil => contradiction
  | cons y ys ih =>
    rw [mult,sum,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|hy
    · simp; omega
    · exact Nat.add_pos_right _ (ih hy)

private theorem posDen (ws : List Word) (fs : List Row) : 0 < denominator ws fs := by
  induction fs with
  | nil => rw [denNil]; decide
  | cons f fs ih =>
    rw [denCons]
    apply Nat.mul_pos _ ih
    have aux (xs : List Word) (sub : xs ⊆ ws) : 0 < product (xs.map (weight ws [f])) := by
      induction xs with
      | nil => exact Nat.zero_lt_one
      | cons x xs ih' =>
        simp only [List.map_cons,product]
        apply Nat.mul_pos _ (ih' (fun _ h => sub (List.mem_cons_of_mem _ h)))
        simpa only [weight,List.map_cons,List.map_nil,product,Nat.mul_one] using
          posMult ws f x (sub List.mem_cons_self)
    exact aux ws (fun _ h => h)

variable {cast : Nat → P} (L : NonnegativeLaws cast)
include L
private theorem oneLeft (a : P) : 1*a = a := by rw [L.comm,L.one]
private theorem combine (a b c d : P) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [L.assoc,← L.assoc b,L.comm b c,L.assoc,L.assoc]
private theorem powerMul (a b : P) (k : Nat) :
    powerP (a*b) k = powerP a k * powerP b k := by
  induction k with
  | zero => exact (L.one 1).symm
  | succ k ih => rw [powerP,ih,combine L,powerP,powerP]

private theorem jointRoot (ws : List Word) (Z : Row → P) (h : RowRoot cast ws Z)
    (fs : List Row) :
    let N := ws.length
    powerP (prodP Z fs) (40*N) * cast ((denominator ws fs)^10) =
      cast (((N^fs.length)^10)^N) := by
  dsimp only
  induction fs with
  | nil =>
    have onePow (k : Nat) : powerP (1 : P) k = 1 := by
      induction k <;> simp_all only [powerP,L.one]
    simp only [prodP,onePow,denNil,Nat.one_pow,List.length_nil,Nat.pow_zero,L.castOne,L.one]
  | cons f fs ih =>
    rw [prodP,powerMul L,denCons,Nat.mul_pow,L.castMul,combine L,h f,ih,
      ← L.castMul,List.length_cons,
      show ws.length^(fs.length+1) = ws.length * ws.length^fs.length from Nat.pow_succ',
      Nat.mul_pow,Nat.mul_pow]

private theorem prodBound {α : Type} (fs : List α) (f g : α → P)
    (h : ∀ i ∈ fs, f i ≤ g i) : prodP f fs ≤ prodP g fs := by
  induction fs with
  | nil => exact L.refl _
  | cons i is ih =>
    exact L.mul (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem markov (E : (Ω → P) → P) (prob : (Ω → Prop) → P)
    (bad : Ω → Prop) (A : P) (X : Ω → P) (ha : A ≠ 0)
    (facts : IntegralFacts E prob bad (A*A) X)
    (lower : ∀ o, bad o → A*A ≤ X o) (upper : E X ≤ A) : prob bad * A ≤ 1 := by
  have h := facts.monotonicity (by
    intro o
    unfold scaled
    split
    next hb => exact lower o hb
    next => exact L.least _)
  rw [facts.indicator,← L.assoc] at h
  apply L.cancel ha
  rw [oneLeft L]
  exact L.trans h upper

omit L in
theorem collisionTail (magnitude : F → F) (natCast : Nat → P) (space : Type) :
    TailStatement magnitude natCast space := by
  intro H laws n d w b a K r s hs fs hm E prob Z B A ws N z X ha root hz facts indep row budget
  apply markov laws E prob _ A X ha facts
  · intro o bad
    let rs := observations n w b a (realized fs o)
    have failed : ¬ Low d w rs := fun h =>
      bad (embeddedCollision magnitude H n d w b a K r s hs _ (by simpa [realized] using hm) h)
    have bound : (denominator ws rs)^10 * N^N ≤ ((N^rs.length)^10)^N :=
      Nat.le_of_not_gt failed
    have eq : X o = prodP Z rs := by
      change prodP (fun f => Z (fun x => f o (embed n w b a x))) fs = _
      unfold rs observations realized
      rw [List.map_map]
      have pm {α β : Type} (g : α → β) (u : β → P) (l : List α) :
          prodP (fun t => u (g t)) l = prodP u (l.map g) := by
        induction l <;> simp_all only [List.map_cons,List.map_nil,prodP]
      exact pm _ _ _
    have np : 0 < N := by
      unfold N ws
      rw [word_count]
      exact Nat.pow_pos (Nat.mul_pos (by decide) hs.width)
    rw [eq]
    apply laws.root (k := 40*N) (by omega)
    apply laws.cancel (laws.castPos (Nat.pow_pos (n := 10) (posDen ws rs)))
    rw [root,jointRoot laws ws Z hz,← laws.castMul,Nat.mul_comm (N^N)]
    exact laws.castLe bound
  · rw [indep]
    exact laws.trans (prodBound laws fs _ _ row) budget

#print axioms collisionTail
end Tail
end Words
