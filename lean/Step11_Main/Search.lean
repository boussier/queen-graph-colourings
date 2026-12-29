/-
# Step 11 — A verified exhaustive search

To show that an n × n board is NOT colourable with n colours, one
goes through all the possibilities, and Lean checks that the review is
complete.

The idea: in a colouring with n colours, each row contains each
colour exactly once. The n cells of a given colour therefore form a
*placement of n queens* (one per row, pairwise non-attacking), and the n
colours give n pairwise disjoint placements. It then suffices to

1. draw up the list of all placements of n queens (`partials n n`);
2. look for n pairwise disjoint placements, one per cell of the last
   row (`search`).

If the search fails, the board is not colourable: this is the theorem
`not_colourable_of_search`. The search itself is a computation, which Lean
redoes in `Exceptions.lean` for n = 2, 3, 4, 6, 8, 9 and 10.

This file contains the definitions of the search and the proof that it
misses nothing. Nothing needs to be reviewed here: the final statement speaks
only of `Colourable` (step 0).
-/
import Mathlib.Tactic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Forall2
import Step0_Definitions.Colouring

namespace Queens.Search

/-! ## 1. All placements of queens -/

/-- `p` contains the columns of the queens already placed, the most recent
first. Can a queen be placed in column `c` on the next row? `d` is the
distance (in rows) to the queen at the head of `p`. -/
def compatible : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | x :: p, c, d =>
    (!(Nat.beq x c) && !(Nat.beq (x + d) c) && !(Nat.beq (c + d) x)) && compatible p c (d + 1)

/-- All the ways of adding a queen on the next row. -/
def extensions (n : Nat) (p : List Nat) : List (List Nat) :=
  (List.range n).filterMap (fun c => if compatible p c 1 then some (c :: p) else none)

/-- All placements of `k` queens on the first `k` rows of the `n × n`
board (columns in the reverse order of the rows). -/
def partials (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (partials n k).flatMap (extensions n)

/-- A placement encoded by a single number: one bit per occupied cell. -/
def mask (n : Nat) : List Nat → Nat
  | [] => 0
  | c :: s => 2 ^ c + 2 ^ n * mask n s

/-- For each column j: the placements whose queen of the last row
is in column j. -/
def candidates (n : Nat) : List (List Nat) :=
  (List.range n).map (fun j =>
    ((partials n n).filter (fun s => s.head? == some j)).map (mask n))

/-- Can one choose a placement in each list, pairwise disjoint?
(The first argument bounds the depth; the answer `false` is safe.) -/
def search : Nat → List (List Nat) → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | k + 1, C :: rest =>
    C.any (fun s =>
      (rest.map (fun L => L.filter (fun u => Nat.beq (s &&& u) 0))).all (fun L => !L.isEmpty) &&
      search k (rest.map (fun L => L.filter (fun u => Nat.beq (s &&& u) 0))))

/-- A slice of the search: the choices numbered w·i to w·i + w − 1 in the
first list. Cutting the search into slices allows Lean to check it
piece by piece. -/
def slice (k : Nat) (cands : List (List Nat)) (w i : Nat) : Bool :=
  match cands with
  | [] => true
  | C :: rest =>
    ((C.drop (w * i)).take w).any (fun s =>
      (rest.map (fun L => L.filter (fun u => Nat.beq (s &&& u) 0))).all (fun L => !L.isEmpty) &&
      search k (rest.map (fun L => L.filter (fun u => Nat.beq (s &&& u) 0))))

/-- If no element of any slice is suitable, no element is suitable. -/
theorem any_by_slices {α : Type} (l : List α) (f : α → Bool) (w m : Nat) (hw : 0 < w)
    (hl : l.length ≤ w * m) (h : ∀ i, i < m → ((l.drop (w * i)).take w).any f = false) :
    l.any f = false := by
  rw [List.any_eq_false]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hi : j / w < m := Nat.div_lt_of_lt_mul (by omega)
  have hmod : j % w < w := Nat.mod_lt _ hw
  have hdm := Nat.div_add_mod j w
  have := h (j / w) hi
  rw [List.any_eq_false] at this
  apply this
  rw [List.mem_iff_getElem]
  refine ⟨j % w, ?_, ?_⟩
  · rw [List.length_take, List.length_drop]; omega
  · rw [List.getElem_take, List.getElem_drop]
    congr 1

/-- If all the slices fail, the search fails. -/
theorem search_by_slices (k : Nat) (cands : List (List Nat)) (w m : Nat) (hw : 0 < w)
    (hm : 0 < m) (hl : (cands.headD []).length ≤ w * m)
    (h : ∀ i, i < m → slice k cands w i = false) : search (k + 1) cands = false := by
  cases cands with
  | nil => exact absurd (h 0 hm) (by simp [slice])
  | cons C rest => exact any_by_slices C _ w m hw hl h

/-! ### Cutting up the enumeration

Drawing up the list of placements in one go requires a lot of memory from
Lean for n = 9 and n = 10. It is therefore drawn up piece by piece: first the
first row, then, for each cell of the first row, all the
placements that begin with this cell.
-/

/-- All the ways of completing the placement `p` by `b` rows. -/
def extend (n : Nat) : Nat → List Nat → List (List Nat)
  | 0, p => [p]
  | b + 1, p => (extend n b p).flatMap (extensions n)

/-- The placements of a + b rows are obtained by completing those of a
rows. -/
theorem partial_add (n a : Nat) :
    ∀ b, partials n (a + b) = (partials n a).flatMap (extend n b)
  | 0 => by simp [extend]
  | b + 1 => by
    show (partials n (a + b)).flatMap (extensions n) = _
    rw [partial_add n a b, List.flatMap_assoc]
    rfl

/-! ## 2. The search misses nothing -/

/-- The chosen elements remain in the filtered lists. -/
theorem filter_keep (s : Nat) {sel : List Nat} {rest : List (List Nat)}
    (h : List.Forall₂ (fun s' C => s' ∈ C) sel rest) :
    (∀ a ∈ sel, s &&& a = 0) →
    List.Forall₂ (fun s' C => s' ∈ C) sel
      (rest.map (fun L => L.filter (fun u => Nat.beq (s &&& u) 0))) := by
  induction h with
  | nil => intro _; exact List.Forall₂.nil
  | cons hx _ ih =>
    intro hs
    refine List.Forall₂.cons (List.mem_filter.2 ⟨hx, ?_⟩)
      (ih fun a ha => hs a (List.mem_cons_of_mem _ ha))
    rw [hs _ List.mem_cons_self]; rfl

/-- Lists each of which contains a chosen element are not empty. -/
theorem non_empty {sel : List Nat} {L : List (List Nat)}
    (h : List.Forall₂ (fun s' C => s' ∈ C) sel L) : L.all (fun C => !C.isEmpty) = true := by
  induction h with
  | nil => rfl
  | @cons a C _ _ hx _ ih =>
    have hne : C ≠ [] := List.ne_nil_of_mem hx
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨by cases C <;> simp_all, ih⟩

/-- If a suitable choice exists, `search` answers `true`. -/
theorem search_complete : ∀ (k : Nat) (cands : List (List Nat)) (sel : List Nat),
    List.Forall₂ (fun s C => s ∈ C) sel cands → sel.Pairwise (fun a b => a &&& b = 0) →
    search k cands = true
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, _ => rfl
  | k + 1, C :: rest, sel, h, hp => by
    cases h with
    | @cons s _ sel' _ hs hrest =>
      rw [List.pairwise_cons] at hp
      have hF := filter_keep s hrest hp.1
      simp only [search, List.any_eq_true, Bool.and_eq_true]
      exact ⟨s, hs, non_empty hF, search_complete k _ sel' hF hp.2⟩

/-! ## 3. The list of placements is complete -/

/-- `g` places one queen per row (row l, column g l) on the n × n board,
pairwise non-attacking. -/
def Placement (n : Nat) (g : Nat → Nat) : Prop :=
  (∀ l, l < n → g l < n) ∧
  ∀ l l', l < l' → l' < n → g l ≠ g l' ∧ g l + (l' - l) ≠ g l' ∧ g l' + (l' - l) ≠ g l

/-- The columns of the first `k` rows, the most recent first. -/
def prefixOf (g : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => g k :: prefixOf g k

theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem compatible_prefix (g : Nat → Nat) (c : Nat) : ∀ (k d : Nat),
    (∀ i, i < k → g i ≠ c ∧ g i + (d + (k - 1 - i)) ≠ c ∧ c + (d + (k - 1 - i)) ≠ g i) →
    compatible (prefixOf g k) c d = true
  | 0, _, _ => rfl
  | k + 1, d, h => by
    have hk := h k (by omega)
    have e : d + (k + 1 - 1 - k) = d := by omega
    rw [e] at hk
    have ih := compatible_prefix g c k (d + 1) (fun i hi => by
      have := h i (by omega)
      have e' : d + (k + 1 - 1 - i) = d + 1 + (k - 1 - i) := by omega
      rw [e'] at this
      exact this)
    simp [prefixOf, compatible, ih, beq_false hk.1, beq_false hk.2.1, beq_false hk.2.2]

/-- Every placement appears in the list. -/
theorem prefix_mem {n : Nat} {g : Nat → Nat} (hg : Placement n g) :
    ∀ k, k ≤ n → prefixOf g k ∈ partials n k
  | 0, _ => by simp [prefixOf, partials]
  | k + 1, hk => by
    have ih := prefix_mem hg k (by omega)
    simp only [prefixOf, partials, List.mem_flatMap]
    refine ⟨prefixOf g k, ih, ?_⟩
    simp only [extensions, List.mem_filterMap, List.mem_range]
    refine ⟨g k, hg.1 k (by omega), ?_⟩
    have hc : compatible (prefixOf g k) (g k) 1 = true :=
      compatible_prefix g (g k) k 1 (fun i hi => by
        have := hg.2 i k hi (by omega)
        have e : 1 + (k - 1 - i) = k - i := by omega
        rw [e]
        exact this)
    simp [hc]

/-! ## 4. Disjoint placements, disjoint masks -/

theorem bits_disjoint {n a b A B : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (hAB : A &&& B = 0) : (2 ^ a + 2 ^ n * A) &&& (2 ^ b + 2 ^ n * B) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have pa : 2 ^ a < 2 ^ n := Nat.pow_lt_pow_right (by decide) ha
  have pb : 2 ^ b < 2 ^ n := Nat.pow_lt_pow_right (by decide) hb
  rw [Nat.testBit_and, Nat.add_comm (2 ^ a), Nat.add_comm (2 ^ b),
    Nat.testBit_two_pow_mul_add A pa, Nat.testBit_two_pow_mul_add B pb, Nat.zero_testBit]
  by_cases hi : i < n
  · simp only [hi, ↓reduceIte, Nat.testBit_two_pow]
    by_cases h1 : a = i
    · have h2 : ¬ b = i := fun h => hab (h1.trans h.symm)
      simp [h2]
    · simp [h1]
  · simp only [hi, ↓reduceIte]
    rw [← Nat.testBit_and, hAB, Nat.zero_testBit]

theorem mask_disjoint (n : Nat) {s s' : List Nat}
    (h : List.Forall₂ (fun a b => a ≠ b ∧ a < n ∧ b < n) s s') :
    mask n s &&& mask n s' = 0 := by
  induction h with
  | nil => simp [mask]
  | cons hx _ ih => exact bits_disjoint hx.2.1 hx.2.2 hx.1 ih

/-- Two placements that share no cell have disjoint masks. -/
theorem mask_prefix_disjoint {n : Nat} {g g' : Nat → Nat} :
    ∀ k, (∀ l, l < k → g l ≠ g' l ∧ g l < n ∧ g' l < n) →
    mask n (prefixOf g k) &&& mask n (prefixOf g' k) = 0 := by
  intro k h
  apply mask_disjoint
  induction k with
  | zero => exact List.Forall₂.nil
  | succ k ih =>
    exact List.Forall₂.cons (h k (by omega)) (ih fun l hl => h l (by omega))

/-! ## 5. The theorem -/

open Function in
/-- **If the search fails, the board is not colourable.** -/
theorem not_colourable_of_search (n : Nat) (h : search n (candidates n) = false) :
    ¬ Colourable n := by
  rintro ⟨f, hf⟩
  -- each row is a bijection from the columns to the colours
  have hinj : ∀ l : Fin n, Injective (f l) := by
    intro l c c' hcc
    by_contra hne
    exact hf l c l c' ⟨Or.inr (fun e => hne (Fin.ext e)), Or.inl rfl⟩ hcc
  have hbij : ∀ l : Fin n, Bijective (f l) := fun l => Finite.injective_iff_bijective.1 (hinj l)
  -- col l k: the column of the colour k in the row l
  let col : Fin n → Fin n → Fin n := fun l k => (Equiv.ofBijective (f l) (hbij l)).symm k
  have hcol : ∀ l k, f l (col l k) = k := fun l k =>
    (Equiv.ofBijective (f l) (hbij l)).apply_symm_apply k
  have hcol' : ∀ l c, col l (f l c) = c := fun l c =>
    (Equiv.ofBijective (f l) (hbij l)).symm_apply_apply c
  -- G k: the placement of the colour k
  let G : Fin n → Nat → Nat := fun k l => if hl : l < n then (col ⟨l, hl⟩ k : Nat) else 0
  have hG : ∀ k (l : Nat) (hl : l < n), G k l = (col ⟨l, hl⟩ k : Nat) := by
    intro k l hl; simp only [G, hl, ↓reduceDIte]
  have hplace : ∀ k, Placement n (G k) := by
    intro k
    refine ⟨fun l hl => by rw [hG k l hl]; exact (col ⟨l, hl⟩ k).isLt, ?_⟩
    intro l l' hll hl'
    have hl : l < n := by omega
    rw [hG k l hl, hG k l' hl']
    have hattack : ∀ (hv : attack l (col ⟨l, hl⟩ k) l' (col ⟨l', hl'⟩ k)), False := by
      intro hv
      exact hf ⟨l, hl⟩ (col ⟨l, hl⟩ k) ⟨l', hl'⟩ (col ⟨l', hl'⟩ k) hv
        ((hcol ⟨l, hl⟩ k).trans (hcol ⟨l', hl'⟩ k).symm)
    refine ⟨fun e => hattack ⟨Or.inl (by omega), Or.inr (Or.inl e)⟩,
      fun e => hattack ⟨Or.inl (by omega), Or.inr (Or.inr (Or.inl (by omega)))⟩,
      fun e => hattack ⟨Or.inl (by omega), Or.inr (Or.inr (Or.inr (by omega)))⟩⟩
  -- two different colours: disjoint placements
  have hdisj : ∀ k k' : Fin n, k ≠ k' →
      mask n (prefixOf (G k) n) &&& mask n (prefixOf (G k') n) = 0 := by
    intro k k' hkk
    apply mask_prefix_disjoint
    intro l hl
    refine ⟨?_, (hplace k).1 l hl, (hplace k').1 l hl⟩
    rw [hG k l hl, hG k' l hl]
    intro e
    have e' : col ⟨l, hl⟩ k = col ⟨l, hl⟩ k' := Fin.ext e
    exact hkk ((hcol ⟨l, hl⟩ k).symm.trans ((congrArg (f ⟨l, hl⟩) e').trans (hcol ⟨l, hl⟩ k')))
  -- n = 0: the search answers `true`
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [search] at h
  -- the colour of the cell (n − 1, j)
  let K : Nat → Fin n := fun j => if hj : j < n then f ⟨n - 1, by omega⟩ ⟨j, hj⟩ else ⟨0, hn⟩
  have hK : ∀ (j : Nat) (hj : j < n), K j = f ⟨n - 1, by omega⟩ ⟨j, hj⟩ := by
    intro j hj; simp only [K, hj, ↓reduceDIte]
  let sel : List Nat := (List.range n).map (fun j => mask n (prefixOf (G (K j)) n))
  have h1 : List.Forall₂ (fun s C => s ∈ C) sel (candidates n) := by
    simp only [sel, candidates]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro j hj
    rw [List.mem_range] at hj
    refine List.mem_map.2 ⟨prefixOf (G (K j)) n, List.mem_filter.2 ⟨prefix_mem (hplace _) n le_rfl, ?_⟩, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : G (K j) m = j := by
      rw [hG (K j) m (by omega), hK j hj]
      have := hcol' ⟨m, by omega⟩ ⟨j, hj⟩
      simp only [Nat.add_sub_cancel] at *
      rw [this]
    simp [prefixOf, this]
  have h2 : sel.Pairwise (fun a b => a &&& b = 0) := by
    simp only [sel]
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := n))
    intro j j' hj hj' hlt
    rw [List.mem_range] at hj hj'
    apply hdisj
    rw [hK j hj, hK j' hj']
    intro e
    have := hinj _ e
    simp only [Fin.mk.injEq] at this
    omega
  rw [search_complete n _ sel h1 h2] at h
  exact Bool.noConfusion h

end Queens.Search
