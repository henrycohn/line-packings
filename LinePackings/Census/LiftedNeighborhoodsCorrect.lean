module

public import LinePackings.Census.LiftedNeighborhoods

/-! # Correctness of incremental closed neighborhoods -/

public section

namespace LinePackings.Census

namespace MaskRows

@[simp] theorem width_addToRow (rows : MaskRows) (i mask : ℕ) :
    (rows.addToRow i mask).width = rows.width := rfl

theorem testBit_row (rows : MaskRows) (i j : ℕ) :
    (rows.row i).testBit j = (decide (j < rows.width) &&
      rows.bits.testBit (rows.width * i + j)) := by
  simp only [row, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem testBit_addToRow (rows : MaskRows) {i j k mask : ℕ} (hj : j < rows.width) :
    ((rows.addToRow k mask).row i).testBit j =
      ((rows.row i).testBit j || (decide (i = k) && mask.testBit j)) := by
  rw [testBit_row, testBit_row]
  simp only [hj, decide_true, Bool.true_and, addToRow, Nat.testBit_or]
  congr 1
  simp only [Nat.testBit_shiftLeft, Nat.shiftLeft_eq 1, Nat.one_mul, Nat.testBit_mod_two_pow]
  rcases Nat.lt_trichotomy i k with hik | rfl | hki
  · have h := Nat.mul_le_mul_left rows.width (Nat.succ_le_of_lt hik)
    rw [Nat.mul_succ] at h
    have h' : ¬ rows.width * k ≤ rows.width * i + j := by omega
    simp [h', Nat.ne_of_lt hik]
  · simp [hj]
  · have h := Nat.mul_le_mul_left rows.width (Nat.succ_le_of_lt hki)
    rw [Nat.mul_succ] at h
    have h' : ¬ rows.width * i + j - rows.width * k < rows.width := by omega
    simp [h', (Nat.ne_of_lt hki).symm]

end MaskRows

namespace LiftedNeighborhoods

@[expose] def Has (rows : MaskRows) (i j : ℕ) : Prop :=
  (rows.row i).testBit j = true

theorem has_addToRow {rows : MaskRows} {i j k mask : ℕ} (hj : j < rows.width) :
    Has (rows.addToRow k mask) i j ↔ Has rows i j ∨ (i = k ∧ mask.testBit j = true) := by
  simp only [Has, MaskRows.testBit_addToRow rows hj, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]

theorem testBit_singleton (i j : ℕ) : (singleton i).testBit j = decide (i = j) := by
  simp only [singleton, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private theorem width_fold_attach (indices : List ℕ) (rows : MaskRows) (i mask : ℕ) :
    (indices.foldl (fun rows j =>
      if mask.testBit j then rows.addToRow j (singleton i) else rows) rows).width =
      rows.width := by
  induction indices generalizing rows with
  | nil => rfl
  | cons j indices ih =>
    rw [List.foldl_cons, ih]
    split <;> rfl

private theorem has_fold_attach (indices : List ℕ) (rows : MaskRows)
    (i mask x : ℕ) {y : ℕ} (hy : y < rows.width) :
    Has (indices.foldl (fun rows j =>
      if mask.testBit j then rows.addToRow j (singleton i) else rows) rows) x y ↔
      Has rows x y ∨ (x ∈ indices ∧ mask.testBit x = true ∧ i = y) := by
  induction indices generalizing rows with
  | nil => simp
  | cons j indices ih =>
    rw [List.foldl_cons]
    by_cases hj : mask.testBit j = true
    · rw [ite_eq_left hj, ih (rows.addToRow j (singleton i)) (by simpa only [MaskRows.width_addToRow]),
        has_addToRow hy, testBit_singleton]
      simp only [List.mem_cons, decide_eq_true_eq]
      grind
    · rw [ite_eq_right hj, ih rows hy]
      simp only [List.mem_cons]
      grind

@[simp] theorem width_addToNeighbors (rows : MaskRows) (i mask : ℕ) :
    (addToNeighbors rows i mask).width = rows.width :=
  width_fold_attach _ _ _ _

theorem has_addToNeighbors {rows : MaskRows} {i mask x y : ℕ}
    (hx : x < rows.width) (hy : y < rows.width) :
    Has (addToNeighbors rows i mask) x y ↔
      Has rows x y ∨ (x = i ∧ mask.testBit y = true) ∨ (y = i ∧ mask.testBit x = true) := by
  rw [addToNeighbors, has_fold_attach _ (rows.addToRow i mask) _ _ _
    (by simpa only [MaskRows.width_addToRow]), has_addToRow hy]
  simp only [List.mem_range.mpr hx, true_and]
  grind

private theorem width_fold_diagonal (indices : List ℕ) (rows : MaskRows) :
    (indices.foldl (fun rows i => rows.addToRow i (singleton i)) rows).width =
      rows.width := by
  induction indices generalizing rows with
  | nil => rfl
  | cons i indices ih => rw [List.foldl_cons, ih, MaskRows.width_addToRow]

private theorem has_fold_diagonal (indices : List ℕ) (rows : MaskRows) (x : ℕ)
    {y : ℕ} (hy : y < rows.width) :
    Has (indices.foldl (fun rows i => rows.addToRow i (singleton i)) rows) x y ↔
      Has rows x y ∨ (x ∈ indices ∧ x = y) := by
  induction indices generalizing rows with
  | nil => simp
  | cons j indices ih =>
    rw [List.foldl_cons, ih (rows.addToRow j (singleton j)) (by simpa only [MaskRows.width_addToRow]),
      has_addToRow hy, testBit_singleton]
    simp only [List.mem_cons, decide_eq_true_eq]
    grind

/-- The one-step rows model a closed relation, and the two-step rows model
its composition with itself on the same finite vertex set. -/
structure Models (graph : LiftedNeighborhoods) (size : ℕ) (adj : ℕ → ℕ → Prop) : Prop where
  width_one : graph.one.width = size
  width_two : graph.two.width = size
  one {x y : ℕ} : x < size → y < size → (Has graph.one x y ↔ adj x y)
  two {x y : ℕ} : x < size → y < size →
    (Has graph.two x y ↔ ∃ z < size, adj x z ∧ adj z y)

theorem models_empty (size : ℕ) : Models (empty size) size Eq := by
  have width : (empty size).one.width = size := width_fold_diagonal _ _
  have diag (x y : ℕ) (hx : x < size) (hy : y < size) : Has (empty size).one x y ↔ x = y := by
    unfold empty
    rw [has_fold_diagonal _ _ _ hy]
    simp [Has, MaskRows.testBit_row, hx]
  refine ⟨width, width, fun hx hy => diag _ _ hx hy, ?_⟩
  intro x y hx hy
  change Has (empty size).one x y ↔ ∃ z < size, x = z ∧ z = y
  rw [diag x y hx hy]
  exact ⟨fun h => ⟨x, hx, rfl, h⟩, fun ⟨_, _, h₁, h₂⟩ => h₁.trans h₂⟩

@[expose] def withEdge (adj : ℕ → ℕ → Prop) (a b x y : ℕ) : Prop :=
  adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem withEdge_symmetric {adj : ℕ → ℕ → Prop} (hs : ∀ ⦃x y⦄, adj x y → adj y x)
    (a b : ℕ) : ∀ ⦃x y⦄, withEdge adj a b x y → withEdge adj a b y x := by
  intro x y h
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (hs h)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

private theorem two_withEdge {adj : ℕ → ℕ → Prop} {size a b x y : ℕ}
    (hr : ∀ v < size, adj v v) (hs : ∀ ⦃x y⦄, adj x y → adj y x)
    (ha : a < size) (hb : b < size) (hx : x < size) :
    (∃ z < size, withEdge adj a b x z ∧ withEdge adj a b z y) ↔
      (∃ z < size, adj x z ∧ adj z y) ∨
        (x = b ∧ adj a y) ∨ (y = b ∧ adj a x) ∨
        (x = a ∧ adj b y) ∨ (y = a ∧ adj b x) := by
  constructor
  · rintro ⟨z, hz, h₁, h₂⟩
    have old_of_eq (h : x = y) : ∃ z < size, adj x z ∧ adj z y :=
      ⟨x, hx, hr x hx, h ▸ hr x hx⟩
    rcases h₁ with h₁ | ⟨hxa, hzb⟩ | ⟨hxb, hza⟩
    · rcases h₂ with h₂ | ⟨hza, hyb⟩ | ⟨hzb, hya⟩
      · exact Or.inl ⟨z, hz, h₁, h₂⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hyb, hza ▸ hs h₁⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hya, hzb ▸ hs h₁⟩)))
    · rcases h₂ with h₂ | ⟨hza, hyb⟩ | ⟨_, hya⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hxa, hzb ▸ h₂⟩)))
      · exact Or.inl (old_of_eq (hxa.trans (hza.symm.trans (hzb.trans hyb.symm))))
      · exact Or.inl (old_of_eq (hxa.trans hya.symm))
    · rcases h₂ with h₂ | ⟨_, hyb⟩ | ⟨hzb, hya⟩
      · exact Or.inr (Or.inl ⟨hxb, hza ▸ h₂⟩)
      · exact Or.inl (old_of_eq (hxb.trans hyb.symm))
      · exact Or.inl (old_of_eq (hxb.trans (hzb.symm.trans (hza.trans hya.symm))))
  · rintro (⟨z, hz, h₁, h₂⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨z, hz, Or.inl h₁, Or.inl h₂⟩
    · exact ⟨a, ha, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl h⟩
    · exact ⟨a, ha, Or.inl (hs h), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨b, hb, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl h⟩
    · exact ⟨b, hb, Or.inl (hs h), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

theorem Models.insert_lifted {graph : LiftedNeighborhoods} {size : ℕ}
    {adj : ℕ → ℕ → Prop} (h : Models graph size adj) (hr : ∀ v < size, adj v v)
    (hs : ∀ ⦃x y⦄, adj x y → adj y x) {a b : ℕ} (ha : a < size) (hb : b < size) :
    Models (graph.insertLifted a b) size (withEdge adj a b) := by
  refine ⟨h.width_one, by simpa only [insertLifted, width_addToNeighbors] using h.width_two,
    ?_, ?_⟩
  · intro x y hx hy
    have hy' : y < graph.one.width := h.width_one ▸ hy
    rw [insertLifted, has_addToRow (by simpa only [MaskRows.width_addToRow] using hy'),
      has_addToRow hy', h.one hx hy]
    simp only [testBit_singleton, decide_eq_true_eq, withEdge]
    grind
  · intro x y hx hy
    have hx' : x < graph.two.width := h.width_two ▸ hx
    have hy' : y < graph.two.width := h.width_two ▸ hy
    rw [insertLifted, has_addToNeighbors (by simpa only [width_addToNeighbors] using hx')
      (by simpa only [width_addToNeighbors] using hy'), has_addToNeighbors hx' hy',
      h.two hx hy, two_withEdge hr hs ha hb hx]
    change
      ((∃ z < size, adj x z ∧ adj z y) ∨
        (x = b ∧ Has graph.one a y) ∨ (y = b ∧ Has graph.one a x)) ∨
          (x = a ∧ Has graph.one b y) ∨ (y = a ∧ Has graph.one b x) ↔ _
    rw [h.one ha hy, h.one ha hx, h.one hb hy, h.one hb hx]
    grind

/-- A walk in the closed relation may stay in place to fill unused steps. -/
@[expose] def Walk (adj : ℕ → ℕ → Prop) (size : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, x, y => x = y
  | d + 1, x, y => ∃ z < size, Walk adj size d x z ∧ adj z y

theorem walk_one {adj : ℕ → ℕ → Prop} {size x y : ℕ} (hx : x < size) :
    Walk adj size 1 x y ↔ adj x y := by
  change (∃ z < size, x = z ∧ adj z y) ↔ adj x y
  exact ⟨fun ⟨_, _, rfl, h⟩ => h, fun h => ⟨x, hx, rfl, h⟩⟩

theorem walk_add {adj : ℕ → ℕ → Prop} {size x y : ℕ} (d e : ℕ) (hy : y < size) :
    Walk adj size (d + e) x y ↔
      ∃ z < size, Walk adj size d x z ∧ Walk adj size e z y := by
  induction e generalizing y with
  | zero =>
    exact ⟨fun h => ⟨y, hy, h, rfl⟩,
      fun ⟨z, _, h, hzy⟩ => (show z = y from hzy) ▸ h⟩
  | succ e ih =>
    constructor
    · rintro ⟨w, hw, hp, hyw⟩
      obtain ⟨z, hz, hd, he⟩ := (ih hw).mp hp
      exact ⟨z, hz, hd, w, hw, he, hyw⟩
    · rintro ⟨z, hz, hd, w, hw, he, hyw⟩
      exact ⟨w, hw, (ih hw).mpr ⟨z, hz, hd, he⟩, hyw⟩

theorem walk_reverse {adj : ℕ → ℕ → Prop} {size x y d : ℕ}
    (hs : ∀ ⦃x y⦄, adj x y → adj y x) (hx : x < size) (hy : y < size)
    (h : Walk adj size d x y) : Walk adj size d y x := by
  induction d generalizing x y with
  | zero => exact Eq.symm h
  | succ d ih =>
    obtain ⟨z, hz, hw, he⟩ := h
    have h' := (walk_add 1 d hx).mpr ⟨z, hz, (walk_one hy).mpr (hs he), ih hx hz hw⟩
    simpa only [Nat.add_comm 1 d] using h'

private theorem has_expand_fold (rows : MaskRows) (mask : ℕ) (indices : List ℕ)
    (seed y : ℕ) :
    (indices.foldl (fun next j => if mask.testBit j then next ||| rows.row j else next)
      seed).testBit y = true ↔ seed.testBit y = true ∨
        ∃ j ∈ indices, mask.testBit j = true ∧ Has rows j y := by
  induction indices generalizing seed with
  | nil => simp
  | cons j indices ih =>
    rw [List.foldl_cons]
    by_cases hj : mask.testBit j = true
    · rw [ite_eq_left hj, ih, Nat.testBit_or, Bool.or_eq_true]
      simp only [Has, List.mem_cons]
      grind
    · rw [ite_eq_right hj, ih]
      simp only [List.mem_cons]
      grind

theorem testBit_expand (rows : MaskRows) (mask y : ℕ) :
    (expand rows mask).testBit y = true ↔
      ∃ j < rows.width, mask.testBit j = true ∧ Has rows j y := by
  simp only [expand, has_expand_fold, Nat.zero_testBit, Bool.false_eq_true, false_or,
    List.mem_range]

private theorem intersect_ne_zero (rows other : MaskRows) (x y : ℕ) :
    (rows.row x &&& other.row y) ≠ 0 ↔
      ∃ z < rows.width, Has rows x z ∧ Has other y z := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true] at hz
    have hbound : z < rows.width := by
      have hp := hz.1
      rw [MaskRows.testBit_row, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1
    exact ⟨z, hbound, hz.1, hz.2⟩
  · rintro ⟨z, _, hx, hy⟩ hn
    have hh : (rows.row x &&& other.row y).testBit z = true := by
      rw [Nat.testBit_and, hx, hy]
      rfl
    simp only [hn, Nat.zero_testBit, Bool.false_eq_true] at hh

private theorem Models.walk_two {graph : LiftedNeighborhoods} {size x y : ℕ}
    {adj : ℕ → ℕ → Prop} (h : Models graph size adj) (hx : x < size) (hy : y < size) :
    Has graph.two x y ↔ Walk adj size 2 x y := by
  change Has graph.two x y ↔ ∃ z < size, Walk adj size 1 x z ∧ adj z y
  simp only [h.two hx hy, walk_one hx]

private theorem Models.walk_expand {graph : LiftedNeighborhoods} {size x : ℕ}
    {adj : ℕ → ℕ → Prop} (h : Models graph size adj) (hx : x < size) (d : ℕ) :
    ∀ {y}, y < size →
      ((Nat.repeat (expand graph.one) d (graph.two.row x)).testBit y = true ↔
        Walk adj size (2 + d) x y) := by
  induction d with
  | zero => exact fun {y} hy => h.walk_two hx hy
  | succ d ih =>
    intro y hy
    unfold Nat.repeat
    rw [testBit_expand, h.width_one]
    change (∃ z < size, _ ∧ Has graph.one z y) ↔
      ∃ z < size, Walk adj size (2 + d) x z ∧ adj z y
    exact exists_congr (fun z => and_congr_right (fun hz => and_congr (ih hz) (h.one hz hy)))

private theorem Models.walk_intersect {graph : LiftedNeighborhoods} {size x y : ℕ}
    {adj : ℕ → ℕ → Prop} (h : Models graph size adj)
    (hs : ∀ ⦃x y⦄, adj x y → adj y x) (hx : x < size) (hy : y < size)
    (rows : MaskRows) (d : ℕ)
    (hr : ∀ z < size, Has rows y z ↔ Walk adj size d y z) :
    (graph.two.row x &&& rows.row y) ≠ 0 ↔ Walk adj size (2 + d) x y := by
  rw [intersect_ne_zero, h.width_two, walk_add 2 d hy]
  exact exists_congr (fun z => and_congr_right (fun hz =>
    and_congr (h.walk_two hx hz) ((hr z hz).trans
      ⟨walk_reverse hs hy hz, walk_reverse hs hz hy⟩)))

/-- The specialized intersection tests and the longer breadth-first expansion
all compute the same bounded-walk predicate. -/
theorem Models.within_iff {graph : LiftedNeighborhoods} {size x y : ℕ}
    {adj : ℕ → ℕ → Prop} (h : Models graph size adj)
    (hs : ∀ ⦃x y⦄, adj x y → adj y x) (hx : x < size) (hy : y < size) (d : ℕ) :
    graph.within d x y = true ↔ Walk adj size d x y :=
  match d with
  | 0 => by simp only [within, Walk, beq_iff_eq]
  | 1 => (h.one hx hy).trans (walk_one hx).symm
  | 2 => by
    simp only [within, bne_iff_ne]
    rw [intersect_ne_zero, h.width_one]
    change (∃ z < size, Has graph.one x z ∧ Has graph.one y z) ↔
      ∃ z < size, Walk adj size 1 x z ∧ adj z y
    exact exists_congr fun z => and_congr_right fun hz => and_congr
      ((h.one hx hz).trans (walk_one hx).symm) ((h.one hy hz).trans ⟨fun h => hs h, fun h => hs h⟩)
  | 3 => by
    simp only [within, bne_iff_ne]
    exact h.walk_intersect hs hx hy graph.one 1
      (fun _ hz => (h.one hy hz).trans (walk_one hy).symm)
  | 4 => by
    simp only [within, bne_iff_ne]
    exact h.walk_intersect hs hx hy graph.two 2 (fun _ hz => h.walk_two hy hz)
  | d + 5 => by
    have hd : 2 + (d + 3) = d + 5 := by omega
    rw [within, ← hd]
    exact h.walk_expand hx (d + 3) hy

end LiftedNeighborhoods
end LinePackings.Census
