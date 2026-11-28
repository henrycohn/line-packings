module

public import LinePackings.Geometry.Spherical.ProjectiveCubeBounds

/-! # Packed pair subdivisions for a fixed family of isolated-line cells -/

@[expose] public section
namespace LinePackings.ProjectiveCube
open RankThreeGram ScaledIntervals

def Cell.normalizedBox (c : Cell) : Option Vec := do
  let n ← ScaledIntervals.root (normBox c.box)
  if 0 < n.1 then return fun k => ScaledGramReplay.quotient (c.box k) n else none

theorem Cell.normalized_mem {c : Cell} {z : Space 3} (hz : c.Locates z) {b : Vec}
    (hb : c.normalizedBox = some b) : b.Encloses z := by
  obtain ⟨p,hp,hq,he⟩ := hz
  have hraw := c.encloses_raw hp hq
  unfold normalizedBox at hb
  obtain ⟨n,hn,heq⟩ := Option.bind_eq_some_iff.mp hb
  split at heq
  next hpos =>
    obtain rfl := Option.some.inj heq
    have hroot := mem_root hn (norm_mem hraw) (sq_nonneg _)
    rw [Real.sqrt_sq (norm_nonneg _)] at hroot
    intro k
    rw [he]
    change Contains _ (‖raw c.axis p‖⁻¹ * raw c.axis p k)
    rw [← div_eq_inv_mul]
    simpa only [Contains,ScaledCircleSeed.interval_quotient] using
      CircleEnclosures.mem_divInterval (hraw k) hroot (value_zero ▸ value_lt.mpr hpos)
  next => contradiction

def Cell.inside (c : Cell) (site : Vec) : Bool := c.normalizedBox.any fun b =>
  decide (∀ k, (site k).1 ≤ (b k).1 ∧ (b k).2 ≤ (site k).2)

theorem Cell.enclosed_in_site {c : Cell} {x : Space 3} (h : c.Locates x) {s : Vec}
    (hv : c.inside s = true) : s.Encloses x := by
  cases hb : c.normalizedBox with
  | none => simp only [inside,hb,Option.any_none,Bool.false_eq_true] at hv
  | some b =>
    have hr : ∀ k, (s k).1 ≤ (b k).1 ∧ (b k).2 ≤ (s k).2 := by
      simpa only [inside,hb,Option.any_some,decide_eq_true_eq] using hv
    intro k
    exact RationalBounds.weaken (c.normalized_mem h hb k) (value_le.mpr (hr k).1) (value_le.mpr (hr k).2)

structure Table (N M : ℕ) where
  core : Fin N → Vec
  sites : Fin M → Vec
  pairs : List (Fin M × Fin M)
  limit : ℤ

variable {N M : ℕ}

def Table.Compatible (t : Table N M) (x y : Space 3) : Prop :=
  (∀ i, ∃ z, (t.core i).Encloses z ∧ |inner ℝ z x| < (value t.limit : ℝ) ∧
    |inner ℝ z y| < (value t.limit : ℝ)) ∧ |inner ℝ x y| ≤ (value t.limit : ℝ)

def Table.Matched (t : Table N M) (x y : Space 3) : Prop := ∃ pair ∈ t.pairs,
  (t.sites pair.1).Encloses x ∧ (t.sites pair.2).Encloses y

def Table.Covers (t : Table N M) (a b : Cell) : Prop := ∀ x y : Space 3,
  a.Locates x → b.Locates y → t.Compatible x y → t.Matched x y

def Table.leaf (t : Table N M) (tag : ℕ) (a b : Cell) : Bool :=
  if h : tag < N then rejectsCore a (t.core ⟨tag,h⟩) (t.limit,t.limit)
  else if _h : tag < 2*N then
    if ha : tag-N < N then rejectsCore b (t.core ⟨tag-N,ha⟩) (t.limit,t.limit) else false
  else if tag = 2*N then rejectsPair a b (t.limit,t.limit)
  else (t.pairs[tag-(2*N+1)]?).any fun p => a.inside (t.sites p.1) && b.inside (t.sites p.2)

theorem Table.leaf_sound {t : Table N M} {tag : ℕ} {a b : Cell} (h : t.leaf tag a b = true) : t.Covers a b := by
  intro x y hx hy hg
  have hc : Contains (t.limit,t.limit) (value t.limit : ℝ) := ⟨le_rfl,le_rfl⟩
  unfold leaf at h
  split at h
  next hi =>
    obtain ⟨z,hz,hs,_⟩ := hg.1 ⟨tag,hi⟩
    exact False.elim (a.core_impossible hx hz hc hs h)
  next =>
    split at h
    next =>
      split at h
      next hi =>
        obtain ⟨z,hz,_,hs⟩ := hg.1 ⟨tag-N,hi⟩
        exact False.elim (b.core_impossible hy hz hc hs h)
      next => contradiction
    next =>
      split at h
      next => exact False.elim (Cell.pair_impossible hx hy hc hg.2 h)
      next =>
        cases hp : t.pairs[tag-(2*N+1)]? with
        | none => simp only [hp,Option.any_none,Bool.false_eq_true] at h
        | some p =>
          have hh : a.inside (t.sites p.1) = true ∧ b.inside (t.sites p.2) = true := by
            simpa only [hp,Option.any_some,Bool.and_eq_true_iff] using h
          exact ⟨p,List.mem_of_getElem? hp,a.enclosed_in_site hx hh.1,b.enclosed_in_site hy hh.2⟩

def Cell.width (c : Cell) : ℤ := max (c.first.2-c.first.1) (c.second.2-c.second.1)
def Cell.vertical (c : Cell) : Bool := decide (c.first.2-c.first.1 < c.second.2-c.second.1)
def Cell.middle (c : Cell) : ℤ :=
  let e := if c.vertical then c.second else c.first
  (e.1+e.2)/2
def Cell.half (c : Cell) (rightSide : Bool) : Cell :=
  if rightSide then c.right c.vertical c.middle else c.left c.vertical c.middle

def child (a b : Cell) (rightSide : Bool) : Cell × Cell :=
  if b.width ≤ a.width then (a.half rightSide,b) else (a,b.half rightSide)

theorem Table.covers_split {t : Table N M} {a b : Cell}
    (hl : t.Covers (child a b false).1 (child a b false).2)
    (hr : t.Covers (child a b true).1 (child a b true).2) : t.Covers a b := by
  intro x y hx hy hc
  by_cases h : b.width ≤ a.width
  · simp only [child,h,ite_true,Cell.half,Bool.false_eq_true,ite_false] at hl
    simp only [child,h,ite_true,Cell.half] at hr
    rcases Cell.split_covers hx a.vertical a.middle with ha | ha
    · exact hl x y ha hy hc
    · exact hr x y ha hy hc
  · simp only [child,h,ite_false,Cell.half,Bool.false_eq_true] at hl
    simp only [child,h,ite_false,Cell.half,ite_true] at hr
    rcases Cell.split_covers hy b.vertical b.middle with hb | hb
    · exact hl x y hx hb hc
    · exact hr x y hx hb hc

/-- A five-bit token of 31 splits the widest cell. All other tokens name
the blocking core vector, the pair-separation test, or a declared site pair. -/
def Table.read (t : Table N M) : ℕ → ℕ → Cell → Cell → Option ℕ
  | 0, _, _, _ => none
  | n+1, code, a, b =>
    let rest := code >>> 5
    if code % 32 = 31 then do
      let l := child a b false
      let r := child a b true
      let tail ← t.read n rest l.1 l.2
      t.read n tail r.1 r.2
    else if t.leaf (code%32) a b then some rest else none

theorem Table.covers_of_read {t : Table N M} {n code rest : ℕ} {a b : Cell}
    (h : t.read n code a b = some rest) : t.Covers a b := by
  induction n generalizing code rest a b with
  | zero => contradiction
  | succ n ih =>
    rw [read] at h
    dsimp only at h
    split at h
    next =>
      obtain ⟨more,hl,hr⟩ := Option.bind_eq_some_iff.mp h
      exact t.covers_split (ih hl) (ih hr)
    next =>
      split at h
      next good => exact t.leaf_sound good
      next => contradiction

theorem Table.covers_swap {t : Table N M}
    (hs : ∀ p ∈ t.pairs, (p.2,p.1) ∈ t.pairs) {a b : Cell} (h : t.Covers a b) : t.Covers b a := by
  intro x y hx hy hc
  have swap : t.Compatible y x := by
    refine ⟨fun i => ?_,by simpa only [real_inner_comm y x] using hc.2⟩
    obtain ⟨z,hz,hx,hy⟩ := hc.1 i
    exact ⟨z,hz,hy,hx⟩
  obtain ⟨p,hp,hy',hx'⟩ := h y x hy hx swap
  exact ⟨(p.2,p.1),hs p hp,hx',hy'⟩

end LinePackings.ProjectiveCube
