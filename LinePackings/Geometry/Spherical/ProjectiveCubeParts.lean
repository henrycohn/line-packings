module

public import LinePackings.Geometry.Spherical.ProjectiveCubeCover

/-! # Assembling independently verified product-square cuts -/

@[expose] public section
namespace LinePackings.ProjectiveCube

structure Part where
  first : Cell
  second : Cell
  depth : ℕ
  code : ℕ

def Part.check {N M : ℕ} (t : Table N M) (p : Part) : Bool :=
  t.read p.depth p.code p.first p.second == some 1

structure PartGroup {N M : ℕ} (t : Table N M) where
  parts : List Part
  checked : parts.all (Part.check t) = true

inductive Layout where
  | cut (index : ℕ)
  | split (left right : Layout)

variable {N M : ℕ} {t : Table N M}

def Layout.check (groups : Array (PartGroup t)) : Layout → Cell → Cell → Bool
  | .cut k,a,b => (groups[k/8]?).any fun g =>
    (g.parts[k%8]?).any fun p => decide (p.first = a ∧ p.second = b)
  | .split l r,a,b =>
    let first := child a b false
    let second := child a b true
    l.check groups first.1 first.2 && r.check groups second.1 second.2

theorem Layout.covers {groups : Array (PartGroup t)} (p : Layout) {a b : Cell}
    (h : p.check groups a b = true) : t.Covers a b := by
  induction p generalizing a b with
  | cut k =>
    cases hg : groups[k/8]? with
    | none => simp only [check,hg,Option.any_none,Bool.false_eq_true] at h
    | some g =>
      cases hp : g.parts[k%8]? with
      | none => simp only [check,hg,Option.any_some,hp,Option.any_none,Bool.false_eq_true] at h
      | some row =>
        have eqs : row.first = a ∧ row.second = b := by
          simpa only [check,hg,hp,Option.any_some,decide_eq_true_eq] using h
        have checked := List.all_eq_true.mp g.checked row (List.mem_of_getElem? hp)
        rw [← eqs.1,← eqs.2]
        exact t.covers_of_read (beq_iff_eq.mp checked)
  | split l r hl hr =>
    exact t.covers_split (hl (Bool.and_eq_true_iff.mp h).1) (hr (Bool.and_eq_true_iff.mp h).2)

end LinePackings.ProjectiveCube
