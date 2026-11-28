module

public import LinePackings.Certificates.Map.AngleStatement
public import Mathlib.LinearAlgebra.Matrix.Notation
import LinePackings.Certificates.Map.AngleSound
import Mathlib.Algebra.BigOperators.Fin

/-! # Faces and stars of the two terminal signed rotations -/

@[expose] public section
namespace LinePackings.Certificates.Terminal
open LinePackings.Certificates.Map

/-- Lifted darts of a spherical quadrilateral in boundary order. -/
abbrev Quad := Fin 4 → ℕ

/-- Projective corner between the incoming and outgoing lifted darts. -/
noncomputable def corner (q : Quad) (i : Fin 4) : ℕ := crn (q (i + 3)) (q i)

theorem corners_quad (q : Quad) :
    cornersOf (List.ofFn q) = [corner q 0, corner q 1, corner q 2, corner q 3] := by
  rfl

theorem face_of_check {t : ℕ} {f : List ℕ} (h : faceB t f = true) : Face t f :=
  faceB_true h

structure IsStar (t v : ℕ) (ds : List ℕ) : Prop where
  ne_empty : ds ≠ []
  nodup : ds.Nodup
  mem : ∀ d, d ∈ ds ↔ Dart t d ∧ d / 24 = v

/-- Every dart has an index below 288, so the bounded check in this test
exhausts every dart that could be missing. -/
noncomputable def checkStar (t v : ℕ) (ds : List ℕ) : Bool :=
  decide (ds ≠ [] ∧ ds.Nodup ∧ (∀ d ∈ ds, d < 288) ∧
    ∀ d : Fin 288, d.val ∈ ds ↔ dartB t d.val = true ∧ d.val / 24 = v)

theorem isStar_of_check {t v : ℕ} {ds : List ℕ} (h : checkStar t v ds = true) :
    IsStar t v ds := by
  obtain ⟨hne, hnd, hb, hm⟩ := of_decide_eq_true h
  refine ⟨hne, hnd, fun d => ?_⟩
  constructor
  · exact fun hd => (hm ⟨d, hb d hd⟩).mp hd
  · exact fun hd => (hm ⟨d, (dart_iff.mp hd.1).1⟩).mpr hd

theorem mem_iff_dart_of_bounded {t : ℕ} {ds : List ℕ}
    (hb : ∀ d ∈ ds, d < 288)
    (h : ∀ i : Fin 288, i.val ∈ ds ↔ dartB t i.val = true) (d : ℕ) :
    d ∈ ds ↔ Dart t d :=
  ⟨fun hd => (h ⟨d, hb d hd⟩).mp hd, fun hd => (h ⟨d, (dart_iff.mp hd).1⟩).mpr hd⟩

theorem AngleSat.sum_at_star {P : LinePackings.Certificates.Map.Par} {t : ℕ} {a : ℝ} {x : ℕ → ℝ}
    (h : AngleSat P t a x) {v : ℕ} {ds : List ℕ} (hs : IsStar t v ds) :
    (ds.map x).sum = 2 :=
  h.vertex v ds hs.ne_empty hs.nodup hs.mem

theorem AngleSat.opposite_corners {P : LinePackings.Certificates.Map.Par} {t : ℕ} {a : ℝ} {x : ℕ → ℝ}
    (h : AngleSat P t a x) (q : Quad) (hf : Face t (List.ofFn q)) :
    x (corner q 0) = x (corner q 2) ∧ x (corner q 1) = x (corner q 3) :=
  h.opp _ hf _ _ _ _ (corners_quad q)

/-- Relabelling a signed edge switches its sign at both endpoints. -/
def signedDart {n : ℕ} (u v : Fin n) (s : Bool) : ℕ := 24 * u.val + 2 * v.val + s.toNat

end LinePackings.Certificates.Terminal
