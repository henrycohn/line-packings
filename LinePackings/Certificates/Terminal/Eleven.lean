module

public import LinePackings.Certificates.Terminal.ElevenData
public import LinePackings.Certificates.Terminal.Faces
public import LinePackings.Census.PackedDisk.Tables.Order11
import Mathlib.Algebra.BigOperators.Fin

/-! # Pole and ring incidences in the eleven-line terminal row -/

@[expose] public section
namespace LinePackings.Certificates.Terminal.Eleven
open LinePackings.Certificates.Map
open Census.PackedDisk (entry tab11)

theorem entry_eq : entry tab11 index = row := by decide +kernel
theorem order_eq : nv row = 11 := by decide +kernel

def switched (u v : Fin 11) (negative : Bool) : ℕ :=
  signedDart u v ((flip u).xor ((flip v).xor negative))

theorem signed_edges : ∀ (i j : Fin 11) (s : Bool),
    dartB row (signedDart i j s) = true ↔ rotation.pattern i j = some s := by decide +kernel

theorem edges (i : Fin 5) :
    Dart row (switched pole (innerVertex i) false) ∧
    Dart row (switched (outerVertex i) (innerVertex i) false) ∧
    Dart row (switched (outerVertex i) (innerVertex (i+1)) false) ∧
    Dart row (switched (outerVertex i) (outerVertex (i+2)) true) := by
  exact (by decide +kernel : ∀ k : Fin 5,
    dartB row (switched pole (innerVertex k) false) = true ∧
    dartB row (switched (outerVertex k) (innerVertex k) false) = true ∧
    dartB row (switched (outerVertex k) (innerVertex (k+1)) false) = true ∧
    dartB row (switched (outerVertex k) (outerVertex (k+2)) true) = true) i

theorem pole_isFace (i : Fin 5) : Face row (List.ofFn (poleFace i)) :=
  face_of_check ((by decide +kernel : ∀ k : Fin 5, faceB row (List.ofFn (poleFace k)) = true) i)

theorem ring_isFace (i : Fin 5) : Face row (List.ofFn (ringFace i)) :=
  face_of_check ((by decide +kernel : ∀ k : Fin 5, faceB row (List.ofFn (ringFace k)) = true) i)

/-- Four corners, in the order of the vertex names used in the angle equations. -/
theorem pole_labels : ∀ i : Fin 5,
    (List.ofFn fun k => corner (poleFace i) k / 24) =
      [pole.val, (innerVertex i).val, (outerVertex i).val, (innerVertex (i+1)).val] := by
  decide +kernel

theorem ring_labels : ∀ i : Fin 5,
    (List.ofFn fun k => corner (ringFace i) k / 24) =
      [(innerVertex i).val, (outerVertex i).val, (outerVertex (i+2)).val, (outerVertex (i+4)).val] := by
  decide +kernel

noncomputable def allCorners : List ℕ :=
  ((List.ofFn fun i => cornersOf (List.ofFn (poleFace i))) ++
    (List.ofFn fun i => cornersOf (List.ofFn (ringFace i)))).flatten

theorem nodup_corners : allCorners.Nodup := by decide +kernel

theorem mem_corners_iff (d : ℕ) : d ∈ allCorners ↔ Dart row d :=
  mem_iff_dart_of_bounded (by decide +kernel) (by decide +kernel) d

noncomputable def poleStar := List.ofFn fun i => corner (poleFace i) 0
noncomputable def innerStar (i : Fin 5) :=
  [corner (poleFace (i+4)) 3, corner (poleFace i) 1, corner (ringFace i) 0]
noncomputable def outerStar (i : Fin 5) :=
  [corner (poleFace i) 2, corner (ringFace i) 1, corner (ringFace (i+1)) 3, corner (ringFace (i+3)) 2]

theorem pole_star : IsStar row pole.val poleStar := isStar_of_check (by decide +kernel)
theorem inner_star (i : Fin 5) : IsStar row (innerVertex i).val (innerStar i) :=
  isStar_of_check ((by decide +kernel : ∀ k, checkStar row (innerVertex k).val (innerStar k) = true) i)
theorem outer_star (i : Fin 5) : IsStar row (outerVertex i).val (outerStar i) :=
  isStar_of_check ((by decide +kernel : ∀ k, checkStar row (outerVertex k).val (outerStar k) = true) i)

/-- Counting corners at the pole and the two rings gives the three vertex equations.
The common unit for all angles may be radians or multiples of π. -/
theorem vertex_equations (x : ℕ → ℝ) (τ : ℝ)
    (hs : ∀ v ds, IsStar row v ds → (ds.map x).sum = τ)
    (ho : ∀ q : Quad, Face row (List.ofFn q) →
      x (corner q 0) = x (corner q 2) ∧ x (corner q 1) = x (corner q 3)) :
    (∑ i, x (corner (poleFace i) 0)) = τ ∧
    (∀ i, x (corner (poleFace (i+4)) 1) + x (corner (poleFace i) 1) +
      x (corner (ringFace i) 0) = τ) ∧
    (∀ i, x (corner (poleFace i) 0) + x (corner (ringFace i) 1) +
      x (corner (ringFace (i+1)) 1) + x (corner (ringFace (i+3)) 0) = τ) := by
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · simpa only [poleStar, List.map_ofFn, List.sum_ofFn, Function.comp_apply] using hs _ _ pole_star
  · rw [(ho _ (pole_isFace (i+4))).2]
    simpa only [innerStar, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, add_assoc] using hs _ _ (inner_star i)
  · rw [(ho _ (pole_isFace i)).1, (ho _ (ring_isFace (i+1))).2, (ho _ (ring_isFace (i+3))).1]
    simpa only [outerStar, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, add_assoc] using hs _ _ (outer_star i)

end LinePackings.Certificates.Terminal.Eleven
