module

public import LinePackings.Certificates.Geometry.SignedCoordinates
public import LinePackings.Certificates.Geometry.RotationDarts
import LinePackings.Geometry.Gram.RankThreeGram
import Mathlib.Tactic.LinearCombination

/-! # Gram constraints read directly from the signed darts of a packing

A positive four-cycle has two pairs of distinct opposite lifts. The diagonal
and reflection identities apply to these four lifts in the indicated signs.
-/

@[expose] public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map Census

/-- Genuine contacts and their labels on the first `nv t` representatives of a packing. -/
structure PackedContacts {N : ℕ} (X : Configuration 3 N) (t : ℕ) : Prop where
  packing : IsLinePacking X
  fits : nv t ≤ N
  ends : ∀ d, Dart t d → d / 24 < nv t ∧ hd d < nv t
  edge : ∀ d, Dart t d → mapGram X (d / 24) (hd d) = sgnR d * coherence X

theorem packedContacts_of_match {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    (hc : 0 < coherence (s.inRotation w)) : PackedContacts (s.inRotation w) t := by
  have hN : nv t ≤ N := ht.order ▸ ht.fits
  refine ⟨(s.rotation_facts hm).1, hN, ht.ends, ?_⟩
  intro d h
  let i : Fin N := ⟨d / 24, (ht.ends _ h).1.trans_le hN⟩
  let j : Fin N := ⟨hd d, (ht.ends _ h).2.trans_le hN⟩
  let b := decide (d % 2 = 1)
  have he := ((s.rotation_dart_iff hm ht hc i j b).mp ((ht.dart_iff i j b).mpr (ht.pattern h))).2
  rw [mapGram, dot3_mapCoordinates _ i j]
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;>
    simpa only [b, hd, sgnR, Nat.zero_ne_one, Nat.one_ne_zero, decide_false, decide_true,
      Bool.false_eq_true, ite_false, ite_true, neg_mul, one_mul, gram, Matrix.gram_apply] using he

namespace PackedContacts
variable {N t : ℕ} {X : Configuration 3 N} (H : PackedContacts X t)
include H

theorem gg_eq {i j : ℕ} (hi : i < nv t) (hj : j < nv t) :
    gg (mapGram X) i j = mapGram X i j :=
  gg_mapGram H.packing.1 (hi.trans_le H.fits) (hj.trans_le H.fits)

theorem abs_bound {i j : ℕ} (hij : i < j) (hj : j < nv t) :
    -coherence X ≤ mapGram X i j ∧ mapGram X i j ≤ coherence X := by
  let p : Fin N := ⟨i, (hij.trans hj).trans_le H.fits⟩
  let q : Fin N := ⟨j, hj.trans_le H.fits⟩
  rw [mapGram, dot3_mapCoordinates X p q]
  exact abs_le.mp (abs_inner_le_coherence X (show p ≠ q from Fin.ne_of_lt hij))

theorem minor {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < nv t) :
    0 ≤ 1 + 2 * mapGram X i j * mapGram X i k * mapGram X j k -
      mapGram X i j ^ 2 - mapGram X i k ^ 2 - mapGram X j k ^ 2 := by
  let p : Fin N := ⟨i, (hij.trans (hjk.trans hk)).trans_le H.fits⟩
  let q : Fin N := ⟨j, (hjk.trans hk).trans_le H.fits⟩
  let s : Fin N := ⟨k, hk.trans_le H.fits⟩
  have hlt := (abs_inner_le_coherence X (show p ≠ q from Fin.ne_of_lt hij)).trans_lt H.packing.coherence_lt_one
  have hd : 1 - (inner ℝ (X p) (X q))^2 ≠ 0 := by
    have h := (sq_lt_one_iff_abs_lt_one _).mpr hlt
    exact (sub_pos.mpr h).ne'
  have he := RankThreeGram.height_sq (X p) (X q) (X s)
    (H.packing.1 p) (H.packing.1 q) (H.packing.1 s) hd
  rw [show mapGram X i j = inner ℝ (X p) (X q) from dot3_mapCoordinates X p q,
    show mapGram X i k = inner ℝ (X p) (X s) from dot3_mapCoordinates X p s,
    show mapGram X j k = inner ℝ (X q) (X s) from dot3_mapCoordinates X q s]
  nlinarith only [he, sq_nonneg (tripleDet (X p) (X q) (X s))]

theorem signed_norm (i : ℕ) (hi : i < nv t) (s : ℕ) : ‖signedMapPoint X i s‖ = 1 := by
  rw [signedMapPoint_fin X ⟨i, hi.trans_le H.fits⟩]
  exact norm_liftedPoint H.packing.1 _

theorem signed_ne {i j : ℕ} (hi : i < nv t) (hj : j < nv t) (hne : i ≠ j) (a b : ℕ) :
    signedMapPoint X i a ≠ signedMapPoint X j b := by
  rw [signedMapPoint_fin X ⟨i, hi.trans_le H.fits⟩,
    signedMapPoint_fin X ⟨j, hj.trans_le H.fits⟩]
  exact fun h => hne (congrArg (fun v : LiftedVertex N => v.1.val) (liftedPoint_injective H.packing h))

theorem signed_contact {i j a b d : ℕ} (hdart : Dart t d) (htail : d / 24 = i)
    (hhead : hd d = j) (hsgn : (a+b) % 2 = d % 2) :
    inner ℝ (signedMapPoint X i a) (signedMapPoint X j b) = coherence X := by
  rw [inner_signedMapPoint, ← htail, ← hhead, H.edge d hdart, sgnR_congr hsgn, sgn_cancel]

theorem edge_gg {a : ℕ} (ha : Dart t a) :
    gg (mapGram X) (a/24) (hd a) = sgnR a * coherence X :=
  (H.gg_eq (H.ends _ ha).1 (H.ends _ ha).2).trans (H.edge _ ha)

end PackedContacts
end LinePackings.Certificates
