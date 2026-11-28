module

public import LinePackings.Certificates.Geometry.SphericalStressKernel
public import LinePackings.Certificates.Map.OrientSound
public import LinePackings.Certificates.Geometry.StressOrientation
public import LinePackings.Geometry.Contact.SignedContacts

/-! # One shared determinant-sign table per stress map

Each orientation entry is replayed once against the packed rotation. Its
three cyclic permutations and their transpositions are stored as bits, so
each subsequent Schur pivot can look up a signed height in constant time.
-/

@[expose] public section

namespace LinePackings.Certificates.Schur
open LinePackings.Certificates.Map

private theorem address_inj {a b c s x y z r : ℕ}
    (hb : b < 16) (hc : c < 16) (hs : s < 2) (hy : y < 16) (hz : z < 16) (hr : r < 2)
    (eq : address a b c s = address x y z r) : a = x ∧ b = y ∧ c = z ∧ s = r := by
  unfold address at eq
  omega

private theorem cyclicBits_sound {t a b c s x y z r : ℕ}
    (h : Der true t a b c s) (ha : a < 16) (hb : b < 16) (hc : c < 16) (hs : s < 2)
    (hy : y < 16) (hz : z < 16) (hr : r < 2)
    (hit : (cyclicBits a b c s).testBit (address x y z r) = true) : Der true t x y z r := by
  simp only [cyclicBits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hit
  rcases hit with eq | eq | eq
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := address_inj hb hc hs hy hz hr eq
    exact h
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := address_inj hc ha hs hy hz hr eq
    exact h.rot
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := address_inj ha hb hs hy hz hr eq
    exact h.rot.rot

private theorem field_lt16 (E i : ℕ) : fld E i 4 < 16 := by
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem signBits_sound {t L len : ℕ}
    (h : ∀ k, k < len → Der true t (eA (ent L k)) (eB (ent L k)) (eC (ent L k)) (eS (ent L k)))
    {x y z r : ℕ} (hy : y < 16) (hz : z < 16) (hr : r < 2)
    (hit : (signBits L len).testBit (address x y z r) = true) : Der true t x y z r := by
  induction len with
  | zero => simp [signBits] at hit
  | succ k ih =>
    simp only [signBits, entryBits, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with (hd | hd) | prev
    · exact cyclicBits_sound (h k (Nat.lt_succ_self k)) (field_lt16 _ _) (field_lt16 _ _)
        (field_lt16 _ _) (by have := eS_le (ent L k); omega) hy hz hr hd
    · exact cyclicBits_sound (h k (Nat.lt_succ_self k)).swap (field_lt16 _ _) (field_lt16 _ _)
        (field_lt16 _ _) (by omega) hy hz hr hd
    · exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj)) prev

theorem Orientations.sound {O : Orientations} {N t : ℕ} (hn : N ≤ 12) (ok : O.check t = true)
    {i j k : Fin N} {s : Bool} (hit : marks (signBits O.entries O.length) i j k s = true) :
    Der true t i.val j.val k.val s.toNat := by
  rw [check, Bool.and_eq_true] at ok
  have walks f (hf : f ∈ facesOf8 O.faceCount O.faces) := walkB_true (allL_true ok.1 f hf)
  exact signBits_sound (entries_sound walks ok.2) (by omega) (by omega)
    (by cases s <;> decide) hit

theorem positive_of_derived_sign {N t : ℕ} (X : Configuration 3 N) {o s : Bool}
    (oris : Realizes true t (mapCoordinates (fun i => signValue o • X i)))
    {a b v : Fin N} (h : Der true t a.val b.val v.val s.toNat) :
    0 < signValue s * (signValue o * tripleDet (X a) (X b) (X v)) := by
  have hd := der_sign oris h
  rw [mapCoordinates_fin, mapCoordinates_fin, mapCoordinates_fin, det3_eq_tripleDet] at hd
  cases o <;> cases s <;> simpa [signValue, SignIs, tripleDet_neg] using hd

end LinePackings.Certificates.Schur
