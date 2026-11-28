module

public import LinePackings.Certificates.Geometry.GramContacts
public import LinePackings.Certificates.Geometry.GramFans

/-! # Applying the fan recurrence to packed signed contacts -/

public section
namespace LinePackings.Certificates.PackedContacts
open LinePackings.Certificates.Map

private theorem fan_eq {j : ℕ} (hj : 1 ≤ j) (hk : j ≤ 4) (c : ℝ) :
    contactFanValue c ⟨j, by omega⟩ = fanF j c := by
  have h : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> simp [fanF, contactFanValue, add_comm 1 c]

/-- The signed representatives specified by a checked fan form a chain of genuine
equilateral contact triangles in the packing. -/
theorem fan_geometry {N t : ℕ} {X : Configuration 3 N} (H : PackedContacts X t)
    {a j : ℕ} (F : ContactFan t a j) :
    TriangleFanGeometry (coherence X) (signedMapPoint X (a/24) 0)
      (fun i => signedMapPoint X (hd (nxtK t i a)) (nxtK t i a)) j := by
  let d (i : ℕ) := nxtK t i a
  let p := signedMapPoint X (a/24) 0
  let u (i : ℕ) := signedMapPoint X (hd (d i)) (d i)
  have ha : Dart t a := (F.spoke 0 (Nat.zero_le _)).1
  have heads (i : ℕ) (hi : i ≤ j) := (H.ends _ (F.spoke i hi).1).2
  have hunit (i : ℕ) (hi : i ≤ j) : ‖u i‖ = 1 := H.signed_norm _ (heads i hi) _
  have hspoke (i : ℕ) (hi : i ≤ j) : inner ℝ p (u i) = coherence X :=
    H.signed_contact (F.spoke i hi).1 (F.spoke i hi).2 rfl (by simp [d])
  have hrim (i : ℕ) (hi : i < j) : inner ℝ (u i) (u (i+1)) = coherence X := by
    have hhead : hd (d (i+1)) < 12 := by change (d (i+1)) % 24 / 2 < 12; omega
    apply H.signed_contact (F.rim i hi)
    · change (24 * hd (d i) + 2 * hd (d (i+1)) + (d i + d (i+1)) % 2) / 24 = hd (d i)
      omega
    · change (24 * hd (d i) + 2 * hd (d (i+1)) + (d i + d (i+1)) % 2) % 24 / 2 = hd (d (i+1))
      omega
    · unfold rimDart
      change (d i + d (i+1)) % 2 = (24 * hd (d i) + 2 * hd (d (i+1)) + (d i + d (i+1)) % 2) % 2
      omega
  have hne (i : ℕ) (hi : i+2 ≤ j) : u i ≠ u (i+2) :=
    H.signed_ne (heads i (by omega)) (heads (i+2) hi) (F.distinct i hi) _ _
  exact ⟨H.signed_norm _ (H.ends _ ha).1 _, hunit, hspoke, hrim, hne⟩

/-- Every checked spoke and rim contact comes from the original packing.
The recurrence gives the exact rational endpoint product in map labels. -/
theorem fan {N t : ℕ} {X : Configuration 3 N} (H : PackedContacts X t)
    {a j : ℕ} (hj : 1 ≤ j) (hj₄ : j ≤ 4) (F : ContactFan t a j) :
    gg (mapGram X) (hd a) (hd (nxtK t j a)) =
      sgnR (a + nxtK t j a) * fanF j (coherence X) := by
  let d (i : ℕ) := nxtK t i a
  have ha : Dart t a := (F.spoke 0 (Nat.zero_le _)).1
  have heads (i : ℕ) (hi : i ≤ j) := (H.ends _ (F.spoke i hi).1).2
  have he := TriangleFanGeometry.inner_eq (j := ⟨j, by omega⟩) (H.fan_geometry F)
    (coherence_nonneg X) H.packing.coherence_lt_one
  change inner ℝ (signedMapPoint X (hd a) a) (signedMapPoint X (hd (d j)) (d j)) = _ at he
  rw [inner_signedMapPoint, fan_eq hj hj₄] at he
  rw [H.gg_eq (H.ends _ ha).2 (heads j le_rfl), ← he, sgn_cancel]

end LinePackings.Certificates.PackedContacts
