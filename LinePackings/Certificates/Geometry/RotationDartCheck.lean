module

public import LinePackings.Certificates.Map.Sound
public import LinePackings.Census.CatalogueRotation

/-! # Packed darts and contacts in catalogue coordinates

The packed map uses twelve slots in each rotation. A dart records both
endpoints and the sign of their inner product. The comparison with a
catalogue entry checks both signs, including pairs containing an isolate.
-/

@[expose] public section

namespace LinePackings.Census

structure PackedDartsAgree (N t : ℕ) (e : CatalogueRotation N) : Prop where
  order : LinePackings.Certificates.Map.nv t = e.order
  fits : e.order ≤ N
  ends : ∀ d, LinePackings.Certificates.Map.Dart t d → d / 24 < LinePackings.Certificates.Map.nv t ∧ LinePackings.Certificates.Map.hd d < LinePackings.Certificates.Map.nv t
  dart_iff : ∀ (i j : Fin N) (b : Bool),
    LinePackings.Certificates.Map.Dart t (24 * i.val + 2 * j.val + b.toNat) ↔ e.pattern i j = some b

namespace PackedDartsAgree

/-- Finite comparison for an explicitly stored rotation and map row. -/
noncomputable def check (N t : ℕ) (e : CatalogueRotation N) : Bool :=
  decide (LinePackings.Certificates.Map.nv t = e.order ∧ e.order ≤ N) &&
    decide (∀ d : Fin 288, LinePackings.Certificates.Map.dartB t d = true →
      d.val / 24 < LinePackings.Certificates.Map.nv t ∧ LinePackings.Certificates.Map.hd d < LinePackings.Certificates.Map.nv t) &&
    decide (∀ (i j : Fin N) (b : Bool),
      LinePackings.Certificates.Map.dartB t (24*i.val+2*j.val+b.toNat) = (e.pattern i j == some b))

theorem of_finite_check {N t : ℕ} {e : CatalogueRotation N}
    (hsize : LinePackings.Certificates.Map.nv t = e.order ∧ e.order ≤ N)
    (hends : ∀ d : Fin 288, LinePackings.Certificates.Map.dartB t d = true →
      d.val / 24 < LinePackings.Certificates.Map.nv t ∧ LinePackings.Certificates.Map.hd d < LinePackings.Certificates.Map.nv t)
    (hmask : ∀ (i j : Fin N) (b : Bool),
      LinePackings.Certificates.Map.dartB t (24 * i.val + 2 * j.val + b.toNat) = (e.pattern i j == some b)) :
    PackedDartsAgree N t e where
  order := hsize.1
  fits := hsize.2
  ends d hd := hends ⟨d, (LinePackings.Certificates.Map.dart_iff.mp hd).1⟩ hd
  dart_iff i j b := by
    unfold LinePackings.Certificates.Map.Dart
    rw [hmask,beq_iff_eq]

theorem of_check {N t : ℕ} {e : CatalogueRotation N} (h : check N t e = true) :
    PackedDartsAgree N t e := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact of_finite_check h.1.1 h.1.2 h.2

/-- Recover the signed-colour entry at the endpoints of any packed dart. -/
theorem pattern {N t : ℕ} {e : CatalogueRotation N} (h : PackedDartsAgree N t e)
    {d : ℕ} (hd : LinePackings.Certificates.Map.Dart t d) :
    e.pattern ⟨d / 24, ((h.ends _ hd).1.trans_le (h.order ▸ h.fits))⟩
      ⟨LinePackings.Certificates.Map.hd d, ((h.ends _ hd).2.trans_le (h.order ▸ h.fits))⟩ = some (decide (d % 2 = 1)) := by
  apply (h.dart_iff ..).mp
  have hbit : (decide (d % 2 = 1)).toNat = d % 2 := by
    by_cases hb : d % 2 = 1
    · simp [hb]
    · simp only [hb,decide_false,Bool.toNat_false]
      omega
  change LinePackings.Certificates.Map.Dart t (24 * (d / 24) + 2 * (d % 24 / 2) + (decide (d % 2 = 1)).toNat)
  rwa [hbit,show 24 * (d / 24) + 2 * (d % 24 / 2) + d % 2 = d by omega]

end PackedDartsAgree
end LinePackings.Census
