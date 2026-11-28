module

public import LinePackings.Certificates.CatalogueAudit.CanonStatement
public import LinePackings.Certificates.Geometry.RotationFaceOrbits

/-! # Dart and face-step laws of an audited rotation -/

public section
namespace LinePackings.Certificates.Map.Rot

theorem nxt_closed {t inv : ℕ} (r : Rot t inv) (d : ℕ) (h : Dart t d) : Dart t (nxt t d) :=
  (r.nxtd d h).1

theorem rev_closed {t inv : ℕ} (r : Rot t inv) (d : ℕ) (h : Dart t d) : Dart t (rev d) :=
  r.revd d h

/-- The checked predecessor inverts each successor on actual darts. -/
theorem step_right_unique {t inv : ℕ} (r : Rot t inv) {d e e' : ℕ}
    (h : FStep t d e) (h' : FStep t d e') : e = e' :=
  fstep_right_unique (fun a ha b hb he =>
    (r.prv a ha).2.2.2.symm.trans ((congrArg (nxt inv) he).trans (r.prv b hb).2.2.2)) h h'

end LinePackings.Certificates.Map.Rot
