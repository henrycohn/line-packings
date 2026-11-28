module

public import LinePackings.Certificates.Geometry.Coordinates
public import LinePackings.Certificates.Map.GramPlaceStatement
public import LinePackings.Certificates.Map.GramMotionStatement
public import LinePackings.Certificates.Map.GramRoomStatement
public import LinePackings.Congruence
import Mathlib.Tactic.Ring

/-! # Choosing the ambient orientation of a packed map

Central inversion reverses the determinant of each triple. It leaves every
inner product unchanged. Near assignments and placements therefore keep the
same labels. A motion undergoes the same inversion as its base configuration.
-/

@[expose] public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map

def orientRows (reverse : Bool) (x : ℕ → Fin 3 → ℝ) : ℕ → Fin 3 → ℝ :=
  if reverse then -x else x

theorem mapCoordinates_orientation {N : ℕ} (reverse : Bool) (X : Configuration 3 N) :
    mapCoordinates (if reverse then -X else X) = orientRows reverse (mapCoordinates X) := by
  cases reverse with
  | false => rfl
  | true =>
    funext i k
    by_cases hi : i < N <;> simp [mapCoordinates, orientRows, hi]

theorem congruent_orientation {N : ℕ} (reverse : Bool) (X : Configuration 3 N) :
    Congruent X (if reverse then -X else X) := by
  cases reverse with
  | false => exact congruent_refl X
  | true =>
    simpa only [neg_one_smul, ite_true, Pi.neg_def] using
      congruent_signs X (fun _ => -1) (fun _ => Or.inr rfl)

private theorem dot3_neg_neg (a b : Fin 3 → ℝ) : dot3 (-a) (-b) = dot3 a b := by
  simp only [dot3, Pi.neg_apply, neg_mul_neg]

theorem dot3_orientRows (reverse : Bool) (x : ℕ → Fin 3 → ℝ) (i j : ℕ) :
    dot3 (orientRows reverse x i) (orientRows reverse x j) = dot3 (x i) (x j) := by
  cases reverse with
  | false => rfl
  | true => exact dot3_neg_neg _ _

private theorem det3_neg_neg_neg (a b c : Fin 3 → ℝ) :
    det3 (-a) (-b) (-c) = -det3 a b c := by
  simp only [det3, Pi.neg_apply, neg_mul]
  ring

/-- A single orientation choice normalizes all the map's determinant constraints. -/
theorem realizes_orientRows_iff {nc : Bool} {t : ℕ} (reverse : Bool) (x : ℕ → Fin 3 → ℝ) :
    Realizes nc t (orientRows reverse x) ↔ ∀ a b c s, OC nc t a b c s →
      SignIs s (if reverse then -det3 (x a) (x b) (x c) else det3 (x a) (x b) (x c)) := by
  cases reverse with
  | false => rfl
  | true => simp only [Realizes, orientRows, ite_true, Pi.neg_apply, det3_neg_neg_neg]

theorem gramSat_orientRows_iff {P : GPar} {t : ℕ} {c : ℝ} (reverse : Bool) (x : ℕ → Fin 3 → ℝ) :
    GramSat P t c (fun i j => dot3 (orientRows reverse x i) (orientRows reverse x j)) ↔
      GramSat P t c (fun i j => dot3 (x i) (x j)) := by
  simp only [dot3_orientRows]

theorem nearCandN_orientRows_iff {m n : ℕ} {R : ℕ → ℕ → ℝ} {ε : ℝ} {a : List (ℕ × Bool)}
    (reverse : Bool) (x : ℕ → Fin 3 → ℝ) :
    NearCandN m n R ε (orientRows reverse x) a ↔ NearCandN m n R ε x a := by
  have h : aGram (orientRows reverse x) a = aGram x a := by
    funext i j
    simp only [aGram, dot3_orientRows]
  simp only [NearCandN, h]

theorem placed_orientRows_iff {n k : ℕ} {c : ℝ} (reverse : Bool) (x : ℕ → Fin 3 → ℝ) :
    Placed n k c (orientRows reverse x) ↔ Placed n k c x := by
  simp only [Placed, dot3_orientRows]

theorem hasRoom_orientRows_iff {n : ℕ} {c : ℝ} (reverse : Bool) (x : ℕ → Fin 3 → ℝ) :
    HasRoom n c (orientRows reverse x) ↔ HasRoom n c x := by
  cases reverse with
  | false => rfl
  | true =>
    have h (y z : Fin 3 → ℝ) : dot3 y (-z) = -dot3 y z := by
      simp only [dot3, Pi.neg_apply, mul_neg, ← neg_add]
    simp only [HasRoom, orientRows, ite_true, Pi.neg_apply, h, abs_neg]

private theorem improves_neg_iff {t : ℕ} {c : ℝ} (x u : ℕ → Fin 3 → ℝ) :
    Improves t c (-x) (-u) ↔ Improves t c x u := by
  have h (s : ℝ) (i j : ℕ) :
      dot3 (fun k => s * (-x) j k - c * (-x) i k) ((-u) i) =
        dot3 (fun k => s * x j k - c * x i k) (u i) := by
    simp only [dot3, Pi.neg_apply]
    ring
  simp only [Improves, h]

theorem hasMotion_orientRows_iff {t : ℕ} {c : ℝ} (reverse : Bool) (x : ℕ → Fin 3 → ℝ) :
    HasMotion t c (orientRows reverse x) ↔ HasMotion t c x := by
  cases reverse with
  | false => rfl
  | true =>
    change HasMotion t c (-x) ↔ HasMotion t c x
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨-u, (improves_neg_iff x (-u)).mp (by simpa only [neg_neg] using hu)⟩
    · rintro ⟨u, hu⟩
      exact ⟨-u, (improves_neg_iff x u).mpr hu⟩

end LinePackings.Certificates
