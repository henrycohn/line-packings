module

public import LinePackings.Certificates.Geometry.SphericalStressScaling
public import LinePackings.Geometry.Contact.ContactStressWedges
public import LinePackings.Geometry.Contact.ContactStressMatching
import Mathlib.Tactic.Linarith

/-! # Integer charges for individual contacts and signed triangle and quadrilateral wedges -/

@[expose] public section
namespace LinePackings.Certificates.StressScaling
open Matrix StressRestriction

def Charge.vertices (a : Charge) (k : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun j => a.mask.testBit j.val = true

/-- A row charge uses the total incident stress, one edge, or a certified
two-edge wedge. Its mask indexes only vertices of the principal block. -/
def Charge.Valid {k : ℕ} (a : Charge) (E : Fin 12 → Fin 12 → Option Bool)
    (u : Fin k → Fin 12) (i : Fin k) : Prop :=
  i ∉ a.vertices k ∧
    (a.cap = 1000 ∨ (a.cap = 500 ∧ ∃ j : Fin k, a.vertices k = {j}) ∨
      ∃ (j l : Fin k) (s t : Bool), j ≠ l ∧ a.vertices k = {j, l} ∧
        E (u i) (u j) = some s ∧ E (u i) (u l) = some t ∧
        ((a.cap = 545 ∧ E (u j) (u l) = some (s.xor t)) ∨
          (a.cap = 705 ∧ ∃ (v : Fin 12) (p q : Bool), v ≠ u i ∧
            E v (u j) = some p ∧ E v (u l) = some q ∧ p.xor q = s.xor t)))

instance {k : ℕ} (a : Charge) (E : Fin 12 → Fin 12 → Option Bool)
    (u : Fin k → Fin 12) (i : Fin k) : Decidable (a.Valid E u i) := by
  unfold Charge.Valid
  infer_instance

theorem Charge.mass_bound {k : ℕ} (a : Charge) (X : LinePacking 3 12)
    (hc : (181/250 : ℝ) ≤ coherence X.val) (stars : StrictContactStars X.val)
    (w : (contactsAt X.val (coherence X.val)) → ℝ) (hw : ∀ p, 0 ≤ w p)
    (eqm : ∀ i, ∑ p, w p • contactPairGradient X.val p.val i = 0)
    (u : Fin k ↪ Fin 12) (i : Fin k) (valid : a.Valid (contactMatrix X.val) u i) :
    let B := (contactStressMatrix X.val w).submatrix u u
    1000 * coherence X.val * mass B i a.mask ≤ a.cap * B i i := by
  let M := contactStressMatrix X.val w
  let B := M.submatrix u u
  have hp : 0 < coherence X.val := (by norm_num : (0 : ℝ) < 181/250).trans_le hc
  have mass_eq : mass B i a.mask = ∑ j ∈ a.vertices k, |M (u i) (u j)| := by
    rw [mass, ← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : i ≠ j := fun h => valid.1 (h ▸ hj)
    rw [off, ite_eq_right hji]
    rfl
  change 1000 * coherence X.val * mass B i a.mask ≤ (a.cap : ℝ) * M (u i) (u i)
  rw [mass_eq]
  rcases valid.2 with htotal | ⟨hsingle, j, hset⟩ | ⟨j, l, s, t, hne, hset, hj, hl, pair⟩
  · have hset : u i ∉ (a.vertices k).map u := by
      intro h
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp h
      exact valid.1 ((u.injective he) ▸ hj)
    have h := coherence_mul_sum_abs_offDiag_le X.val w hw (u i) ((a.vertices k).map u) hset
    rw [Finset.sum_map] at h
    rw [htotal, Nat.cast_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  · have hj : i ≠ j := by
      intro he
      apply valid.1
      rw [hset, he]
      exact Finset.mem_singleton_self _
    have h := twice_coherence_mul_abs_entry_le_diag X hp stars w hw eqm (u.injective.ne hj)
    rw [hsingle, Nat.cast_ofNat, hset, Finset.sum_singleton]
    calc
      _ = 500 * (2 * coherence X.val * |M (u i) (u j)|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
  · obtain ⟨triangle, quad⟩ := signed_pair_entry_caps X hc w hw (eqm (u i))
      (u.injective.ne hne) hj hl
    rw [hset, Finset.sum_pair hne]
    rcases pair with ⟨hcap, ht⟩ | ⟨hcap, v, p, q, hv, h1, h2, he⟩
    · rw [hcap, Nat.cast_ofNat, mul_assoc]
      calc
        _ ≤ 1000 * (109/200 * M (u i) (u i)) := mul_le_mul_of_nonneg_left (triangle ht) (by norm_num)
        _ = _ := by ring
    · rw [hcap, Nat.cast_ofNat, mul_assoc]
      calc
        _ ≤ 1000 * (141/200 * M (u i) (u i)) := mul_le_mul_of_nonneg_left (quad v hv p q h1 h2 he) (by norm_num)
        _ = _ := by ring

end LinePackings.Certificates.StressScaling
