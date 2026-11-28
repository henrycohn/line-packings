module

public import LinePackings.Certificates.Geometry.PackedSectors
public import LinePackings.Certificates.Geometry.GramContacts
import LinePackings.Geometry.Contact.ContactFanValues

/-! # Gram bounds on the cyclic sectors of a packed rotation -/

@[expose] public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map Census

private theorem fanF_cos {j : ℕ} (hj : 0 < j) (hk : j ≤ 4) {c : ℝ} (hc : 0 ≤ c) :
    fanF j c = c^2 + (1-c^2)*Real.cos (j*Real.arccos (c/(1+c))) := by
  have he : contactFanValue c ⟨j, by omega⟩ = fanF j c := by
    have h : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> simp [fanF, contactFanValue, add_comm 1 c]
  rw [← he]
  exact contactFanValue_eq_cos hc _

theorem packed_sector_bounds {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    (hc : 0 < coherence (s.inRotation w)) {hN : 0 < N} (rows : packedSectorsCheck hN t e = true)
    {a m : ℕ} {l : List ℕ} (ha : Dart t a) (hl : DartsAt t (a/24) l) (hm₀ : 1 ≤ m)
    (hml : m < l.length) (h₄ : l.length - min m (l.length - m) ≤ 4) :
    let X := s.inRotation w
    let G := sgnR (a + nxtK t m a) * gg (mapGram X) (hd a) (hd (nxtK t m a))
    lowerF (l.length - min m (l.length - m)) (coherence X) ≤ G ∧
      G ≤ fanF (min m (l.length - m)) (coherence X) := by
  let X := s.inRotation w
  let row := packedSector hN t a m
  have len : row.neighbors.length = l.length := (packedSector_length hN t a m).trans hl.length_eq.symm
  obtain ⟨good, ranges⟩ := packed_sector_valid rows ha hm₀ (hl.length_eq ▸ hml)
  have hcoh : coherence X = coherence s.packing.val := (s.rotation_facts hm).2.1
  let b := nxtK t m a
  let z : Fin row.neighbors.length := ⟨0, by omega⟩
  let stop : Fin row.neighbors.length := ⟨m, by omega⟩
  let point (i : Fin row.neighbors.length) := liftedPoint X (decodeRotationVertex (row.neighbors.get i))
  let F (j : ℕ) := (coherence s.packing.val)^2 + (1-(coherence s.packing.val)^2) *
    Real.cos (j*Real.arccos (coherence s.packing.val/(1+coherence s.packing.val)))
  have geo : inner ℝ (point z) (point stop) ≤ F (min m (row.neighbors.length-m)) ∧
      2*(coherence s.packing.val)^2-1 ≤ inner ℝ (point z) (point stop) ∧
      (3 ≤ max m (row.neighbors.length-m) →
        F (max m (row.neighbors.length-m)) ≤ inner ℝ (point z) (point stop)) :=
    s.leaf.rotation_sector_bounds (hcoh ▸ hc) s.stars hm row good
  have hma : hd a < N := (ht.ends _ ha).2.trans_le (ht.order ▸ ht.fits)
  have hmb : hd b < N := ranges m (hl.length_eq ▸ hml)
  have point0 : point z = signedMapPoint X (hd a) a :=
    (congrArg (liftedPoint X) (packedSector_vertex hN t a m 0 z.isLt hma)).trans
      (signedMapPoint_fin X ⟨hd a,hma⟩ a).symm
  have pointm : point stop = signedMapPoint X (hd b) b :=
    (congrArg (liftedPoint X) (packedSector_vertex hN t a m m stop.isLt hmb)).trans
      (signedMapPoint_fin X ⟨hd b,hmb⟩ b).symm
  rw [point0, pointm, inner_signedMapPoint, len, ← hcoh] at geo
  let short := min m (l.length-m)
  let long := max m (l.length-m)
  have hlo : 0 < short := lt_min hm₀ (Nat.sub_pos_of_lt hml)
  have hlong : l.length - short = long := by dsimp [short,long]; omega
  have hlong4 : long ≤ 4 := hlong ▸ h₄
  have hs : short ≤ 4 := (min_le_left _ _).trans ((le_max_left _ _).trans hlong4)
  have F_eq (n : ℕ) (hp : 0 < n) (hn : n ≤ 4) : F n = fanF n (coherence X) := by
    rw [fanF_cos hp hn hc.le, hcoh]
  change lowerF (l.length-short) (coherence X) ≤ sgnR (a+b)*gg (mapGram X) (hd a) (hd b) ∧
    sgnR (a+b)*gg (mapGram X) (hd a) (hd b) ≤ fanF short (coherence X)
  rw [hlong, gg_mapGram (s.rotation_facts hm).1.1 hma hmb]
  refine ⟨?_, geo.1.trans_eq (F_eq short hlo hs)⟩
  unfold lowerF
  split
  · rename_i h
    exact (F_eq long (by omega) hlong4).symm.le.trans (geo.2.2 h)
  · exact geo.2.1

end LinePackings.Certificates
