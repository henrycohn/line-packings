module

public import LinePackings.Certificates.Geometry.RotationFaceOrbitsOrientation
public import LinePackings.Certificates.Geometry.PackedSectors
public import LinePackings.Certificates.Geometry.RotationDarts
public import LinePackings.Certificates.Geometry.SignedCoordinates

/-! # The positive geometric star from an oriented packed rotation

One ambient inversion, chosen using the face sides, gives every packed
vertex rotation its positive geometric order. Under inversion the spherical
vertex changes to its antipode and the order of its geometric rotation is
reversed. This includes the sheet switches on the individual neighbors.
-/

@[expose] public section
namespace LinePackings.Certificates
open Census LinePackings.Certificates.Map

private theorem countLt_eq_countP (h : ℕ → Bool) (n : ℕ) :
    countLt n h = (List.range n).countP h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Bool.rec (motive := fun _ => ℕ) (countLt n h) (countLt n h + 1) (h n)) = _
    rw [List.range_succ,List.countP_append,ih]
    cases hn : h n <;> simp [hn]

theorem packedSector_degree (N t a m : ℕ) (hN : 0 < N) :
    (packedSector hN t a m).neighbors.length = deg t (a/24) := by
  rw [packedSector_length,deg,countLt_eq_countP]
  simp only [dartsAtList,← List.countP_eq_length_filter,List.countP_map,Function.comp_def]
  rfl

/-- Each packed star starts at its stated dart and uses its actual directed
face to select the same handedness as all other packed stars. -/
noncomputable def packedStarStarts {N : ℕ} (hN : 0 < N) (t : ℕ) (entry : CatalogueRotation N) : Bool :=
  (List.range 288).all fun a => !dartB t a || (packedSector hN t a 1).orientedStart entry

private noncomputable def antipodalStar {N : ℕ} (P : LinePacking 3 N) (u : LiftedVertex N) :
    OutgoingContactDart P u ≃ OutgoingContactDart P (liftedAntipode u) where
  toFun e := ⟨contactDartAntipode P e.val,congrArg liftedAntipode e.property⟩
  invFun e := ⟨contactDartAntipode P e.val,(congrArg liftedAntipode e.property).trans (liftedAntipode_involutive u)⟩
  left_inv e := Subtype.ext (contactDartAntipode_involutive P e.val)
  right_inv e := Subtype.ext (contactDartAntipode_involutive P e.val)

private theorem signedMapPoint_neg {N : ℕ} (X : Configuration 3 N) (i s : ℕ) (hi : i < N) :
    signedMapPoint (-X) i s = -signedMapPoint X i s := by
  rw [signedMapPoint_fin (-X) ⟨i,hi⟩,signedMapPoint_fin X ⟨i,hi⟩]
  cases hb : decide (s % 2 = 1) <;> rfl

/-- In the handedness of the face words the numbered successors of a packed
dart give the complete positive outgoing contact cycle, in the original
spherical packing. The point identities retain every label and sign. -/
theorem packed_oriented_sector_cycle {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {entry : CatalogueRotation N}
    (hm : w.Matches entry s.walk.length s.leaf.state) (ht : PackedDartsAgree N t entry)
    (hc : 0 < coherence s.packing.val) (hN : 0 < N)
    (rows : packedSectorsCheck hN t entry = true) (starts : packedStarStarts hN t entry = true)
    (ρ : Equiv.Perm (ContactDart s.packing))
    (hρ : ∀ e f : ContactDart s.packing, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint s.packing.val e.fst) (contactTangent s.packing e) (contactTangent s.packing f) ∧
      ∀ g : ContactDart s.packing, g.fst = e.fst →
        contactTangent s.packing g ∉ positivePairSector (contactTangent s.packing e) (contactTangent s.packing f))
    (hanti : ∀ e, contactDartAntipode s.packing (ρ e) = ρ.symm (contactDartAntipode s.packing e))
    {negative : Bool} (hsides : OrientedRotationSides (s.inRotation w) entry negative)
    {a : ℕ} (ha : Dart t a) :
    let n := deg t (a/24)
    let X := if negative then -(s.inRotation w) else s.inRotation w
    3 ≤ n ∧ ∃ u : LiftedVertex N, ∃ e : Fin n ≃ OutgoingContactDart s.packing u,
      liftedPoint s.packing.val u = signedMapPoint X (a/24) 0 ∧
      (∀ i : Fin n, liftedPoint s.packing.val (e i).val.snd =
        signedMapPoint X (hd (nxtK t i.val a)) (nxtK t i.val a)) ∧
      ∀ i, ρ (e i).val = (e (finRotate n i)).val := by
  let X := s.inRotation w
  let row := packedSector hN t a 1
  let v := s.leaf.rotationLift w ∘ decodeRotationVertex
  let u := v row.center
  let n := row.neighbors.length
  have hb := (dart_iff.mp ha).1
  have hrow := List.all_eq_true.mp rows a (List.mem_range.mpr hb)
  have hstart := List.all_eq_true.mp starts a (List.mem_range.mpr hb)
  change dartB t a = true at ha
  simp only [ha,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hrow hstart
  obtain ⟨ranges,hvalid⟩ := hrow
  have valid : row.Valid entry := hvalid
  have hlen : n = deg t (a/24) := packedSector_degree N t a 1 hN
  have hi : a/24 < N := (ht.ends a ha).1.trans_le (ht.order ▸ ht.fits)
  obtain ⟨e,he,ho⟩ := s.leaf.oriented_sector_cycle hc s.stars ρ hρ hm row valid hstart hsides
  have hrange (i : Fin n) : hd (nxtK t i.val a) < N := by
    apply of_decide_eq_true (List.all_eq_true.mp ranges i.val (List.mem_range.mpr ?_))
    exact packedSector_length hN t a 1 ▸ i.isLt
  have hcens : decodeRotationVertex row.center = (⟨a/24,hi⟩, false) := by
    apply Prod.ext
    · apply Fin.ext
      change ((2*(a/24)) % (2*N)) / 2 = a/24
      rw [Nat.mod_eq_of_lt (by omega : 2*(a/24) < 2*N)]
      omega
    · change decide (((2*(a/24)) % (2*N)) % 2 = 1) = false
      rw [Nat.mod_eq_of_lt (by omega : 2*(a/24) < 2*N)]
      simp
  have ctr : liftedPoint s.packing.val u = signedMapPoint X (a/24) 0 := by
    rw [signedMapPoint_fin X ⟨a/24,hi⟩ 0]
    exact (s.leaf.liftedPoint_rotationLift w (decodeRotationVertex row.center)).trans (by rw [hcens]; rfl)
  have pts (i : Fin n) : liftedPoint s.packing.val (e i).val.snd = signedMapPoint X (hd (nxtK t i.val a)) (nxtK t i.val a) := by
    rw [he]
    exact (s.leaf.liftedPoint_rotationLift w (decodeRotationVertex (row.neighbors.get i))).trans (by
      rw [packedSector_vertex hN t a 1 i.val i.isLt (hrange i),signedMapPoint_fin X ⟨_,hrange i⟩]
      rfl)
  dsimp only
  rw [← hlen]
  refine ⟨valid.1,?_⟩
  cases negative
  · exact ⟨u,e,ctr,pts,ho⟩
  · let ea := e.trans (antipodalStar s.packing u)
    refine ⟨liftedAntipode u,ea,?_,?_,?_⟩
    · change liftedPoint s.packing.val (liftedAntipode u) = signedMapPoint (-X) (a/24) 0
      rw [liftedPoint_antipode,ctr,signedMapPoint_neg X _ _ hi]
    · intro i
      change liftedPoint s.packing.val (liftedAntipode (e i).val.snd) = signedMapPoint (-X) _ _
      rw [liftedPoint_antipode,pts,signedMapPoint_neg X _ _ (hrange i)]
    · intro i
      change ρ (contactDartAntipode s.packing (e i).val) = contactDartAntipode s.packing (e (finRotate n i)).val
      have hex := hanti (e (finRotate n i)).val
      change ∀ i, ρ (e (finRotate n i)).val = (e i).val at ho
      rw [ho i] at hex
      rw [hex,ρ.apply_symm_apply]

end LinePackings.Certificates
