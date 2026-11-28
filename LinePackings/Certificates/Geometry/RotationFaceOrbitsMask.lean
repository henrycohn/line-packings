module

public import LinePackings.Certificates.Geometry.RotationFaceOrbits
import LinePackings.Certificates.Map.Sound

/-! # Certifying face coverage by marking the listed darts -/

@[expose] public section
namespace LinePackings.Certificates.Map

def distinctDartMask : List ℕ → ℕ → Option ℕ
  | [],seen => some seen
  | d :: ds,seen =>
    if seen.testBit d then none else distinctDartMask ds (seen ||| (1 <<< d))

private theorem distinctDartMask_sound {ds : List ℕ} {seen final : ℕ}
    (h : distinctDartMask ds seen = some final) :
    final = seen ||| orBits ds ∧ ds.Nodup ∧ ∀ d ∈ ds, seen.testBit d = false := by
  induction ds generalizing seen with
  | nil =>
    change some seen = some final at h
    obtain rfl := Option.some.inj h
    exact ⟨(Nat.or_zero _).symm, List.nodup_nil, fun _ hd => nomatch hd⟩
  | cons d ds ih =>
    simp only [distinctDartMask] at h
    split at h
    · cases h
    · rename_i hd
      obtain ⟨hm,hn,hfresh⟩ := ih h
      refine ⟨hm.trans (Nat.or_assoc ..),List.nodup_cons.mpr ⟨?_,hn⟩,?_⟩
      · intro hmem
        have hfalse := hfresh d hmem
        rw [Nat.testBit_or,one_shl_testBit,decide_eq_true rfl,Bool.or_true] at hfalse
        contradiction
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Bool.eq_false_iff.mpr hd
        · have hbits := hfresh j hj
          rw [Nat.testBit_or,Bool.or_eq_false_iff] at hbits
          exact hbits.1

/-- The lifted darts must fill the two-sheet mask exactly once. The darts
on sheet zero also enumerate the entire domain of the vertex rotation, so
its injectivity takes one more bitmap pass over the listed successors. -/
noncomputable def checkFaceOrbitsFast (t : ℕ) (fs : List (List ℕ)) : Bool :=
  let ds := fs.flatten
  let low := ds.filter (fun d => d < 288)
  fs.all (fun f => decide (3 ≤ f.length) && walkB t f (lastN f)) &&
    (distinctDartMask ds 0 == some (dmask t ||| (dmask t <<< 288))) &&
    (distinctDartMask (low.map (nxt t)) 0).isSome

private theorem allL_of_all {α : Type} {l : List α} {p : α → Bool}
    (h : ∀ x ∈ l, p x = true) : allL l p = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change band (p x) (allL xs p) = true
    simp only [band_eq,h x List.mem_cons_self,ih (fun z hz => h z (List.mem_cons_of_mem _ hz)),Bool.true_and]

private theorem nodupB_of_nodup {l : List ℕ} (h : l.Nodup) : nodupB l = true := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨hd,ht⟩ := List.nodup_cons.mp h
    change band (allL ds (fun k => bnot (Nat.beq k d))) (nodupB ds) = true
    rw [band_eq,ih ht,Bool.and_true]
    apply allL_of_all
    intro k hk
    have he : Nat.beq k d = false := Bool.eq_false_iff.mpr
      (fun eqn => hd (Nat.eq_of_beq_eq_true eqn ▸ hk))
    simp only [he,bnot_eq,Bool.not_false]

private theorem orBits_append (x y : List ℕ) : orBits (x ++ y) = orBits x ||| orBits y := by
  induction x with
  | nil => exact (Nat.zero_or _).symm
  | cons d x ih =>
    change (1 <<< d) ||| orBits (x++y) = ((1 <<< d) ||| orBits x) ||| orBits y
    rw [ih,Nat.or_assoc]

private theorem orAll_flatten (fs : List (List ℕ)) : orAll fs = orBits fs.flatten := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change orBits f ||| orAll fs = orBits (f++fs.flatten)
    rw [ih,orBits_append]

/-- The bitmap run proves the original face-orbit check on this very row. -/
theorem checkFaceOrbits_of_fastCheck {t : ℕ} {fs : List (List ℕ)} (h : checkFaceOrbitsFast t fs = true) :
    checkFaceOrbits t fs = true := by
  simp only [checkFaceOrbitsFast,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq,
    Option.isSome_iff_exists] at h
  obtain ⟨⟨hwalk,hmask⟩,m,hm⟩ := h
  obtain ⟨he,hn,_⟩ := distinctDartMask_sound hmask
  rw [Nat.zero_or] at he
  have all (d : ℕ) (hd : LDart t d) : d ∈ fs.flatten :=
    orBits_mem.mp (he ▸ cover_testBit hd)
  have mem {d : ℕ} (hd : Dart t d) : d ∈ fs.flatten.filter (fun j => j < 288) := by
    have hb := (dart_iff.mp hd).1
    exact List.mem_filter.mpr ⟨all d (ldart_iff.mpr ⟨by omega,by rwa [Nat.mod_eq_of_lt hb]⟩),
      decide_eq_true hb⟩
  simp only [checkFaceOrbits,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨⟨⟨?_,hn⟩,(orAll_flatten fs).trans he.symm⟩,?_⟩
  · intro f hf
    unfold faceB
    rw [band_eq,band_eq,len_eq]
    exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq_true_of_le (hwalk f hf).1,
      Bool.and_eq_true_iff.mpr ⟨(hwalk f hf).2,nodupB_of_nodup ((List.nodup_flatten.mp hn).1 f hf)⟩⟩
  · apply (List.nodup_map_iff_inj_on (List.nodup_range.filter _)).mpr
    intro i hi j hj hh
    exact List.inj_on_of_nodup_map (distinctDartMask_sound hm).2.1
      (mem (List.mem_filter.mp hi).2) (mem (List.mem_filter.mp hj).2) hh

theorem faceOrbits_of_fastCheck {t : ℕ} {fs : List (List ℕ)} (h : checkFaceOrbitsFast t fs = true) :
    FaceOrbits t fs := faceOrbits_of_check (checkFaceOrbits_of_fastCheck h)

end LinePackings.Certificates.Map
