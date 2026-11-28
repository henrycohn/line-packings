module

public import LinePackings.Certificates.Map.SupportSound
public import LinePackings.Certificates.Geometry.SphericalStressSupportCycles

/-! # Routing all possible positive supports of a sparse stress

The original certificate partitions the darts into classes. A positive
support contains a whole class whenever it meets it. A second traversal of
the same binary class choices accepts the original one- and two-dart
obstructions immediately. Only the surviving unions need a cycle check or
a separate certificate for their actual dart mask.
-/

@[expose] public section
namespace LinePackings.Certificates.SupportMask
open LinePackings.Certificates.Map
set_option exponentiation.threshold 512

/-- Views of the fields of the original packed support hint. Their agreement
with `supportB` is definitional (used by `check_sound`). -/
structure Fields where
  faces : List (List ℕ)
  entries : ℕ
  entryCount : ℕ
  records : ℕ
  bounds : ℕ
  classes : List ℕ
  darts : ℕ

noncomputable def read (t hint : ℕ) : Fields :=
  let g := fld hint 0 4
  let m := fld hint 4 9
  let nf := fld hint 13 6
  let np := fld hint 19 7
  let body := hint >>> 306
  let off := 84*nf + 72*m
  let after := off + (28 <<< g)
  let sizes := fld hint 206 100
  ⟨facesOf8 nf body, fld body (84*nf) (72*m), m,
    fld body off (28 <<< g), fld body after (416*np),
    compsGo t (fld hint 26 180) sizes body g 0 (after+416*np), cntGo sizes g 0⟩

noncomputable def routeLeaf (records : ℕ) (accept : ℕ → Bool) (v i : ℕ) : Bool :=
  let kind := fld (fld records (28*i) 28) 0 2
  (kind == 1 || kind == 2) || accept (v % 2^288)

/-- Use the original class index and 28-bit leaf record. The callback sees
only the low 288 support-dart bits, with the auxiliary vertex flags removed. -/
noncomputable def check (t hint : ℕ) (accept : ℕ → Bool) : Bool :=
  let p := read t hint
  unionsGo (routeLeaf p.records accept) p.classes 0 0 1

/-- Pair the two finite traversals *before* extracting a union. Their
resulting certificates refer to the same union index, including duplicate
or noncanonical hints. -/
private theorem paired {f g : ℕ → ℕ → Bool} (classes : List ℕ) (v i b : ℕ)
    (hf : unionsGo f classes v i b = true) (hg : unionsGo g classes v i b = true) :
    unionsGo (fun V I => f V I && g V I) classes v i b = true := by
  induction classes generalizing v i b with
  | nil =>
    change bor (Nat.beq (v % 2^288) 0) (f v i && g v i) = true
    change bor (Nat.beq (v % 2^288) 0) (f v i) = true at hf
    change bor (Nat.beq (v % 2^288) 0) (g v i) = true at hg
    cases h : Nat.beq (v % 2^288) 0 <;> simp_all [bor]
  | cons c cs ih =>
    obtain ⟨f0,f1⟩ := band_true hf
    obtain ⟨g0,g1⟩ := band_true hg
    change band _ _ = true
    rw [band_eq]
    exact Bool.and_eq_true_iff.mpr ⟨ih v i (2*b) f0 g0, ih (v ||| c) (i+b) (2*b) f1 g1⟩

private theorem obstructed_of_small_tag {t L m PT nd V rec : ℕ} {S : ℕ → Prop}
    (hder : ∀ k, k < m → Der true t (eA (ent L k)) (eB (ent L k)) (eC (ent L k)) (eS (ent L k)))
    (hS : ∀ d, S d ↔ d < 288 ∧ V.testBit d = true)
    (hsmall : fld rec 0 2 = 1 ∨ fld rec 0 2 = 2)
    (h : leafB t L m PT nd V rec = true) : Single S ∨ Pair t S := by
  rcases bor_true h with h1 | h2
  · exact Or.inl (singleB_true hS (band_true h1).2)
  · rcases bor_true h2 with h2 | h3
    · exact Or.inr (pairB_true hS hder (band_true h2).2)
    · have he : fld rec 0 2 = 3 := Nat.eq_of_beq_eq_true (band_true h3).1
      omega

/-- Any actual nonempty closed set either has one of the proved local
obstructions or has an explicitly checked support mask. -/
theorem check_sound {t hint : ℕ} {accept : ℕ → Bool}
    (base : supportB t hint = true) (route : check t hint accept = true)
    {S : ℕ → Prop} (hS : SClosed t S) (hne : ∃ d, S d) :
    ∃ mask, mask < 2^288 ∧ (∀ d, S d ↔ mask.testBit d = true) ∧
      (Single S ∨ Pair t S ∨ accept mask = true) := by
  let p := read t hint
  have h : supportGo t p.faces p.entries p.entryCount p.records p.bounds p.classes p.darts = true := base
  have r : unionsGo (routeLeaf p.records accept) p.classes 0 0 1 = true := route
  obtain ⟨hcover, rest⟩ := band_true h
  obtain ⟨_, rest⟩ := band_true rest
  obtain ⟨hwalk, rest⟩ := band_true rest
  obtain ⟨hentries, hl⟩ := band_true rest
  have hw f (hf : f ∈ p.faces) := walkB_true (allL_true hwalk f hf)
  have deriv := entries_sound hw hentries
  have cl : Classes t p.classes p.darts := compsGo_classes ..
  obtain ⟨T, hT, nonzero, same, _⟩ := (coverGo_closed_sets cl hcover).2 S hS hne
  rcases unionsGo_sound (paired p.classes 0 0 1 hl r) T hT with empty | ⟨i, hp⟩
  · exact (nonzero empty).elim
  · let V := T.foldl (fun a c => a ||| c) 0
    let mask := V % 2^288
    refine ⟨mask,Nat.mod_lt _ (Nat.two_pow_pos _),fun d => ?_,?_⟩
    · rw [same]
      simp only [mask,V,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
    · obtain ⟨leaf, passed⟩ := Bool.and_eq_true_iff.mp hp
      change routeLeaf p.records accept V i = true at passed
      simp only [routeLeaf,Bool.or_eq_true_iff,beq_iff_eq] at passed
      rcases passed with tag | yes
      · rcases obstructed_of_small_tag deriv same tag leaf with one | two
        · exact Or.inl one
        · exact Or.inr (Or.inl two)
      · exact Or.inr (Or.inr yes)

/-- Prefer an explicitly identified negative four-cycle. Other surviving
supports have their own checked Schur or geometric certificate. -/
noncomputable def routedSupportB (t hint : ℕ) (resolved : ℕ → Bool) : Bool :=
  check t hint (fun mask => negativeFourB mask || resolved mask)

theorem routedSupportB_sound {t hint : ℕ} {resolved : ℕ → Bool} {S : ℕ → Prop}
    (base : supportB t hint = true) (route : routedSupportB t hint resolved = true)
    (hS : SClosed t S) (hne : ∃ d, S d) :
    ∃ mask, mask < 2^288 ∧ (∀ d, S d ↔ mask.testBit d = true) ∧
      (Single S ∨ Pair t S ∨ NegativeFourSupport S ∨ resolved mask = true) := by
  obtain ⟨mask, bound, bits, out⟩ := check_sound base route hS hne
  refine ⟨mask,bound,bits,out.imp_right (Or.imp_right fun yes => ?_)⟩
  exact (Bool.or_eq_true_iff.mp yes).imp (negativeFourB_sound bits) id

/-- A weaker alternative for a consumer that proves the geometric
classification of all degree-two supports independently. -/
theorem twoRegular_or_resolved {t hint : ℕ} {resolved : ℕ → Bool} {S : ℕ → Prop}
    (base : supportB t hint = true)
    (route : check t hint (fun mask => twoRegularB mask || resolved mask) = true)
    (hS : SClosed t S) (hne : ∃ d, S d) :
    ∃ mask, mask < 2^288 ∧ (∀ d, S d ↔ mask.testBit d = true) ∧
      (Single S ∨ Pair t S ∨ TwoRegularSupport S ∨ resolved mask = true) := by
  obtain ⟨mask,bound,bits,out⟩ := check_sound base route hS hne
  refine ⟨mask,bound,bits,out.imp_right (Or.imp_right fun yes => ?_)⟩
  exact (Bool.or_eq_true_iff.mp yes).imp (twoRegularB_sound bound bits) id

/-- The extra pass for a block reuses its original table, indices and hint stream. -/
noncomputable def checkedChunk (tab is hints : List ℕ) (accept : ℕ → ℕ → Bool) : Bool :=
  all2 (fun i h => check (Census.PackedDisk.entry tab i) h (accept i)) is hints

/-- Extract the original checked hint at the same list position as the map.
The proof traverses the index list and does not reduce any hint numeral. -/
theorem supportB_at {tab is hs : List ℕ} (base : supportChunk tab is hs = true)
    {k i h : ℕ} (hi : is[k]? = some i) (hh : hs[k]? = some h) :
    supportB (Census.PackedDisk.entry tab i) h = true := by
  induction is generalizing hs k with
  | nil => simp at hi
  | cons a is ih =>
    cases hs with
    | nil => simp at hh
    | cons b hs =>
      have both := band_true (a := supportB (Census.PackedDisk.entry tab a) b)
        (b := supportChunk tab is hs) base
      cases k with
      | zero =>
        obtain rfl : a = i := Option.some.inj hi
        obtain rfl : b = h := Option.some.inj hh
        exact both.1
      | succ k => exact ih both.2 hi hh

private theorem paired_rows {f g : ℕ → ℕ → Bool} (is hs : List ℕ)
    (hf : all2 f is hs = true) (hg : all2 g is hs = true) :
    all2 (fun i h => f i h && g i h) is hs = true := by
  induction is generalizing hs with
  | nil => rfl
  | cons i is ih =>
    cases hs with
    | nil => contradiction
    | cons h hs =>
      obtain ⟨hfi,hfs⟩ := band_true hf
      obtain ⟨hgi,hgs⟩ := band_true hg
      change band (f i h && g i h) _ = true
      rw [band_eq]
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hfi,hgi⟩,ih hs hfs hgs⟩

theorem checkedChunk_sound {tab is hints : List ℕ} {accept : ℕ → ℕ → Bool}
    (base : supportChunk tab is hints = true) (route : checkedChunk tab is hints accept = true)
    {i : ℕ} (hi : i ∈ is) {S : ℕ → Prop}
    (hS : SClosed (Census.PackedDisk.entry tab i) S) (hne : ∃ d, S d) :
    ∃ mask, mask < 2^288 ∧ (∀ d, S d ↔ mask.testBit d = true) ∧
      (Single S ∨ Pair (Census.PackedDisk.entry tab i) S ∨ accept i mask = true) := by
  obtain ⟨h,hb⟩ := all2_true (paired_rows is hints base route) i hi
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hb
  exact check_sound (hint := h) a b hS hne

noncomputable def routedChunk (tab is hints : List ℕ) (resolved : ℕ → ℕ → Bool) : Bool :=
  checkedChunk tab is hints (fun i m => negativeFourB m || resolved i m)

theorem routedChunk_sound {tab is hints : List ℕ} {resolved : ℕ → ℕ → Bool}
    (base : supportChunk tab is hints = true) (route : routedChunk tab is hints resolved = true)
    {i : ℕ} (hi : i ∈ is) {S : ℕ → Prop}
    (hS : SClosed (Census.PackedDisk.entry tab i) S) (hne : ∃ d, S d) :
    ∃ mask, mask < 2^288 ∧ (∀ d, S d ↔ mask.testBit d = true) ∧
      (Single S ∨ Pair (Census.PackedDisk.entry tab i) S ∨ NegativeFourSupport S ∨ resolved i mask = true) := by
  obtain ⟨mask,bound,bits,out⟩ := checkedChunk_sound base route hi hS hne
  refine ⟨mask,bound,bits,out.imp_right (Or.imp_right fun yes => ?_)⟩
  exact (Bool.or_eq_true_iff.mp yes).imp (negativeFourB_sound bits) id

theorem twoRegularChunk_sound {tab is hints : List ℕ} {resolved : ℕ → ℕ → Bool}
    (base : supportChunk tab is hints = true)
    (route : checkedChunk tab is hints (fun i mask => twoRegularB mask || resolved i mask) = true)
    {i : ℕ} (hi : i ∈ is) {S : ℕ → Prop}
    (hS : SClosed (Census.PackedDisk.entry tab i) S) (hne : ∃ d, S d) :
    ∃ mask, mask < 2^288 ∧ (∀ d, S d ↔ mask.testBit d = true) ∧
      (Single S ∨ Pair (Census.PackedDisk.entry tab i) S ∨ TwoRegularSupport S ∨ resolved i mask = true) := by
  obtain ⟨mask,bound,bits,out⟩ := checkedChunk_sound base route hi hS hne
  refine ⟨mask,bound,bits,out.imp_right (Or.imp_right fun yes => ?_)⟩
  exact (Bool.or_eq_true_iff.mp yes).imp (twoRegularB_sound bound bits) id

end LinePackings.Certificates.SupportMask
