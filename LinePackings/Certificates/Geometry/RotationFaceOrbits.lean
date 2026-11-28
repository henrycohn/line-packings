module

public import LinePackings.Certificates.Map.AngleStatement
public import Mathlib.Data.List.Cycle
import LinePackings.Certificates.Map.AngleSound

/-! # All closed faces of a packed rotation

The rotation is injective on its darts. Consequently each lifted face step
has at most one successor. A simple closed walk containing a given dart is
therefore determined up to a cyclic change of starting dart. This permits a
finite list of face words to certify statements about every closed face.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

private theorem lastN_cons_eq (a : ℕ) (l : List ℕ) :
    lastN (a :: l) = (a :: l).getLast (by simp) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => exact ih b

private theorem walkFrom_iff_isChain {t a : ℕ} {l : List ℕ} :
    WalkFrom t a l ↔ (a :: l).IsChain (FStep t) := by
  induction l generalizing a with
  | nil => simp [WalkFrom]
  | cons b l ih => rw [WalkFrom,List.isChain_cons_cons,ih]

/-- The stored closing step is the cyclic chain understood by Mathlib. -/
theorem closed_iff_chain (t : ℕ) (l : List ℕ) :
    WalkFrom t (lastN l) l ↔ Cycle.Chain (FStep t) l := by
  cases l with
  | nil => rfl
  | cons a l =>
    rw [Cycle.chain_ne_nil _ (by simp),walkFrom_iff_isChain,lastN_cons_eq]

/-- A change of starting dart preserves the face predicate. -/
theorem Face.of_isRotated {t : ℕ} {f g : List ℕ} (hf : Face t f) (h : f.IsRotated g) :
    Face t g := by
  refine ⟨h.perm.length_eq ▸ hf.1, (closed_iff_chain _ _).mpr ?_, h.nodup_iff.mp hf.2.2⟩
  have he : (f : Cycle ℕ) = (g : Cycle ℕ) := Cycle.coe_eq_coe.mpr h
  rw [← he]
  exact (closed_iff_chain _ _).mp hf.2.1

private theorem first_return_eq {t z : ℕ}
    (hstep : ∀ ⦃d e e'⦄, FStep t d e → FStep t d e' → e = e')
    (l m : List ℕ) (hl : z ∉ l) (hm : z ∉ m) {a : ℕ}
    (wl : WalkFrom t a (l ++ [z])) (wm : WalkFrom t a (m ++ [z])) : l = m := by
  induction l generalizing a m with
  | nil =>
    cases m with
    | nil => rfl
    | cons b m => exact (hm ((hstep wl.1 wm.1) ▸ List.mem_cons_self)).elim
  | cons b l ih =>
    cases m with
    | nil => exact (hl ((hstep wm.1 wl.1) ▸ List.mem_cons_self)).elim
    | cons c m =>
      obtain rfl := hstep wl.1 wm.1
      exact congrArg (b :: ·) (ih m (fun hz => hl (List.mem_cons_of_mem _ hz))
        (fun hz => hm (List.mem_cons_of_mem _ hz)) wl.2 wm.2)

private theorem rotated_start {a : ℕ} {l : List ℕ} (ha : a ∈ l) :
    ∃ r, l.IsRotated (a :: r) := by
  obtain ⟨p,q,h, _⟩ := List.eq_append_cons_of_mem ha
  exact ⟨q ++ p, h ▸ List.isRotated_append⟩

private theorem walk_prefix {t : ℕ}
    (hstep : ∀ ⦃d e e'⦄, FStep t d e → FStep t d e' → e = e')
    {a : ℕ} {xs ys : List ℕ} (hx : WalkFrom t a xs) (hy : WalkFrom t a ys)
    (hle : xs.length ≤ ys.length) : xs.IsPrefix ys := by
  induction xs generalizing a ys with
  | nil => exact List.nil_prefix
  | cons b xs ih =>
    cases ys with
    | nil => simp at hle
    | cons c ys =>
      exact List.cons_prefix_cons.mpr
        ⟨hstep hx.1 hy.1, ih hx.2 ((hstep hx.1 hy.1).symm ▸ hy.2) (Nat.le_of_succ_le_succ hle)⟩

/-- Two faces through a common lifted dart traverse the same cycle. -/
theorem Face.isRotated_of_mem {t a : ℕ} {f g : List ℕ} (hf : Face t f) (hg : Face t g)
    (hstep : ∀ ⦃d e e'⦄, FStep t d e → FStep t d e' → e = e')
    (haf : a ∈ f) (hag : a ∈ g) : f.IsRotated g := by
  obtain ⟨p,hp⟩ := rotated_start haf
  obtain ⟨q,hq⟩ := rotated_start hag
  have fp := hf.of_isRotated hp
  have gq := hg.of_isRotated hq
  have closes {l : List ℕ} (h : Face t (a :: l)) : WalkFrom t a (l ++ [a]) :=
    walkFrom_iff_isChain.mpr ((closed_iff_chain _ _).mp h.2.1)
  have he := first_return_eq hstep p q (List.nodup_cons.mp fp.2.2).1
    (List.nodup_cons.mp gq.2.2).1 (closes fp) (closes gq)
  exact hp.trans (he.symm ▸ hq.symm)

/-- On the positive sheet a face uses the inverse rotation, and on the other
sheet it uses the forward rotation. Injectivity on actual darts suffices. -/
theorem fstep_right_unique {t : ℕ}
    (hinj : ∀ i, Dart t i → ∀ j, Dart t j → nxt t i = nxt t j → i = j)
    {d e e' : ℕ} (he : FStep t d e) (he' : FStep t d e') : e = e' := by
  obtain ⟨_,hle,hs,hr⟩ := fstep_iff.mp he
  obtain ⟨_,hle',hs',hr'⟩ := fstep_iff.mp he'
  have hsheets := hs.trans hs'.symm
  have hlow : e % 288 = e' % 288 := by
    by_cases hz : e / 288 = 0
    · rw [ite_eq_left hz] at hr
      rw [ite_eq_left (hsheets.symm.trans hz)] at hr'
      exact hinj _ (ldart_iff.mp hle).2 _ (ldart_iff.mp hle').2 (hr.trans hr'.symm)
    · rw [ite_eq_right hz] at hr
      rw [ite_eq_right (fun h => hz (hsheets.trans h))] at hr'
      exact hr.trans hr'.symm
  omega

/-- A list of oriented face orbits of the full spherical cover. -/
structure FaceOrbits (t : ℕ) (fs : List (List ℕ)) : Prop where
  faces : ∀ f ∈ fs, Face t f
  disjoint : fs.Pairwise List.Disjoint
  cover : ∀ d, LDart t d → ∃ f ∈ fs, d ∈ f
  step : ∀ ⦃d e e'⦄, FStep t d e → FStep t d e' → e = e'

/-- Check the cycles, disjointness and completeness on both sheets, and
injectivity of the vertex rotation on its domain. -/
noncomputable def checkFaceOrbits (t : ℕ) (fs : List (List ℕ)) : Bool :=
  fs.all (faceB t) && decide fs.flatten.Nodup &&
    (orAll fs == (dmask t ||| (dmask t <<< 288))) &&
    decide ((((List.range 288).filter (dartB t)).map (nxt t)).Nodup)

theorem faceOrbits_of_check {t : ℕ} {fs : List (List ℕ)} (h : checkFaceOrbits t fs = true) :
    FaceOrbits t fs := by
  simp only [checkFaceOrbits,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hfaces,hnodup⟩,hmask⟩,hinj⟩ := h
  refine ⟨fun f hf => faceB_true (hfaces f hf), (List.nodup_flatten.mp hnodup).2, ?_, ?_⟩
  · exact fun d hd => orAll_mem (hmask ▸ cover_testBit hd)
  · apply fstep_right_unique
    have mem {d : ℕ} (hd : Dart t d) : d ∈ (List.range 288).filter (dartB t) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (dart_iff.mp hd).1,hd⟩
    exact fun _ hi _ hj he => List.inj_on_of_nodup_map hinj (mem hi) (mem hj) he

/-- The predecessor of the positive lift of a dart is a genuine dart. Its
reverse is the next dart in the projected vertex rotation. -/
theorem FaceOrbits.nxt_closed {t : ℕ} {fs : List (List ℕ)} (h : FaceOrbits t fs)
    (hrev : ∀ d, Dart t d → Dart t (rev d)) {d : ℕ} (hd : Dart t d) : Dart t (nxt t d) := by
  have hb := (dart_iff.mp hd).1
  have lifted : LDart t d := ldart_iff.mpr ⟨by omega,by rwa [Nat.mod_eq_of_lt hb]⟩
  obtain ⟨f,hf,hdf⟩ := h.cover d lifted
  obtain ⟨l,hr⟩ := rotated_start hdf
  have hface := (h.faces _ hf).of_isRotated hr
  obtain ⟨hprev,_,_,he⟩ := fstep_iff.mp hface.2.1.1
  rw [ite_eq_left (Nat.div_eq_of_lt hb),Nat.mod_eq_of_lt hb] at he
  exact he.symm ▸ hrev _ (ldart_iff.mp hprev).2

private theorem eq_of_common_of_disjoint {fs : List (List ℕ)} (h : fs.Pairwise List.Disjoint)
    {f g : List ℕ} {a : ℕ} (hf : f ∈ fs) (hg : g ∈ fs) (ha : a ∈ f) (hb : a ∈ g) : f = g := by
  induction fs with
  | nil => simp at hf
  | cons w ws ih =>
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hf with hw | hfw
    · rcases List.mem_cons.mp hg with hw' | hgw
      · exact hw.trans hw'.symm
      · exact ((hd g hgw) (hw ▸ ha) hb).elim
    · rcases List.mem_cons.mp hg with hw | hgw
      · exact ((hd f hfw) (hw ▸ hb) ha).elim
      · exact ih ht hfw hgw

/-- Every simple closed face has exactly one representative in the enumeration. -/
theorem FaceOrbits.face_iff {t : ℕ} {fs : List (List ℕ)} (h : FaceOrbits t fs) (f : List ℕ) :
    Face t f ↔ ∃! g, g ∈ fs ∧ f.IsRotated g := by
  constructor
  · intro hf
    cases f with
    | nil => exact (Nat.not_succ_le_zero _ hf.1).elim
    | cons a as =>
      have hda := (fstep_iff.mp hf.2.1.1).2.1
      obtain ⟨g,hg,hag⟩ := h.cover a hda
      refine ⟨g,⟨hg,hf.isRotated_of_mem (h.faces _ hg) h.step List.mem_cons_self hag⟩,?_⟩
      rintro g' ⟨hg',hr⟩
      exact eq_of_common_of_disjoint h.disjoint hg' hg (hr.mem_iff.mp List.mem_cons_self) hag
  · rintro ⟨g,⟨hg,hr⟩,_⟩
    exact (h.faces _ hg).of_isRotated hr.symm

/-- Seven successive steps avoiding the initial dart lie on a face with
at least eight sides. -/
theorem FaceOrbits.exists_long_face {t : ℕ} {fs : List (List ℕ)} (h : FaceOrbits t fs)
    (hlong : LongFace t) : ∃ f ∈ fs, 8 ≤ f.length := by
  obtain ⟨a,l,ha,hlen,hl,hnoreturn⟩ := hlong
  obtain ⟨f,hf,haf⟩ := h.cover a ha
  obtain ⟨p,hp⟩ := rotated_start haf
  have hface := (h.faces _ hf).of_isRotated hp
  have hwalk : WalkFrom t a (p ++ [a]) :=
    walkFrom_iff_isChain.mpr ((closed_iff_chain _ _).mp hface.2.1)
  refine ⟨f,hf,?_⟩
  by_contra! hshort
  have he := hp.perm.length_eq
  have hlen' : (p ++ [a]).length ≤ l.length := by
    simp only [List.length_cons] at he
    simp only [List.length_append,List.length_singleton]
    omega
  exact hnoreturn _ ((walk_prefix h.step hwalk hl hlen').subset List.mem_concat_self) rfl

/-- Even if a supplied short closing walk repeats vertices, its first return
around the simple face takes no more steps. -/
theorem Face.length_le_five_of_isoFace {N t : ℕ} {f : List ℕ} (hf : Face t f)
    (hstep : ∀ ⦃d e e'⦄, FStep t d e → FStep t d e' → e = e') (hiso : IsoFace N t) :
    f.length ≤ 5 := by
  cases f with
  | nil => decide
  | cons a p =>
    obtain ⟨g,hag,hglen,hg⟩ := hiso.2 a (fstep_iff.mp hf.2.1.1).2.1
    obtain ⟨q,hr⟩ := rotated_start hag
    have hc := (closed_iff_chain _ _).mp hg
    rw [Cycle.coe_eq_coe.mpr hr] at hc
    have hwq : WalkFrom t a (q ++ [a]) := walkFrom_iff_isChain.mpr hc
    have hwp := hf.2.1.2
    by_contra! hlong
    have he := hr.perm.length_eq
    have hle : (q ++ [a]).length ≤ p.length := by
      simp only [List.length_cons] at he hlong
      simp only [List.length_append,List.length_singleton]
      omega
    exact (List.nodup_cons.mp hf.2.2).1 ((walk_prefix hstep hwq hwp hle).subset List.mem_concat_self)

theorem FaceOrbits.length_le_five_of_isoFace {N t : ℕ} {fs : List (List ℕ)}
    (h : FaceOrbits t fs) (hiso : IsoFace N t) {f : List ℕ} (hf : Face t f) : f.length ≤ 5 :=
  hf.length_le_five_of_isoFace h.step hiso

/-- The labelled tail of a lifted packed dart, encoded as twice the
projective vertex plus its sheet. -/
def tailLabel (d : ℕ) : ℕ := 2 * (d % 288 / 24) + d / 288

/-- Check the cyclic face correspondence once on the orbit representatives,
then apply it at any starting dart of an arbitrary face. -/
theorem FaceOrbits.exists_word {t : ℕ} {fs : List (List ℕ)} (h : FaceOrbits t fs)
    {α : Type*} (words : List (List α)) (label : α → ℕ)
    (hwords : fs.all (fun g =>
      words.any (fun w => decide ((g.map tailLabel).IsRotated (w.map label)))) = true)
    {f : List ℕ} (hf : Face t f) :
    ∃ w ∈ words, (f.map tailLabel).IsRotated (w.map label) := by
  obtain ⟨g,⟨hg,hfg⟩,_⟩ := (h.face_iff f).mp hf
  obtain ⟨w,hw,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hwords _ hg)
  exact ⟨w,hw,(hfg.map tailLabel).trans (of_decide_eq_true he)⟩

end LinePackings.Certificates.Map
