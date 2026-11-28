module

public import LinePackings.Certificates.Geometry.RotationDarts
public import LinePackings.Certificates.Map.SupportStatement
public import LinePackings.Certificates.Geometry.StressChains
import LinePackings.Certificates.Map.SupportSound
import Mathlib.Data.Fintype.Card

/-! # The positive support of a stress in packed dart labels

A contact weight belongs to an unordered pair. Encoding it in both
directions gives exactly the closed dart support tested by the certificates.
-/

@[expose] public section

namespace LinePackings.Certificates

open LinePackings.Certificates.Map Census

noncomputable def contactDartCode {N : ℕ} (X : Configuration 3 N) (i j : Fin N) : ℕ :=
  24*i.val + 2*j.val + (decide (inner ℝ (X i) (X j) < 0)).toNat

theorem contactDartCode_parts {N : ℕ} (hn : N ≤ 12) (X : Configuration 3 N) (i j : Fin N) :
    contactDartCode X i j / 24 = i.val ∧ hd (contactDartCode X i j) = j.val := by
  have hj := j.isLt
  change _ / 24 = i.val ∧ contactDartCode X i j % 24 / 2 = j.val
  unfold contactDartCode
  cases (decide (inner ℝ (X i) (X j) < 0)) <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

private theorem rev_contactDartCode {N : ℕ} (hn : N ≤ 12) (X : Configuration 3 N) (i j : Fin N) :
    rev (contactDartCode X i j) = contactDartCode X j i := by
  obtain ⟨h₁,h₂⟩ := contactDartCode_parts hn X i j
  change 24*hd (contactDartCode X i j) + 2*(contactDartCode X i j / 24) + contactDartCode X i j % 2 = _
  rw [h₁,h₂]
  let bit := (decide (inner ℝ (X i) (X j) < 0)).toNat
  have hbit : bit < 2 := by dsimp [bit]; cases (decide (inner ℝ (X i) (X j) < 0)) <;> decide
  have hs : inner ℝ (X j) (X i) = inner ℝ (X i) (X j) := real_inner_comm _ _
  simp only [contactDartCode,hs]
  change 24 * j.val + 2 * i.val + (24*i.val+2*j.val+bit)%2 = 24*j.val+2*i.val+bit
  omega

theorem incident_opposite {N : ℕ} {X : Configuration 3 N} {i : Fin N}
    (p : IncidentContact X i) : ∃ q : IncidentContact X p.other, q.val = p.val ∧ q.other = i := by
  rcases p.endpoints with he | he
  · have ha : p.val.val.val.1 = i := congrArg Prod.fst he
    have hb : p.val.val.val.2 = p.other := congrArg Prod.snd he
    have hne : p.val.val.val.1 ≠ p.other := fun h => p.val.val.property.ne (h.trans hb.symm)
    refine ⟨⟨p.val,Or.inr hb⟩,rfl,?_⟩
    change (if p.val.val.val.1 = p.other then p.val.val.val.2 else p.val.val.val.1) = i
    rw [ite_eq_right hne,ha]
  · have ha : p.val.val.val.1 = p.other := congrArg Prod.fst he
    have hb : p.val.val.val.2 = i := congrArg Prod.snd he
    refine ⟨⟨p.val,Or.inl ha⟩,rfl,?_⟩
    change (if p.val.val.val.1 = p.other then p.val.val.val.2 else p.val.val.val.1) = i
    rw [ite_eq_left ha,hb]

/-- Positive contact pairs, with both directed dart labels. -/
def stressDarts {N : ℕ} (X : Configuration 3 N) (weight : (contactsAt X (coherence X)) → ℝ)
    (d : ℕ) : Prop :=
  ∃ i : Fin N, ∃ p : IncidentContact X i, d = contactDartCode X i p.other ∧ 0 < weight p.val

/-- The vertices used by a packed positive dart are precisely the
endpoints of positive-weight contacts in the packing. -/
theorem exists_stressDart_at_iff {N : ℕ} (hn : N ≤ 12) (X : Configuration 3 N)
    (weights : (contactsAt X (coherence X)) → ℝ) (i : Fin N) :
    (∃ d, stressDarts X weights d ∧ d/24 = i.val) ↔
      ∃ p : IncidentContact X i, 0 < weights p.val := by
  constructor
  · rintro ⟨_,⟨j,p,rfl,hp⟩,hj⟩
    obtain rfl : j = i := Fin.ext ((contactDartCode_parts hn X j p.other).1.symm.trans hj)
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨_,⟨i,p,rfl,hp⟩,(contactDartCode_parts hn X i p.other).1⟩

theorem contactDartCode_injective {N : ℕ} (hn : N ≤ 12) (X : Configuration 3 N)
    {i j k l : Fin N} (h : contactDartCode X i j = contactDartCode X k l) : i = k ∧ j = l :=
  ⟨Fin.ext ((contactDartCode_parts hn X _ _).1.symm.trans
    ((congrArg (fun d : ℕ => d/24) h).trans (contactDartCode_parts hn X _ _).1)),
   Fin.ext ((contactDartCode_parts hn X _ _).2.symm.trans
    ((congrArg hd h).trans (contactDartCode_parts hn X _ _).2))⟩

theorem stressDarts_code {N : ℕ} (hn : N ≤ 12) (X : Configuration 3 N)
    (weight : (contactsAt X (coherence X)) → ℝ) {i : Fin N} (p : IncidentContact X i) :
    stressDarts X weight (contactDartCode X i p.other) ↔ 0 < weight p.val := by
  constructor
  · rintro ⟨j,q,h,hq⟩
    obtain ⟨rfl,he⟩ := contactDartCode_injective hn X h
    exact IncidentContact.other_injective he ▸ hq
  · exact fun h => ⟨_,p,rfl,h⟩

private theorem stressDarts_rev {N : ℕ} (hn : N ≤ 12) (X : Configuration 3 N)
    (weight : (contactsAt X (coherence X)) → ℝ) {d : ℕ} (h : stressDarts X weight d) :
    stressDarts X weight (rev d) := by
  obtain ⟨i,p,rfl,hp⟩ := h
  obtain ⟨q,hq,hi⟩ := incident_opposite p
  exact ⟨p.other,q,by rw [rev_contactDartCode hn,hi],hq ▸ hp⟩

private noncomputable def pairDart {N : ℕ} (X : Configuration 3 N) (e : PackingPair N) (b : Bool) : ℕ :=
  if b then contactDartCode X e.val.2 e.val.1 else contactDartCode X e.val.1 e.val.2

private theorem pairDart_injective {N : ℕ} (hn : N ≤ 12) (X : Configuration 3 N) :
    Function.Injective (fun p : PackingPair N × Bool => pairDart X p.1 p.2) := by
  rintro ⟨⟨⟨i,j⟩,hij⟩,a⟩ ⟨⟨⟨k,l⟩,hkl⟩,b⟩ he
  cases a <;> cases b <;>
    obtain ⟨rfl,rfl⟩ := contactDartCode_injective hn X he <;> first | rfl | exact (lt_asymm hij hkl).elim

section

variable {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
variable (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
variable (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
variable (hc : 0 < coherence (s.inRotation w))

include hm ht hc

private theorem dart_of_contact (i : Fin N) (p : IncidentContact (s.inRotation w) i) :
    Dart t (contactDartCode (s.inRotation w) i p.other) := by
  let X := s.inRotation w
  obtain ⟨hne,he⟩ := (projectiveContactGraph_adj_iff ..).mp p.contact_adj
  change |inner ℝ (X i) (X p.other)| = coherence X at he
  change 0 < coherence X at hc
  apply (s.rotation_dart_iff hm ht hc ..).mpr
  refine ⟨hne.symm,?_⟩
  change inner ℝ (X i) (X p.other) = if decide (inner ℝ (X i) (X p.other) < 0) then -coherence X else coherence X
  rcases (abs_eq hc.le).mp he with h | h
  · simp only [h,not_lt_of_ge hc.le,decide_false,Bool.false_eq_true,ite_false]
  · simp only [h,neg_lt_zero.mpr hc,decide_true,ite_true]

private theorem decode_contact {d : ℕ} (h : Dart t d) :
    ∃ i : Fin N, ∃ p : IncidentContact (s.inRotation w) i, d = contactDartCode (s.inRotation w) i p.other := by
  let X := s.inRotation w
  change 0 < coherence X at hc
  have bounds := ht.ends _ h
  let i : Fin N := ⟨d/24,bounds.1.trans_le (ht.order ▸ ht.fits)⟩
  let j : Fin N := ⟨hd d,bounds.2.trans_le (ht.order ▸ ht.fits)⟩
  let b := decide (d%2 = 1)
  have hb : b.toNat = d % 2 := by
    dsimp [b]
    by_cases hh : d%2 = 1
    · simp [hh]
    · simp [hh]
      omega
  have hcode : 24*i.val + 2*j.val + b.toNat = d := by
    change 24*(d/24)+2*(d%24/2)+b.toNat=d
    rw [hb]; omega
  have hex := (s.rotation_dart_iff hm ht hc i j b).mp (hcode.symm ▸ h)
  change i ≠ j ∧ inner ℝ (X i) (X j) = if b then -coherence X else coherence X at hex
  obtain ⟨hne,he⟩ := hex
  have habs : |inner ℝ (X i) (X j)| = coherence X := by rw [he]; cases b <;> simp [abs_of_pos hc]
  obtain ⟨p,hp⟩ := IncidentContact.exists_of_adj ((projectiveContactGraph_adj_iff ..).mpr ⟨hne.symm,habs⟩)
  refine ⟨i,p,?_⟩
  rw [contactDartCode,hp,← hcode]
  change 24*i.val + 2*j.val + b.toNat = 24*i.val + 2*j.val + (decide (inner ℝ (X i) (X j) < 0)).toNat
  rw [he]; cases b <;> simp [hc,not_lt_of_ge hc.le]

private theorem incident_card_of_triv (hn : N ≤ 12) (i : Fin N) (h : Triv t i.val) :
    Nat.card (IncidentContact (s.inRotation w) i) = 3 := by
  classical
  let X := s.inRotation w
  obtain ⟨x,y,z,hxy,hyz,hz,hdart⟩ := h
  let slots : Finset ℕ := {x,y,z}
  have hslots (a : ℕ) (ha : a < 24) : Dart t (24*i.val+a) ↔ a ∈ slots := by
    simpa only [slots,Finset.mem_insert,Finset.mem_singleton] using hdart a ha
  let slot (p : IncidentContact X i) := contactDartCode X i p.other % 24
  have slot_eq (p : IncidentContact X i) : 24*i.val + slot p = contactDartCode X i p.other := by
    have hp := (contactDartCode_parts hn X i p.other).1
    dsimp only [slot]
    omega
  let f (p : IncidentContact X i) : slots := ⟨slot p,(hslots _ (Nat.mod_lt _ (by decide))).mp
    ((slot_eq p).symm ▸ dart_of_contact s hm ht hc i p)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro p q hh
      have hslot : slot p = slot q := congrArg Subtype.val hh
      have he := (slot_eq p).symm.trans ((congrArg (fun v => 24*i.val+v) hslot).trans (slot_eq q))
      exact IncidentContact.other_injective (Fin.ext ((contactDartCode_parts hn X _ _).2.symm.trans
        ((congrArg hd he).trans (contactDartCode_parts hn X _ _).2)))
    · rintro ⟨k,hk⟩
      have h24 : k < 24 := by
        simp only [slots,Finset.mem_insert,Finset.mem_singleton] at hk; rcases hk with rfl | rfl | rfl <;> omega
      obtain ⟨j,p,hp⟩ := decode_contact s hm ht hc ((hslots k h24).mpr hk)
      have hhead : (24*i.val+k)/24 = i.val := by omega
      have hij : i = j := Fin.ext (hhead.symm.trans
        ((congrArg (fun d : ℕ => d / 24) hp).trans (contactDartCode_parts hn _ j p.other).1))
      subst j
      refine ⟨p,Subtype.ext ?_⟩
      change contactDartCode (s.inRotation w) i p.other % 24 = k
      rw [← hp]; omega
  have hcard := Nat.card_congr (Equiv.ofBijective f hbij)
  rw [Nat.card_eq_finsetCard] at hcard
  exact hcard.trans (by simp [slots,hxy.ne,hyz.ne,(hxy.trans hyz).ne])

/-- An actual nonnegative equilibrium has a closed set of positive darts.
At a trivalent vertex one positive weight forces all three. -/
theorem stressDarts_closed (hn : N ≤ 12)
    (weight : (contactsAt (s.inRotation w) (coherence (s.inRotation w))) → ℝ)
    (hw : ∀ a, 0 ≤ weight a)
    (hbalance : ∀ i, ∑ a, weight a • contactPairGradient (s.inRotation w) a.val i = 0) :
    SClosed t (stressDarts (s.inRotation w) weight) := by
  let X := s.inRotation w
  have facts := s.rotation_facts hm
  let P : LinePacking 3 N := ⟨X,facts.1⟩
  refine ⟨?_,fun _ => stressDarts_rev hn X weight,?_⟩
  · rintro _ ⟨i,p,rfl,_⟩
    exact dart_of_contact s hm ht hc i p
  · rintro _ d ⟨i,p,rfl,hp⟩ htriv hd he
    obtain ⟨j,q,rfl⟩ := decode_contact s hm ht hc hd
    have hij : j = i := Fin.ext ((contactDartCode_parts hn _ j q.other).1.symm.trans
      (he.trans (contactDartCode_parts hn _ i p.other).1))
    subst j
    rw [(contactDartCode_parts hn (s.inRotation w) i p.other).1] at htriv
    let : Fintype (IncidentContact X i) := Fintype.ofFinite _
    have h3 : Fintype.card (IncidentContact X i) = 3 :=
      Nat.card_eq_fintype_card.symm.trans (incident_card_of_triv s hm ht hc hn i htriv)
    rcases (incident_contact_stress_bounds P hc facts.2.2.2.1 i weight hw (hbalance i)).2 h3 with h | h
    · exact False.elim (hp.ne' (h p))
    · exact (stressDarts_code hn X weight q).mpr (h q)

/-- Each contact has two distinct packed directions, including when the
packing has inactive labels after the active core. -/
theorem twice_card_contacts_le_darts (hn : N ≤ 12) {l : List ℕ}
    (hall : ∀ d, Dart t d → d ∈ l) :
    2 * Fintype.card (contactsAt (s.inRotation w) (coherence (s.inRotation w))) ≤ l.length := by
  classical
  let X := s.inRotation w
  let A := ↥(contactsAt X (coherence X))
  have hmem (p : A) (b : Bool) : pairDart X p.val b ∈ l.toFinset := by
    let i := p.val.val.1
    let j := p.val.val.2
    have hij : (projectiveContactGraph X).Adj i j :=
      (projectiveContactGraph_adj_iff ..).mpr ⟨p.val.property.ne.symm,mem_contactsAt.mp p.property⟩
    apply List.mem_toFinset.mpr
    apply hall
    cases b
    · obtain ⟨q,hq⟩ := IncidentContact.exists_of_adj hij
      change Dart t (contactDartCode X i j)
      rw [← hq]
      exact dart_of_contact s hm ht hc i q
    · obtain ⟨q,hq⟩ := IncidentContact.exists_of_adj hij.symm
      change Dart t (contactDartCode X j i)
      rw [← hq]
      exact dart_of_contact s hm ht hc j q
  let f (v : A × Bool) : l.toFinset := ⟨pairDart X v.1.val v.2,hmem v.1 v.2⟩
  have hinj : Function.Injective f := by
    intro a b h
    have h' : (a.1.val,a.2) = (b.1.val,b.2) :=
      pairDart_injective hn X (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (congrArg (fun z : PackingPair N × Bool => z.2) h')
  have hle := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at hle
  rw [Nat.mul_comm]
  exact hle.trans (List.toFinset_card_le _)

omit hm ht hc in
theorem stressDarts_nonempty
    {weight : (contactsAt (s.inRotation w) (coherence (s.inRotation w))) → ℝ}
    (hweight : ∃ a, 0 < weight a) : ∃ d, stressDarts (s.inRotation w) weight d := by
  obtain ⟨a,ha⟩ := hweight
  let i := a.val.val.1
  let p : IncidentContact (s.inRotation w) i := ⟨a,Or.inl rfl⟩
  exact ⟨_,i,p,rfl,ha⟩

omit ht in
theorem not_single_stressDarts (hn : N ≤ 12)
    (weight : (contactsAt (s.inRotation w) (coherence (s.inRotation w))) → ℝ)
    (hw : ∀ a, 0 ≤ weight a)
    (hbalance : ∀ i, ∑ a, weight a • contactPairGradient (s.inRotation w) a.val i = 0) :
    ¬ Single (stressDarts (s.inRotation w) weight) := by
  rintro ⟨_,⟨i,p,rfl,hp⟩,honly⟩
  let X := s.inRotation w
  have facts := s.rotation_facts hm
  let P : LinePacking 3 N := ⟨X,facts.1⟩
  obtain ⟨q,hqp,hq⟩ := exists_second_positive_contact P hc facts.2.2.2.1 weight hw (hbalance i) p hp
  have he : contactDartCode X i q.other = contactDartCode X i p.other :=
    honly _ ((stressDarts_code hn X weight q).mpr hq) ((contactDartCode_parts hn X _ _).1.trans
      (contactDartCode_parts hn X _ _).1.symm)
  exact hqp (IncidentContact.other_injective (contactDartCode_injective hn X he).2)

omit ht in
theorem not_pair_stressDarts (hn : N ≤ 12)
    (horient : ∀ i j k : Fin N, Nz t i.val j.val k.val →
      tripleDet (s.inRotation w i) (s.inRotation w j) (s.inRotation w k) ≠ 0)
    (weight : (contactsAt (s.inRotation w) (coherence (s.inRotation w))) → ℝ)
    (hw : ∀ a, 0 ≤ weight a)
    (hbalance : ∀ i, ∑ a, weight a • contactPairGradient (s.inRotation w) a.val i = 0) :
    ¬ Pair t (stressDarts (s.inRotation w) weight) := by
  let X := s.inRotation w
  have facts := s.rotation_facts hm
  let P : LinePacking 3 N := ⟨X,facts.1⟩
  rintro ⟨_,_,⟨i,p,rfl,hp⟩,⟨j,q,rfl,_⟩,hne,hsame,honly,hdet⟩
  have hij : i = j := Fin.ext ((contactDartCode_parts hn _ i p.other).1.symm.trans
    (hsame.trans (contactDartCode_parts hn _ j q.other).1))
  subst j
  have hpq : p ≠ q := fun he => hne (he ▸ rfl)
  rw [(contactDartCode_parts hn (s.inRotation w) i p.other).1,(contactDartCode_parts hn (s.inRotation w) i p.other).2,
    (contactDartCode_parts hn (s.inRotation w) i q.other).2] at hdet
  apply horient i p.other q.other hdet
  apply two_positive_contacts_tripleDet_eq_zero P hc facts.2.2.2.1 weight hw (hbalance i) p q hpq hp
  intro a hap haq
  apply le_antisymm _ (hw _)
  apply le_of_not_gt
  intro ha
  have he := honly _ ((stressDarts_code hn X weight a).mpr ha) ((contactDartCode_parts hn X _ _).1.trans
    (contactDartCode_parts hn X _ _).1.symm)
  rcases he with he | he
  · exact hap (IncidentContact.other_injective (contactDartCode_injective hn X he).2)
  · exact haq (IncidentContact.other_injective (contactDartCode_injective hn X he).2)

/-- Trivalent propagation in a positive-stress map reaches every actual
contact, starting from any nonzero nonnegative equilibrium. -/
theorem positive_weights_of_posStress (hn : N ≤ 12) (hpos : PosStress t)
    (weight : (contactsAt (s.inRotation w) (coherence (s.inRotation w))) → ℝ)
    (hw : ∀ a, 0 ≤ weight a) (hp : ∃ a, 0 < weight a)
    (hbalance : ∀ i, ∑ a, weight a • contactPairGradient (s.inRotation w) a.val i = 0) :
    ∀ a, 0 < weight a := by
  obtain ⟨_,_,_,_,d,hd,hjoin⟩ := hpos
  have hS := stressDarts_closed s hm ht hc hn weight hw hbalance
  obtain ⟨j,hj⟩ := stressDarts_nonempty s hp
  have hr := (closed_joined hS hd (hjoin j (hS.1 j hj))).2.mp hj
  intro a
  let i := a.val.val.1
  let p : IncidentContact (s.inRotation w) i := ⟨a,Or.inl rfl⟩
  have hd' := dart_of_contact s hm ht hc i p
  exact (stressDarts_code hn _ weight p).mp ((closed_joined hS hd (hjoin _ hd')).2.mpr hr)

/-- On a matched active core every vertex has a dart. Connected trivalent
propagation therefore makes all of its vertices forced in every nonempty
closed support. This is the zero-root case of the support rule. -/
theorem posStress_implies_support (hn : N ≤ 12) (hpos : PosStress t) : Support t := by
  obtain ⟨l,hnd,hall,hsparse,d,hd,hjoin⟩ := hpos
  refine ⟨l,hnd,hall,hsparse,?_⟩
  intro S hS hnon
  obtain ⟨j,hj⟩ := hnon
  have hr := (closed_joined hS hd (hjoin j (hS.1 j hj))).2.mp hj
  have hfull (p : ℕ) (hp : Dart t p) : S p := (closed_joined hS hd (hjoin p hp)).2.mpr hr
  refine Or.inr (Or.inr ⟨[],0,Forest.nil,?_,by simpa using hsparse⟩)
  intro v hv
  let i : Fin N := ⟨v,hv.trans_le (ht.order ▸ ht.fits)⟩
  obtain ⟨j,hj⟩ := (s.rotation_active_iff hm i).mpr (ht.order ▸ hv)
  obtain ⟨p,_⟩ := IncidentContact.exists_of_adj (show (projectiveContactGraph (s.inRotation w)).Adj i j from hj)
  have h := Forced.supp (t := t) (hfull _ (dart_of_contact s hm ht hc i p))
  refine Or.inl ?_
  change Forced t S i.val
  rwa [← (contactDartCode_parts hn (s.inRotation w) i p.other).1]

end
end LinePackings.Certificates
