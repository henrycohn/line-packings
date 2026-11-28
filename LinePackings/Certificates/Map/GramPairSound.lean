module

public import LinePackings.Certificates.Map.GramPairKernel
public import LinePackings.Certificates.Map.GramVecSound

/-!
# Trees with a subdivision of the ranges of further pairs: the soundness

The tests of `LinePackings.Certificates.Map.GramPairKernel` have the test of a plain node as a parameter. Their soundness is
stated for a conclusion `Q` that an accepted plain node proves from a state that satisfies the invariant
(`gramOG_sound`). `gramPB_sound`: if the test with derivations that end with a contradiction accepts a hint for
a map, the statement `GramOrientInfeasible` of the trees with orientations holds for it.

A group of sub-nodes is sound by the argument of the leaves in `c`: for unit vectors that satisfy the system and
a state that satisfies the invariant, the inner product of the pair of the group lies in its range in the state,
hence in the range of one of the sub-nodes, whose state then satisfies the invariant (`sinv_upd`). A split is
sound by the same argument for `c` itself (`vcsubGo_sound`); its sub-nodes keep the state. The test of a node
is sound by induction on the number of the nested groups and splits (`vnodeG_sound`).
-/

public section

namespace LinePackings.Certificates.Map

section Pairs

variable {P : GPar} {t : Nat} {c : ℝ} {x : Nat → Fin 3 → ℝ} {Q : Prop}

theorem fld104_lt (X : Nat) : fld X 0 104 < 2 ^ 104 := by
  have h : Nat.sub (Nat.shiftLeft 1 104) 1 < 2 ^ 104 := by decide +kernel
  exact Nat.lt_of_le_of_lt Nat.and_le_right h

/-- The sub-nodes reach beyond the inner product of the pair only through a sub-node whose range contains
it. -/
theorem vsubGo_sound {node : Nat → Nat → Nat → Nat → Bool} {St : Nat}
    (hnode : ∀ St' m sp X, SInv t (gmat x) St' → node St' m sp X = true → Q)
    (hnv : nv t ≤ 12) (hI : SInv t (gmat x) St) {p q : Nat} (hp : p < nv t) (hq : q < nv t) :
    ∀ (k X gr : Nat), (gr : ℝ) ≤ DR * gg (gmat x) p q + 2 * DR →
      ∀ R, vsubGo node (16 * p + q) St (k + 1) X gr = R + 1 →
        (R : ℝ) < DR * gg (gmat x) p q + 2 * DR ∨ Q := by
  intro k
  induction k with
  | zero =>
    intro X gr hr R hR
    have hR' : (Bool.rec (motive := fun _ => Nat) 0 (Nat.add (rHi (fld X 0 104)) 1)
        (band (Nat.ble (rLo (fld X 0 104)) gr)
          (node (upd2 St (16 * p + q) (fld X 0 104)) (fld X 104 10) (fld X 146 9)
            (fld X 155 (fld X 114 32))))) = R + 1 := hR
    cases hc : band (Nat.ble (rLo (fld X 0 104)) gr)
        (node (upd2 St (16 * p + q) (fld X 0 104)) (fld X 104 10) (fld X 146 9)
          (fld X 155 (fld X 114 32))) with
    | false =>
      rw [hc] at hR'
      have : 0 = R + 1 := hR'
      omega
    | true =>
      rw [hc] at hR'
      obtain ⟨hlo, hfold⟩ := band_true hc
      have hRe : R = rHi (fld X 0 104) := by
        have : rHi (fld X 0 104) + 1 = R + 1 := hR'
        omega
      rw [hRe]
      by_cases hin : DR * gg (gmat x) p q + 2 * DR ≤ ((rHi (fld X 0 104) : Nat) : ℝ)
      · right
        have henc : Enc (fld X 0 104) (gg (gmat x) p q) :=
          ⟨le_trans (by exact_mod_cast Nat.le_of_ble_eq_true hlo) hr, hin⟩
        exact hnode _ _ _ _ (sinv_upd hnv hI hp hq (fld104_lt X) henc) hfold
      · exact Or.inl (not_le.mp hin)
  | succ k ih =>
    intro X gr hr R hR
    have hR' : (Bool.rec (motive := fun _ => Nat) 0
        (vsubGo node (16 * p + q) St (k + 1) (Nat.shiftRight X (Nat.add 155 (fld X 114 32)))
          (rHi (fld X 0 104)))
        (band (Nat.ble (rLo (fld X 0 104)) gr)
          (node (upd2 St (16 * p + q) (fld X 0 104)) (fld X 104 10) (fld X 146 9)
            (fld X 155 (fld X 114 32))))) = R + 1 := hR
    cases hc : band (Nat.ble (rLo (fld X 0 104)) gr)
        (node (upd2 St (16 * p + q) (fld X 0 104)) (fld X 104 10) (fld X 146 9)
          (fld X 155 (fld X 114 32))) with
    | false =>
      rw [hc] at hR'
      have : 0 = R + 1 := hR'
      omega
    | true =>
      rw [hc] at hR'
      obtain ⟨hlo, hfold⟩ := band_true hc
      by_cases hin : DR * gg (gmat x) p q + 2 * DR ≤ ((rHi (fld X 0 104) : Nat) : ℝ)
      · right
        have henc : Enc (fld X 0 104) (gg (gmat x) p q) :=
          ⟨le_trans (by exact_mod_cast Nat.le_of_ble_eq_true hlo) hr, hin⟩
        exact hnode _ _ _ _ (sinv_upd hnv hI hp hq (fld104_lt X) henc) hfold
      · exact ih _ _ (le_of_lt (not_le.mp hin)) R hR'

/-- The sub-nodes of a split reach beyond `c` only through a sub-node whose range contains `c`. -/
theorem vcsubGo_sound {node : Nat → Nat → Nat → Nat → Nat → Nat → Bool} {St : Nat}
    (hnode : ∀ (clo chi m sp X : Nat), 3 * DN ≤ 5 * clo → clo ≤ chi → 4 * chi ≤ 3 * DN → (clo : ℝ) ≤ DR * c →
      DR * c ≤ (chi : ℝ) → node clo chi St m sp X = true → Q) :
    ∀ (k X reach : Nat), (reach : ℝ) ≤ DR * c →
      ∀ R, vcsubGo node St (k + 1) X reach = R + 1 → (R : ℝ) < DR * c ∨ Q := by
  have key : ∀ (X reach : Nat), (reach : ℝ) ≤ DR * c →
      band (Nat.ble (fld X 0 56) reach)
        (band (Nat.ble (Nat.mul 3 DN) (Nat.mul 5 (fld X 0 56)))
          (band (Nat.ble (fld X 0 56) (fld X 56 56))
            (band (Nat.ble (Nat.mul 4 (fld X 56 56)) (Nat.mul 3 DN))
              (node (fld X 0 56) (fld X 56 56) St (fld X 112 10) (fld X 154 9)
                (fld X 163 (fld X 122 32)))))) = true →
      DR * c ≤ ((fld X 56 56 : Nat) : ℝ) → Q := by
    intro X reach hr hc hin
    obtain ⟨hle, r1⟩ := band_true hc
    obtain ⟨h35, r2⟩ := band_true r1
    obtain ⟨hcc, r3⟩ := band_true r2
    obtain ⟨hchi, hn⟩ := band_true r3
    exact hnode _ _ _ _ _ (Nat.le_of_ble_eq_true h35) (Nat.le_of_ble_eq_true hcc) (Nat.le_of_ble_eq_true hchi)
      (le_trans (by exact_mod_cast Nat.le_of_ble_eq_true hle) hr) hin hn
  intro k
  induction k with
  | zero =>
    intro X reach hr R hR
    have hR' : (Bool.rec (motive := fun _ => Nat) 0 (Nat.add (fld X 56 56) 1)
        (band (Nat.ble (fld X 0 56) reach)
          (band (Nat.ble (Nat.mul 3 DN) (Nat.mul 5 (fld X 0 56)))
            (band (Nat.ble (fld X 0 56) (fld X 56 56))
              (band (Nat.ble (Nat.mul 4 (fld X 56 56)) (Nat.mul 3 DN))
                (node (fld X 0 56) (fld X 56 56) St (fld X 112 10) (fld X 154 9)
                  (fld X 163 (fld X 122 32)))))))) = R + 1 := hR
    cases hc : band (Nat.ble (fld X 0 56) reach)
        (band (Nat.ble (Nat.mul 3 DN) (Nat.mul 5 (fld X 0 56)))
          (band (Nat.ble (fld X 0 56) (fld X 56 56))
            (band (Nat.ble (Nat.mul 4 (fld X 56 56)) (Nat.mul 3 DN))
              (node (fld X 0 56) (fld X 56 56) St (fld X 112 10) (fld X 154 9)
                (fld X 163 (fld X 122 32)))))) with
    | false =>
      rw [hc] at hR'
      have : 0 = R + 1 := hR'
      omega
    | true =>
      rw [hc] at hR'
      have hRe : R = fld X 56 56 := by
        have : fld X 56 56 + 1 = R + 1 := hR'
        omega
      rw [hRe]
      by_cases hin : DR * c ≤ ((fld X 56 56 : Nat) : ℝ)
      · exact Or.inr (key X reach hr hc hin)
      · exact Or.inl (not_le.mp hin)
  | succ k ih =>
    intro X reach hr R hR
    have hR' : (Bool.rec (motive := fun _ => Nat) 0
        (vcsubGo node St (k + 1) (Nat.shiftRight X (Nat.add 163 (fld X 122 32))) (fld X 56 56))
        (band (Nat.ble (fld X 0 56) reach)
          (band (Nat.ble (Nat.mul 3 DN) (Nat.mul 5 (fld X 0 56)))
            (band (Nat.ble (fld X 0 56) (fld X 56 56))
              (band (Nat.ble (Nat.mul 4 (fld X 56 56)) (Nat.mul 3 DN))
                (node (fld X 0 56) (fld X 56 56) St (fld X 112 10) (fld X 154 9)
                  (fld X 163 (fld X 122 32)))))))) = R + 1 := hR
    cases hc : band (Nat.ble (fld X 0 56) reach)
        (band (Nat.ble (Nat.mul 3 DN) (Nat.mul 5 (fld X 0 56)))
          (band (Nat.ble (fld X 0 56) (fld X 56 56))
            (band (Nat.ble (Nat.mul 4 (fld X 56 56)) (Nat.mul 3 DN))
              (node (fld X 0 56) (fld X 56 56) St (fld X 112 10) (fld X 154 9)
                (fld X 163 (fld X 122 32)))))) with
    | false =>
      rw [hc] at hR'
      have : 0 = R + 1 := hR'
      omega
    | true =>
      rw [hc] at hR'
      by_cases hin : DR * c ≤ ((fld X 56 56 : Nat) : ℝ)
      · exact Or.inr (key X reach hr hc hin)
      · exact ih _ _ (le_of_lt (not_le.mp hin)) R hR'

/-- The hypothesis on the test of a plain node: from a state that satisfies the invariant, for a range of `c`
in `[3/5, 3/4]` that contains `c`, an accepted plain node proves `Q`. -/
@[expose] def PlainOk (t : Nat) (c : ℝ) (x : Nat → Fin 3 → ℝ) (Q : Prop)
    (plain : Nat → Nat → Nat → Nat → Nat → Bool) :
    Prop :=
  ∀ (clo chi St m X : Nat), c ≤ 1 → 3 * DN ≤ 5 * clo → (clo : ℝ) ≤ DR * c → DR * c ≤ (chi : ℝ) →
    4 * chi ≤ 3 * DN → clo ≤ chi → SInv t (gmat x) St → plain clo chi St m X = true → Q

theorem c_le_one {chi : Nat} (hchi : 4 * chi ≤ 3 * DN) (h2 : DR * c ≤ (chi : ℝ)) : c ≤ 1 := by
  have hD0 := DR_pos
  have a34 : ((4 * chi : Nat) : ℝ) ≤ ((3 * DN : Nat) : ℝ) := by exact_mod_cast hchi
  push_cast at a34
  rw [DN_cast] at a34
  by_contra hn
  have := mul_lt_mul_of_pos_left (not_le.mp hn) hD0
  linarith

/-- A node that the test accepts, with a range of `c` that contains `c`, from a state that satisfies the
invariant. -/
theorem vnodeG_sound {plain : Nat → Nat → Nat → Nat → Nat → Bool} (hplain : PlainOk t c x Q plain)
    (hnv : nv t ≤ 12) :
    ∀ (d clo chi St m sp X : Nat), 3 * DN ≤ 5 * clo → clo ≤ chi → 4 * chi ≤ 3 * DN → (clo : ℝ) ≤ DR * c →
      DR * c ≤ (chi : ℝ) → SInv t (gmat x) St → vnodeG plain t d clo chi St m sp X = true → Q := by
  intro d
  induction d with
  | zero =>
    intro clo chi St m sp X h35 hle hchi h1 h2 hI h
    have h' : band (Nat.beq sp 0) (plain clo chi St m X) = true := h
    exact hplain clo chi St m X (c_le_one hchi h2) h35 h1 h2 hchi hle hI (band_true h').2
  | succ d ih =>
    intro clo chi St m sp X h35 hle hchi h1 h2 hI h
    have hrest : (Bool.rec (motive := fun _ => Bool)
        (plain clo chi St m X)
        (Bool.rec (motive := fun _ => Bool)
          (band (Nat.ble (Nat.add (Nat.div (Nat.sub sp 1) 16) 1) (nv t))
            (band (Nat.ble (Nat.add (Nat.mod (Nat.sub sp 1) 16) 1) (nv t))
              (band (bnot (Nat.beq (Nat.div (Nat.sub sp 1) 16) (Nat.mod (Nat.sub sp 1) 16)))
                (band (Nat.ble 1 m)
                  (Nat.ble (Nat.add (rHi (slot St (Nat.div (Nat.sub sp 1) 16) (Nat.mod (Nat.sub sp 1) 16))) 1)
                    (vsubGo (vnodeG plain t d clo chi) (Nat.sub sp 1) St m X
                      (rLo (slot St (Nat.div (Nat.sub sp 1) 16) (Nat.mod (Nat.sub sp 1) 16)))))))))
          (band (Nat.ble 1 m) (Nat.ble (Nat.add chi 1) (vcsubGo (vnodeG plain t d) St m X clo)))
          (Nat.beq sp 511))
        (Nat.ble 1 sp)) = true := h
    cases hsp : Nat.ble 1 sp with
    | false =>
      rw [hsp] at hrest
      exact hplain clo chi St m X (c_le_one hchi h2) h35 h1 h2 hchi hle hI hrest
    | true =>
      rw [hsp] at hrest
      cases hcs : Nat.beq sp 511 with
      | true =>
        rw [hcs] at hrest
        obtain ⟨hk, hfin⟩ := band_true hrest
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := Nat.le_of_ble_eq_true hk; omega⟩
        have hfin' : chi + 1 ≤ vcsubGo (vnodeG plain t d) St (k + 1) X clo := Nat.le_of_ble_eq_true hfin
        obtain ⟨R, hR⟩ : ∃ R, vcsubGo (vnodeG plain t d) St (k + 1) X clo = R + 1 :=
          ⟨vcsubGo (vnodeG plain t d) St (k + 1) X clo - 1, by omega⟩
        rcases vcsubGo_sound (node := vnodeG plain t d)
          (fun clo' chi' m' sp' X' a b c' d' e hn => ih clo' chi' St m' sp' X' a b c' d' e hI hn) k X clo h1 R hR
          with hlt | hq2
        · exfalso
          rw [hR] at hfin'
          have hR2 : ((chi : Nat) : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : chi ≤ R)
          linarith
        · exact hq2
      | false =>
        rw [hcs] at hrest
        obtain ⟨hp, r1⟩ := band_true hrest
        obtain ⟨hq, r2⟩ := band_true r1
        obtain ⟨hne, r3⟩ := band_true r2
        obtain ⟨hk, hfin⟩ := band_true r3
        obtain ⟨p, hpd⟩ : ∃ p, p = (sp - 1) / 16 := ⟨_, rfl⟩
        obtain ⟨q, hqd⟩ : ∃ q, q = (sp - 1) % 16 := ⟨_, rfl⟩
        have hp' : p < nv t := by
          have : (sp - 1) / 16 + 1 ≤ nv t := Nat.le_of_ble_eq_true hp
          omega
        have hq' : q < nv t := by
          have : (sp - 1) % 16 + 1 ≤ nv t := Nat.le_of_ble_eq_true hq
          omega
        have es : Nat.sub sp 1 = 16 * p + q := by
          rw [hpd, hqd]
          exact (Nat.div_add_mod (sp - 1) 16).symm
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := Nat.le_of_ble_eq_true hk; omega⟩
        have hfin' : rHi (slot St ((sp - 1) / 16) ((sp - 1) % 16)) + 1 ≤
            vsubGo (vnodeG plain t d clo chi) (Nat.sub sp 1) St (k + 1) X
              (rLo (slot St ((sp - 1) / 16) ((sp - 1) % 16))) := Nat.le_of_ble_eq_true hfin
        rw [es, ← hpd, ← hqd] at hfin'
        obtain ⟨R, hR⟩ : ∃ R, vsubGo (vnodeG plain t d clo chi) (16 * p + q) St (k + 1) X (rLo (slot St p q))
            = R + 1 :=
          ⟨vsubGo (vnodeG plain t d clo chi) (16 * p + q) St (k + 1) X (rLo (slot St p q)) - 1, by omega⟩
        have henc := hI p q hp' hq'
        rcases vsubGo_sound (node := vnodeG plain t d clo chi)
          (fun St' m' sp' X' hI' hn => ih clo chi St' m' sp' X' h35 hle hchi h1 h2 hI' hn) hnv hI hp' hq' k X _
          henc.1 R hR with hlt | hq2
        · exfalso
          rw [hR] at hfin'
          have hR2 : ((rHi (slot St p q) : Nat) : ℝ) ≤ (R : ℝ) := by
            exact_mod_cast (by omega : rHi (slot St p q) ≤ R)
          have := henc.2
          linarith
        · exact hq2

/-- A leaf that the test accepts and whose range contains `c`. -/
theorem vleafG_sound {plain : Nat → Nat → Nat → Nat → Nat → Bool} {clo chi : Nat} (hplain : PlainOk t c x Q plain)
    (hS : GramSat P t c (gmat x)) (hnv : nv t ≤ 12) {X m sp : Nat} (h1 : (clo : ℝ) ≤ DR * c)
    (h2 : DR * c ≤ chi) (h : vleafG plain t clo chi X m sp = true) : Q := by
  obtain ⟨h35, h234⟩ := band_true h
  obtain ⟨hle, h34⟩ := band_true h234
  obtain ⟨hchi, hrest⟩ := band_true h34
  have hchi' : 4 * chi ≤ 3 * DN := Nat.le_of_ble_eq_true hchi
  exact vnodeG_sound hplain hnv GDEPTH clo chi (ginit chi) m sp X (Nat.le_of_ble_eq_true h35)
    (Nat.le_of_ble_eq_true hle) hchi' h1 h2 (ginit_inv hS hnv h2 hchi') hrest

/-- The leaves reach beyond `c` only through a leaf that contains `c`. -/
theorem vleavesG_sound {plain : Nat → Nat → Nat → Nat → Nat → Bool} (hplain : PlainOk t c x Q plain)
    (hS : GramSat P t c (gmat x)) (hnv : nv t ≤ 12) :
    ∀ (nl X reach : Nat), (reach : ℝ) ≤ DR * c →
      ∀ R, vleavesG plain t (nl + 1) X reach = R + 1 → (R : ℝ) < DR * c ∨ Q := by
  intro nl
  induction nl with
  | zero =>
    intro X reach hr R hR
    have hR' : (Bool.rec (motive := fun _ => Nat) 0 (Nat.add (fld X 56 56) 1)
        (band (Nat.ble (fld X 0 56) reach)
          (vleafG plain t (fld X 0 56) (fld X 56 56) (fld X 163 (fld X 122 32)) (fld X 112 10)
            (fld X 154 9)))) = R + 1 := hR
    cases hc : band (Nat.ble (fld X 0 56) reach)
        (vleafG plain t (fld X 0 56) (fld X 56 56) (fld X 163 (fld X 122 32)) (fld X 112 10)
          (fld X 154 9)) with
    | false =>
      rw [hc] at hR'
      have : 0 = R + 1 := hR'
      omega
    | true =>
      rw [hc] at hR'
      obtain ⟨hle, hleaf⟩ := band_true hc
      have hlo : ((fld X 0 56 : Nat) : ℝ) ≤ DR * c :=
        le_trans (by exact_mod_cast Nat.le_of_ble_eq_true hle) hr
      have hRe : R = fld X 56 56 := by
        have : fld X 56 56 + 1 = R + 1 := hR'
        omega
      rw [hRe]
      by_cases hin : DR * c ≤ ((fld X 56 56 : Nat) : ℝ)
      · exact Or.inr (vleafG_sound hplain hS hnv hlo hin hleaf)
      · exact Or.inl (not_le.mp hin)
  | succ nl ih =>
    intro X reach hr R hR
    have hR' : (Bool.rec (motive := fun _ => Nat) 0
        (vleavesG plain t (nl + 1) (Nat.shiftRight X (Nat.add 163 (fld X 122 32))) (fld X 56 56))
        (band (Nat.ble (fld X 0 56) reach)
          (vleafG plain t (fld X 0 56) (fld X 56 56) (fld X 163 (fld X 122 32)) (fld X 112 10)
            (fld X 154 9)))) = R + 1 := hR
    cases hc : band (Nat.ble (fld X 0 56) reach)
        (vleafG plain t (fld X 0 56) (fld X 56 56) (fld X 163 (fld X 122 32)) (fld X 112 10)
          (fld X 154 9)) with
    | false =>
      rw [hc] at hR'
      have : 0 = R + 1 := hR'
      omega
    | true =>
      rw [hc] at hR'
      obtain ⟨hle, hleaf⟩ := band_true hc
      have hlo : ((fld X 0 56 : Nat) : ℝ) ≤ DR * c :=
        le_trans (by exact_mod_cast Nat.le_of_ble_eq_true hle) hr
      by_cases hin : DR * c ≤ ((fld X 56 56 : Nat) : ℝ)
      · exact Or.inr (vleafG_sound hplain hS hnv hlo hin hleaf)
      · exact ih _ _ (le_of_lt (not_le.mp hin)) R hR'

/-- A hint of the leaves that the test accepts, as `gramXB_sound`. The hypothesis on the test of a plain node
is for the corners of faces of the map. -/
theorem gramXGB_sound {plain : List (List Nat) → Nat → Nat → Nat → Nat → Nat → Bool} {h : Nat}
    (hplain : ∀ fs : List (List Nat), (∀ f ∈ fs, Face t f) → nv t ≤ 12 →
      (∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) → PlainOk t c x Q (plain (cornersAll fs)))
    (hb : gramXGB plain P t h = true) (hS : GramSat P t c (gmat x)) : Q := by
  have hD0 := DR_pos
  have hb0 : gramXGGo plain P t (facesOf8 (fld h 0 6) (fld h 14 (Nat.mul 84 (fld h 0 6)))) (fld h 6 8)
    (Nat.shiftRight h (Nat.add 14 (Nat.mul 84 (fld h 0 6)))) = true := hb
  generalize facesOf8 (fld h 0 6) (fld h 14 (Nat.mul 84 (fld h 0 6))) = fs at hb0
  generalize Nat.shiftRight h (Nat.add 14 (Nat.mul 84 (fld h 0 6))) = X at hb0
  generalize fld h 6 8 = nl at hb0
  obtain ⟨hfaces, h234567⟩ := band_true hb0
  obtain ⟨hwfB, h34567⟩ := band_true h234567
  obtain ⟨hn, h4567⟩ := band_true h34567
  obtain ⟨h3, h567⟩ := band_true h4567
  obtain ⟨h4, h67⟩ := band_true h567
  obtain ⟨h5, h6⟩ := band_true h67
  have hF : ∀ f ∈ fs, Face t f := fun f hf => faceB_true (allL_true hfaces f hf)
  obtain ⟨hnv, hwf⟩ := wfB_true hwfB
  have hloD : (1 : ℝ) ≤ P.loD := by exact_mod_cast Nat.le_of_ble_eq_true h3
  have hhiD : (1 : ℝ) ≤ P.hiD := by exact_mod_cast Nat.le_of_ble_eq_true h4
  have h5n : fld X 0 56 * P.loD ≤ P.loN * DN := Nat.le_of_ble_eq_true h5
  have h5' : ((fld X 0 56 * P.loD : Nat) : ℝ) ≤ ((P.loN * DN : Nat) : ℝ) := by exact_mod_cast h5n
  have hstart : ((fld X 0 56 : Nat) : ℝ) ≤ DR * c := by
    have lo := hS.lo
    push_cast at h5'
    rw [DN_cast] at h5'
    have : ((fld X 0 56 : Nat) : ℝ) * P.loD ≤ DR * c * P.loD := by nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
  obtain ⟨n, rfl⟩ : ∃ n, nl = n + 1 := ⟨nl - 1, by have := Nat.le_of_ble_eq_true hn; omega⟩
  have h6n : P.hiN * DN + P.hiD ≤ vleavesG (plain (cornersAll fs)) t (n + 1) X (fld X 0 56) * P.hiD :=
    Nat.le_of_ble_eq_true h6
  have hpos : 1 ≤ vleavesG (plain (cornersAll fs)) t (n + 1) X (fld X 0 56) := by
    by_contra hz
    have e0 : vleavesG (plain (cornersAll fs)) t (n + 1) X (fld X 0 56) = 0 := by omega
    rw [e0] at h6n
    have := Nat.le_of_ble_eq_true h4
    omega
  obtain ⟨R, hR⟩ : ∃ R, vleavesG (plain (cornersAll fs)) t (n + 1) X (fld X 0 56) = R + 1 :=
    ⟨vleavesG (plain (cornersAll fs)) t (n + 1) X (fld X 0 56) - 1, by omega⟩
  rcases vleavesG_sound (hplain fs hF hnv hwf) hS hnv n X (fld X 0 56) hstart R hR with hlt | hq
  · exfalso
    rw [hR] at h6n
    have h6'' : ((P.hiN * DN + P.hiD : Nat) : ℝ) ≤ (((R + 1) * P.hiD : Nat) : ℝ) := by exact_mod_cast h6n
    push_cast at h6''
    rw [DN_cast] at h6''
    have hi := hS.hi
    have : DR * c * P.hiD ≤ (R : ℝ) * P.hiD := by nlinarith
    have := le_of_mul_le_mul_right this (by linarith)
    linarith
  · exact hq

/-- A hint with orientations that the test accepts, as `gramOB_sound`. The hypothesis on the test of a plain
node is for a derivation of orientations that the configuration satisfies. -/
theorem gramOG_sound {plain : Nat → Nat → List (List Nat) → Nat → Nat → Nat → Nat → Nat → Bool} {h : Nat}
    (hplain : ∀ (L mo : Nat) (fs : List (List Nat)), OriOk true L mo t x → (∀ f ∈ fs, Face t f) → nv t ≤ 12 →
      (∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) → PlainOk t c x Q (plain L mo (cornersAll fs)))
    (hb : gramOG plain P t h = true) (hR : Realizes true t x) (hS : GramSat P t c (gmat x)) : Q := by
  have hb0 : gramOGGo plain P t (facesOf8 (fld h 0 6) (fld h 15 (Nat.mul 84 (fld h 0 6)))) (fld h 6 9)
    (fld h (Nat.add 15 (Nat.mul 84 (fld h 0 6))) (Nat.mul 72 (fld h 6 9)))
    (Nat.shiftRight h (Nat.add (Nat.add 15 (Nat.mul 84 (fld h 0 6))) (Nat.mul 72 (fld h 6 9)))) = true := hb
  generalize facesOf8 (fld h 0 6) (fld h 15 (Nat.mul 84 (fld h 0 6))) = ofs at hb0
  obtain ⟨hw, r⟩ := band_true hb0
  obtain ⟨he, hg⟩ := band_true r
  have hf : ∀ f ∈ ofs, WalkFrom t (lastN f) f := fun f hm =>
    walkB_true (show walkB t f (lastN f) = true from allL_true hw f hm)
  exact gramXGB_sound (fun fs hF hnv hwf => hplain _ _ fs (fun _ => ⟨hR, entries_sound hf he⟩) hF hnv hwf) hg hS

end Pairs

/-- **Soundness of the test with orientations and with groups of sub-nodes.** If the test accepts a hint for
the map `t`, then no unit vectors of `ℝ³` have determinants with the signs that the map prescribes and inner
products that satisfy the system of `t` with the range `P` of the coherence. -/
theorem gramPB_sound {P : GPar} {t h : Nat} (hb : gramPB P t h = true) : GramOrientInfeasible P t := by
  rintro ⟨c, x, hx, hR, hS⟩
  refine gramOG_sound (Q := False) (plain := plainP t) ?_ hb hR hS
  intro L mo fs hO hF hnv hwf clo chi St m X hc1 h35 h1 h2 hchi hle hI hp
  exact (vfold_sound hx hO hS hnv hc1 h35 h1 h2 hchi hle hwf hF
    m X St hI hp).elim

/-- The systems of the maps with the indices `is` of a table have no solutions by inner products of unit
vectors of `ℝ³` whose determinants have the prescribed signs. -/
theorem gramPChunk_sound {P : GPar} {tab is hs : List Nat} (h : gramPChunk P tab is hs = true) :
    ∀ i ∈ is, GramOrientInfeasible P (LinePackings.Census.PackedDisk.entry tab i) := by
  intro i hi
  obtain ⟨hint, hh⟩ := all2_true (p := fun i h => gramPB P (LinePackings.Census.PackedDisk.entry tab i) h) h i hi
  exact gramPB_sound hh

end LinePackings.Certificates.Map
