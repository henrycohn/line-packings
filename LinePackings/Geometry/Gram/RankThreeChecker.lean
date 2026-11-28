module

public import LinePackings.Geometry.Gram.RankThreeIntervals
public import LinePackings.Geometry.Gram.PackedGramCertificates

/-! # A compact program for rank-three Gram contractions -/

@[expose] public section

namespace LinePackings.RankThreeGram

open ScaledIntervals
variable {N : ℕ}

abbrev Grid (N : ℕ) := Vector (Vector Bounds N) N
abbrev Signs (N : ℕ) := Fin N → Fin N → Fin N → Option Bool

def Models (g : Grid N) (X : Configuration 3 N) : Prop :=
  ∀ i j : Fin N, Contains g[i.val][j.val] (inner ℝ (X i) (X j))

def put (g : Grid N) (i j : Fin N) (a : Bounds) : Grid N :=
  g.set i.val (g[i.val].set j.val a)

private theorem models_put {g : Grid N} {X : Configuration 3 N} {i j : Fin N} {a : Bounds}
    (hg : Models g X) (ha : Contains a (inner ℝ (X i) (X j))) : Models (put g i j a) X := by
  intro k l
  by_cases hk : i = k
  · subst k
    by_cases hl : j = l
    · subst l; simpa only [put,Vector.getElem_set_self] using ha
    · simpa only [put,Vector.getElem_set_self,Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hl)] using hg i l
  · simpa only [put,Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hk)] using hg k l

def assign (g : Grid N) (i j : Fin N) (a : Bounds) : Grid N := put (put g i j a) j i a

theorem models_assign {g : Grid N} {X : Configuration 3 N} {i j : Fin N} {a : Bounds}
    (hg : Models g X) (ha : Contains a (inner ℝ (X i) (X j))) : Models (assign g i j a) X :=
  models_put (models_put hg ha) ((real_inner_comm (X j) (X i)) ▸ ha)

def start (p : ScaledGramReplay.Pattern N) (c : Bounds) : Grid N :=
  Vector.ofFn fun i => Vector.ofFn fun j => (ScaledGramReplay.initialBox p c).entry i j

theorem models_start {p : ScaledGramReplay.Pattern N} {b : Bounds} {X : Configuration 3 N} {c : ℝ}
    (hu : ∀ i, ‖X i‖ = 1) (he : RealizesSignedGraph X c p) (hc : Contains b c) : Models (start p b) X := by
  intro i j
  have h := (GramCertificates.mem_initial hu he hc).2 i j
  simp only [start,Vector.getElem_ofFn,Fin.eta]
  change Contains ((ScaledGramReplay.initialBox p b).entry i j) (gram X i j)
  have hi : (ScaledGramReplay.initialBox p b).decode = GramCertificates.initial p (interval b) := by
    unfold ScaledGramReplay.GridBox.decode ScaledGramReplay.initialBox GramCertificates.initial
    congr 1
    funext u v
    by_cases huv : u = v
    · simp [huv,interval_point,GramCertificates.point]
    · simp only [huv,ite_false]
      cases hp : p u v with
      | none => simp only [interval,value_neg]
      | some bit => cases bit <;> simp [ScaledGramReplay.signed,GramCertificates.signedInterval,interval_neg]
  change RationalBounds.Mem ((ScaledGramReplay.initialBox p b).decode.entry i j) (gram X i j)
  rw [hi]
  exact h

def productSign (s : Signs N) (p q i j : Fin N) : Option Bool :=
  match s p q i, s p q j with
  | some a,some b => some (a.xor b)
  | _,_ => none

def CorrectSigns (s : Signs N) (X : Configuration 3 N) : Prop := ∀ p q i j,
  SignAllows (productSign s p q i j) (tripleDet (X p) (X q) (X i) * tripleDet (X p) (X q) (X j))

def step (s : Signs N) (g : Grid N) (p q i j : Fin N) : Option (Grid N) :=
  let a := contract g[i.val][j.val] g[p.val][q.val] g[p.val][i.val] g[q.val][i.val]
    g[p.val][j.val] g[q.val][j.val] (productSign s p q i j)
  if a.1 ≤ a.2 then some (assign g i j a) else none

private theorem step_sound {s : Signs N} {g : Grid N} {X : Configuration 3 N}
    (hu : ∀ i, ‖X i‖ = 1) (hs : CorrectSigns s X) (hg : Models g X) (p q i j : Fin N) :
    ∃ g', step s g p q i j = some g' ∧ Models g' X := by
  have ha := contains_contract (hu p) (hu q) (hu i) (hu j) (hg i j) (hg p q) (hg p i) (hg q i)
    (hg p j) (hg q j) (hs p q i j)
  exact ⟨_,by simp only [step,ordered_of_contains ha,ite_true],models_assign hg ha⟩

def applyWord (s : Signs N) (g : Grid N) (w : ℕ) : Option (Grid N) :=
  let a := w % 16
  let b := (w >>> 4) % 16
  let i := (w >>> 8) % 16
  let j := (w >>> 12) % 16
  if h : a < N ∧ b < N ∧ i < N ∧ j < N then
    step s g ⟨a,h.1⟩ ⟨b,h.2.1⟩ ⟨i,h.2.2.1⟩ ⟨j,h.2.2.2⟩
  else some g

def run (s : Signs N) : ℕ → ℕ → Grid N → Option (Grid N)
  | 0, _, g => some g
  | n+1, w, g => (applyWord s g w).bind (run s n (w >>> 16))

theorem run_sound {s : Signs N} {X : Configuration 3 N}
    (hu : ∀ i, ‖X i‖ = 1) (hs : CorrectSigns s X) (n w : ℕ) {g : Grid N} (hg : Models g X) :
    ∃ g', run s n w g = some g' ∧ Models g' X := by
  induction n generalizing w g with
  | zero => exact ⟨g,rfl,hg⟩
  | succ n ih =>
    have he : ∃ a, applyWord s g w = some a ∧ Models a X := by
      unfold applyWord
      dsimp only
      split
      · exact step_sound hu hs hg _ _ _ _
      · exact ⟨_,rfl,hg⟩
    obtain ⟨a,ha,ham⟩ := he
    obtain ⟨b,hb,hbm⟩ := ih (w >>> 16) ham
    exact ⟨b, by simpa only [run,ha,Option.bind_some] using hb,hbm⟩

inductive Tree (N : ℕ) where
  | close (count code : ℕ)
  | split (count code : ℕ) (i j : Fin N) (mid : ℤ) (left right : Tree N)

def Tree.check (s : Signs N) : Tree N → Grid N → Bool
  | .close n w, g => (run s n w g).isNone
  | .split n w i j m left right, g =>
    match run s n w g with
    | none => true
    | some a => left.check s (assign a i j (a[i.val][j.val].1,m)) &&
        right.check s (assign a i j (m,a[i.val][j.val].2))

theorem Tree.impossible {s : Signs N} {X : Configuration 3 N}
    (hu : ∀ i, ‖X i‖ = 1) (hs : CorrectSigns s X) (t : Tree N) {g : Grid N}
    (hg : Models g X) (ht : t.check s g = true) : False := by
  induction t generalizing g with
  | close n w =>
    obtain ⟨a,ha,_⟩ := run_sound hu hs n w hg
    simp only [Tree.check,ha,Option.isNone_some,Bool.false_eq_true] at ht
  | split n w i j m left right ihl ihr =>
    obtain ⟨a,ha,ham⟩ := run_sound hu hs n w hg
    simp only [Tree.check,ha,Bool.and_eq_true_iff] at ht
    rcases le_total (inner ℝ (X i) (X j)) (value m : ℝ) with h | h
    · exact ihl (models_assign (i := i) (j := j) (a := (a[i.val][j.val].1,m)) ham ⟨(ham i j).1,h⟩) ht.1
    · exact ihr (models_assign (i := i) (j := j) (a := (m,a[i.val][j.val].2)) ham ⟨h,(ham i j).2⟩) ht.2

inductive CoherenceTree (N : ℕ) where
  | box (t : Tree N)
  | split (mid : ℤ) (left right : CoherenceTree N)

def CoherenceTree.check (p : ScaledGramReplay.Pattern N) (s : Signs N) : CoherenceTree N → Bounds → Bool
  | .box t, b => t.check s (start p b)
  | .split m l r, b => l.check p s (b.1,m) && r.check p s (m,b.2)

theorem CoherenceTree.check_split {p : ScaledGramReplay.Pattern N} {s : Signs N}
    {left right : CoherenceTree N} {m : ℤ} {b : Bounds}
    (hl : left.check p s (b.1,m) = true) (hr : right.check p s (m,b.2) = true) :
    (CoherenceTree.split m left right).check p s b = true := Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

theorem CoherenceTree.impossible {s : Signs N} {p : ScaledGramReplay.Pattern N} {X : Configuration 3 N}
    (hu : ∀ i, ‖X i‖ = 1) (he : RealizesSignedGraph X (coherence X) p) (hs : CorrectSigns s X)
    (t : CoherenceTree N) {b : Bounds} (hb : Contains b (coherence X)) (ht : t.check p s b = true) : False := by
  induction t generalizing b with
  | box t => exact t.impossible hu hs (models_start hu he hb) ht
  | split m left right ihl ihr =>
    simp only [CoherenceTree.check,Bool.and_eq_true_iff] at ht
    rcases le_total (coherence X) (value m : ℝ) with h | h
    · exact ihl (b := (b.1,m)) ⟨hb.1,h⟩ ht.1
    · exact ihr (b := (m,b.2)) ⟨h,hb.2⟩ ht.2

end LinePackings.RankThreeGram
