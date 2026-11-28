module

public import LinePackings.Geometry.Gram.PartialGramCertificates
import LinePackings.Optimality.LinePackingBounds

/-! # Compact shared four-cycle obstructions

An instruction stores four nibbles of labels, four sheet bits and the opcode.
A leaf stores a length and little-endian bytes indexing its dictionary. Bad
labels, indices, tags and leftover bytes reject the certificate.
-/

@[expose] public section

namespace LinePackings.PackedGram

open GramCertificates ScaledIntervals

def label? (n a : ℕ) : Option (Fin n) := if ha : a < n then some ⟨a,ha⟩ else none

def action? (N word : ℕ) : Option (Action N) := do
  let a ← label? N (word % 16)
  let b ← label? N ((word >>> 4) % 16)
  let c ← label? N ((word >>> 8) % 16)
  let d ← label? N ((word >>> 12) % 16)
  let q : SignedFourCycle N := ⟨![a,b,c,d], fun i => word.testBit (16+i.val)⟩
  match word >>> 20 with
  | 0 => return .positiveDiagonal q
  | 1 => return .negativeDiagonal q
  | 2 => return .negativeDeterminant q
  | k+3 => return .reflection q (← label? N k)

inductive Tree where
  | leaf (length bytes : ℕ)
  | split (mid : ℤ) (left right : Tree)

def readLeaf {N : ℕ} (dict : Array (Action N)) :
    ℕ → ℕ → List (Action N) → Option (Certificate N)
  | 0, bytes, acc => if bytes = 0 then some (.leaf acc) else none
  | n+1, bytes, acc => do
    let a ← dict[bytes % 256]?
    readLeaf dict n (bytes >>> 8) (a :: acc)

def Tree.read {N : ℕ} (dict : Array (Action N)) : Tree → Option (Certificate N)
  | .leaf n bytes => readLeaf dict n bytes []
  | .split m l r => do return .split (value m) (← l.read dict) (← r.read dict)

structure Program where
  dictionary : Array ℕ
  tree : Tree

def Program.read (N : ℕ) (p : Program) : Option (Certificate N) := do
  p.tree.read (← p.dictionary.mapM (action? N))

/-- Two bits per unordered pair, indexed by the larger endpoint first.
Zero denotes an unspecified pair, one a positive edge and two a negative edge. -/
def pattern {N : ℕ} (word : ℕ) (i j : Fin N) : Option Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  if i = j then none else match (word >>> (b*(b-1)+2*a)) % 4 with
  | 1 => some false
  | 2 => some true
  | _ => none

structure Obstruction where
  edges : ℕ
  program : Program

def Obstruction.check (N : ℕ) (I : Bounds) (o : Obstruction) : Bool :=
  (o.program.read N).any fun cert => ScaledGramReplay.check (pattern o.edges) cert I

theorem Obstruction.impossible {N : ℕ} {I : Bounds} (o : Obstruction)
    (hc : o.check N I = true) (X : Configuration 3 N) (hX : IsLinePacking X)
    {c : ℝ} (hbound : coherence X ≤ c) (hI : RationalBounds.Mem (interval I) c)
    (he : ∀ i j s, i ≠ j → pattern o.edges i j = some s → SignedEntry (gram X i j) c (some s)) : False := by
  unfold Obstruction.check at hc
  cases h : o.program.read N with
  | none => simp [h] at hc
  | some cert =>
    exact false_of_partial_check hX hbound he hI (ScaledGramReplay.rational_check_of_check
      (by simpa only [h,Option.any_some] using hc))

/-- A proposed signed embedding on up to sixteen labels. The explicit range
and injectivity checks are shared by all uses of the witness. -/
structure EmbeddingCode where
  labels : ℕ
  switches : ℕ

def EmbeddingCode.raw (w : EmbeddingCode) (i : ℕ) : ℕ := (w.labels >>> (4*i)) % 16

def EmbeddingCode.image {N : ℕ} (w : EmbeddingCode) (i : Fin N) : Fin N :=
  ⟨w.raw i.val % N, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def EmbeddingCode.Valid {N : ℕ} (w : EmbeddingCode) (small large : Pattern N) : Prop :=
  (∀ i : Fin N, w.raw i.val < N) ∧
  (∀ i j : Fin N, w.image i = w.image j → i = j) ∧
  ∀ (i j : Fin N) (s : Bool), small i j = some s →
    large (w.image i) (w.image j) = some ((s.xor (w.switches.testBit i.val)).xor (w.switches.testBit j.val))

instance {N : ℕ} (w : EmbeddingCode) (p q : Pattern N) : Decidable (w.Valid p q) := by
  unfold EmbeddingCode.Valid
  infer_instance

theorem Obstruction.impossible_of_embedding {N : ℕ} {I : Bounds} {p : Pattern N} (o : Obstruction)
    (hc : o.check N I = true) (w : EmbeddingCode) (hw : w.Valid (pattern o.edges) p)
    (X : Configuration 3 N) (hX : IsLinePacking X) (hreal : RealizesSignedGraph X (coherence X) p)
    (hI : RationalBounds.Mem (interval I) (coherence X)) : False := by
  let f : Fin N → Fin N := w.image
  have hf : Function.Injective f := fun i j h => hw.2.1 i j h
  let sg := fun i : Fin N => w.switches.testBit i.val
  let Y : Configuration 3 N := fun i => signValue (sg i) • X (f i)
  have abs_signValue_eq_one (b : Bool) : |signValue b| = 1 := by cases b <;> simp [signValue]
  have hu i : ‖Y i‖ = 1 := by simp [Y, norm_smul, Real.norm_eq_abs, abs_signValue_eq_one, hX.1]
  have hg i j : gram Y i j = signValue (sg i) * (signValue (sg j) * gram X (f i) (f j)) := by
    simp only [gram, Matrix.gram_apply, Y, real_inner_smul_left, real_inner_smul_right, mul_left_comm]
  have hbound : coherence Y ≤ coherence X := by
    apply (coherence_le_iff _ (coherence_nonneg X)).mpr
    intro i j hij
    change |gram Y i j| ≤ _
    rw [hg, abs_mul, abs_mul, abs_signValue_eq_one, abs_signValue_eq_one, one_mul, one_mul]
    exact abs_inner_le_coherence X (hf.ne hij)
  apply o.impossible hc Y (isLinePacking_of_coherence_lt_one Y hu (hbound.trans_lt hX.coherence_lt_one))
    hbound hI
  intro i j b hij hp
  have hs := hreal (f i) (f j) (hf.ne hij)
  rw [hw.2.2 i j b hp] at hs
  rw [hg, ← mul_assoc]
  exact signedEntry_switch (some b) (sg i) (sg j) hs

structure Hit where
  index : ℕ
  edges : ℕ
  obstruction : ℕ
  embedding : EmbeddingCode

def Hit.check (N : ℕ) (bank : Array Obstruction) (r : Hit) : Bool :=
  (bank[r.obstruction]?).any fun o =>
    decide (r.embedding.Valid (pattern (N := N) o.edges) (pattern r.edges))

theorem Hit.impossible {N : ℕ} {I : Bounds} {bank : Array Obstruction}
    (checked : ∀ i : Fin bank.size, (bank[i.val]'i.isLt).check N I = true)
    (r : Hit) (hr : r.check N bank = true)
    (X : Configuration 3 N) (hX : IsLinePacking X)
    (hreal : RealizesSignedGraph X (coherence X) (pattern r.edges))
    (hI : RationalBounds.Mem (interval I) (coherence X)) : False := by
  unfold Hit.check at hr
  by_cases hi : r.obstruction < bank.size
  · rw [Array.getElem?_eq_getElem hi, Option.any_some, decide_eq_true_eq] at hr
    exact Obstruction.impossible_of_embedding _ (checked ⟨_,hi⟩) r.embedding hr X hX hreal hI
  · simp only [Array.getElem?_eq_none (Nat.le_of_not_gt hi), Option.any_none, Bool.false_eq_true] at hr

end LinePackings.PackedGram
