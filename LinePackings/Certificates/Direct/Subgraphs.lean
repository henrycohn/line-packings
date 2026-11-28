module

public import LinePackings.Geometry.Gram.PackedGramCertificates
public import LinePackings.Certificates.Map.Statement
import LinePackings.Optimality.LinePackingBounds
import Mathlib.Data.List.Nodup

/-! # Excluding packed maps by a shared signed contact subgraph

Each template stores a four-cycle Gram certificate on its own vertices. A witness
assigns each template vertex a distinct signed label of the packing. Checking only
the required darts allows the same contradiction to apply to every signed supergraph.
-/

@[expose] public section

namespace LinePackings.DirectSubgraphs

structure Template where
  order : ℕ
  obstruction : PackedGram.Obstruction

def Template.required (T : Template) : List (Fin T.order × Fin T.order × Bool) :=
  (List.finRange T.order).flatMap fun i => (List.finRange T.order).filterMap fun j =>
    (PackedGram.pattern T.obstruction.edges i j).map fun s => (i, j, s)

private theorem Template.mem_required (T : Template) {i j : Fin T.order} {s : Bool}
    (h : PackedGram.pattern T.obstruction.edges i j = some s) : (i, j, s) ∈ T.required :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_filterMap.mpr
    ⟨j, List.mem_finRange j, by simp only [h, Option.map_some]⟩⟩

/-- Five bits per template vertex, with the sign in the low bit. -/
def imageLabel (w i : ℕ) : ℕ := (w >>> (5*i+1)) % 16
def imageSign (w i : ℕ) : Bool := w.testBit (5*i)

noncomputable def Template.embeds (T : Template) (N row w : ℕ) : Bool :=
  let vertices := List.finRange T.order
  (vertices.all fun i => decide (imageLabel w i.val < N)) &&
    decide (vertices.map (fun i => imageLabel w i.val)).Nodup &&
    T.required.all fun (i, j, s) =>
      LinePackings.Certificates.Map.dartB row (24*imageLabel w i.val + 2*imageLabel w j.val +
        ((s.xor (imageSign w i.val)).xor (imageSign w j.val)).toNat)

/-- Only the inner products on darts are needed. Unspecified pairs obey the
coherence bound of the actual packing. -/
def CarriesDarts {N : ℕ} (row : ℕ) (X : Configuration 3 N) : Prop :=
  ∀ (i j : Fin N) (s : Bool), LinePackings.Certificates.Map.Dart row (24*i.val+2*j.val+s.toNat) →
    SignedEntry (gram X i j) (coherence X) (some s)

theorem Template.impossible {N row w : ℕ} {I : ScaledIntervals.Bounds} (T : Template)
    (hc : T.obstruction.check T.order I = true) (he : T.embeds N row w = true)
    {X : Configuration 3 N} (hX : IsLinePacking X) (hd : CarriesDarts row X)
    (hI : RationalBounds.Mem (ScaledIntervals.interval I) (coherence X)) : False := by
  simp only [Template.embeds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at he
  let f (i : Fin T.order) : Fin N := ⟨imageLabel w i.val, he.1.1 i (List.mem_finRange i)⟩
  have hinj : Function.Injective f := fun i j h =>
    List.inj_on_of_nodup_map he.1.2 (List.mem_finRange i) (List.mem_finRange j)
      (congrArg Fin.val h)
  let s (i : Fin T.order) := imageSign w i.val
  let Y : Configuration 3 T.order := fun i => signValue (s i) • X (f i)
  have hsign (b : Bool) : |signValue b| = 1 := by cases b <;> simp [signValue]
  have hunit i : ‖Y i‖ = 1 := by simp [Y, norm_smul, Real.norm_eq_abs, hsign, hX.1]
  have hgram i j : gram Y i j = signValue (s i) * (signValue (s j) * gram X (f i) (f j)) := by
    simp only [gram, Matrix.gram_apply, Y, real_inner_smul_left, real_inner_smul_right, mul_left_comm]
  have hbound : coherence Y ≤ coherence X := by
    apply (coherence_le_iff _ (coherence_nonneg X)).mpr
    intro i j hij
    change |gram Y i j| ≤ _
    rw [hgram, abs_mul, abs_mul, hsign, hsign, one_mul, one_mul]
    exact abs_inner_le_coherence X (hinj.ne hij)
  apply T.obstruction.impossible hc Y
    (isLinePacking_of_coherence_lt_one Y hunit (hbound.trans_lt hX.coherence_lt_one)) hbound hI
  intro i j b _ hb
  have contact := hd (f i) (f j) ((b.xor (s i)).xor (s j))
    (he.2 (i, j, b) (T.mem_required hb))
  rw [hgram, ← mul_assoc]
  exact signedEntry_switch (some b) (s i) (s j) contact

end LinePackings.DirectSubgraphs
