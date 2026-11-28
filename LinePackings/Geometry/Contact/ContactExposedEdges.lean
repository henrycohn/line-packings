module

public import LinePackings.Geometry.Contact.ContactCoreHull
public import Mathlib.Analysis.Convex.Exposed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Contact chords are exposed edges of the actual core hull

The normal `p+q` has height `1+coherence` at the two contact endpoints.
Every other lifted vertex has strictly smaller height. The complete maximizing
set in the convex hull is exactly the chord, whose radial image is the contact arc.
-/

@[expose] public section

namespace LinePackings

variable {N : ℕ}

noncomputable def contactEdgeNormal (P : LinePacking 3 N) (e : ContactDart P) : Space 3 :=
  liftedPoint P.val e.fst+liftedPoint P.val e.snd

theorem inner_contactEdgeNormal_fst (P : LinePacking 3 N) (e : ContactDart P) :
    inner ℝ (contactEdgeNormal P e) (liftedPoint P.val e.fst) = 1+coherence P.val := by
  rw [contactEdgeNormal,inner_add_left,real_inner_self_eq_norm_sq,
    norm_liftedPoint P.property.1,one_pow,real_inner_comm,e.adj.2]

theorem inner_contactEdgeNormal_snd (P : LinePacking 3 N) (e : ContactDart P) :
    inner ℝ (contactEdgeNormal P e) (liftedPoint P.val e.snd) = 1+coherence P.val := by
  rw [contactEdgeNormal,inner_add_left,e.adj.2,real_inner_self_eq_norm_sq,
    norm_liftedPoint P.property.1,one_pow,add_comm]

theorem inner_contactEdgeNormal_lt (P : LinePacking 3 N) (e : ContactDart P)
    (u : LiftedVertex N) (hfst : u ≠ e.fst) (hsnd : u ≠ e.snd) :
    inner ℝ (contactEdgeNormal P e) (liftedPoint P.val u) < 1+coherence P.val := by
  rw [contactEdgeNormal,inner_add_left]
  have hp := liftedPoint_inner_le_coherence P.property.1 hfst.symm
  have hq := liftedPoint_inner_le_coherence P.property.1 hsnd.symm
  linarith only [hp,hq,P.property.coherence_lt_one]

private theorem map_eq_on_segment (f : Space 3 →L[ℝ] ℝ) {p q : Space 3} {M : ℝ}
    (hp : f p = M) (hq : f q = M) {x : Space 3} (hx : x ∈ segment ℝ p q) : f x = M := by
  obtain ⟨a,b,_,_,hab,rfl⟩ := hx
  simp only [map_add,map_smul,smul_eq_mul,hp,hq]
  rw [← add_mul,hab,one_mul]

private theorem convex_strict_sublevel_union_segment (f : Space 3 →L[ℝ] ℝ)
    {p q : Space 3} {M : ℝ} (hp : f p = M) (hq : f q = M) :
    Convex ℝ {x | f x < M ∨ x ∈ segment ℝ p q} := by
  intro x hx y hy a b ha hb hab
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by simpa only [ha0,zero_add] using hab
    simpa only [ha0,hb1,zero_smul,one_smul,zero_add] using hy
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by simpa only [hb0,add_zero] using hab
    simpa only [ha1,hb0,zero_smul,one_smul,add_zero] using hx
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hfx : f x ≤ M := hx.elim le_of_lt (fun h => (map_eq_on_segment f hp hq h).le)
  have hfy : f y ≤ M := hy.elim le_of_lt (fun h => (map_eq_on_segment f hp hq h).le)
  rcases hx with hx | hx
  · left
    simp only [map_add,map_smul,smul_eq_mul]
    calc
      a*f x+b*f y < a*M+b*M :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha') (mul_le_mul_of_nonneg_left hfy hb)
      _ = M := by rw [← add_mul,hab,one_mul]
  rcases hy with hy | hy
  · left
    simp only [map_add,map_smul,smul_eq_mul]
    calc
      a*f x+b*f y < a*M+b*M :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hfx ha) (mul_lt_mul_of_pos_left hy hb')
      _ = M := by rw [← add_mul,hab,one_mul]
  · exact Or.inr (convex_segment p q hx hy ha hb hab)

theorem contactChord_subset_coreHull (P : LinePacking 3 N) (e : ContactDart P) :
    segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) ⊆ contactCoreHull P :=
  (convex_contactCoreHull P).segment_subset
    (subset_convexHull ℝ _ (contactDart_fst_mem_core P e))
    (subset_convexHull ℝ _ (contactDart_snd_mem_core P e))

theorem inner_contactEdgeNormal_eq_on_chord (P : LinePacking 3 N) (e : ContactDart P)
    {x : Space 3} (hx : x ∈ segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd)) :
    inner ℝ (contactEdgeNormal P e) x = 1+coherence P.val :=
  map_eq_on_segment (innerSL ℝ (contactEdgeNormal P e))
    (inner_contactEdgeNormal_fst P e) (inner_contactEdgeNormal_snd P e) hx

theorem coreHull_lt_or_mem_contactChord (P : LinePacking 3 N) (e : ContactDart P)
    {x : Space 3} (hx : x ∈ contactCoreHull P) :
    inner ℝ (contactEdgeNormal P e) x < 1+coherence P.val ∨
      x ∈ segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) := by
  apply convexHull_min (t := {x | inner ℝ (contactEdgeNormal P e) x < 1+coherence P.val ∨
      x ∈ segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd)}) ?_ ?_ hx
  · rintro z ⟨u,_,rfl⟩
    by_cases hp : u = e.fst
    · exact Or.inr (hp ▸ left_mem_segment ℝ _ _)
    by_cases hq : u = e.snd
    · exact Or.inr (hq ▸ right_mem_segment ℝ _ _)
    exact Or.inl (inner_contactEdgeNormal_lt P e u hp hq)
  · exact convex_strict_sublevel_union_segment (innerSL ℝ (contactEdgeNormal P e))
      (inner_contactEdgeNormal_fst P e) (inner_contactEdgeNormal_snd P e)

theorem inner_contactEdgeNormal_le_on_coreHull (P : LinePacking 3 N) (e : ContactDart P)
    {x : Space 3} (hx : x ∈ contactCoreHull P) :
    inner ℝ (contactEdgeNormal P e) x ≤ 1+coherence P.val :=
  (coreHull_lt_or_mem_contactChord P e hx).elim le_of_lt
    (fun h => (inner_contactEdgeNormal_eq_on_chord P e h).le)

theorem contactChord_eq_coreHull_section (P : LinePacking 3 N) (e : ContactDart P) :
    segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) =
      {x ∈ contactCoreHull P | inner ℝ (contactEdgeNormal P e) x = 1+coherence P.val} := by
  ext x
  constructor
  · intro hx
    exact ⟨contactChord_subset_coreHull P e hx,inner_contactEdgeNormal_eq_on_chord P e hx⟩
  · rintro ⟨hx,heq⟩
    exact (coreHull_lt_or_mem_contactChord P e hx).resolve_left (by rw [heq]; exact lt_irrefl _)

theorem contactChord_isExposed (P : LinePacking 3 N) (e : ContactDart P) :
    IsExposed ℝ (contactCoreHull P)
      (segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd)) := by
  intro _
  refine ⟨innerSL ℝ (contactEdgeNormal P e),?_⟩
  rw [contactChord_eq_coreHull_section]
  ext x
  constructor
  · rintro ⟨hx,heq⟩
    refine ⟨hx,?_⟩
    intro y hy
    change inner ℝ (contactEdgeNormal P e) y ≤ inner ℝ (contactEdgeNormal P e) x
    rw [heq]
    exact inner_contactEdgeNormal_le_on_coreHull P e hy
  · rintro ⟨hx,hmax⟩
    refine ⟨hx,le_antisymm (inner_contactEdgeNormal_le_on_coreHull P e hx) ?_⟩
    have h := hmax (liftedPoint P.val e.fst)
      (subset_convexHull ℝ _ (contactDart_fst_mem_core P e))
    exact (inner_contactEdgeNormal_fst P e) ▸ h

theorem normalize_contactChord (P : LinePacking 3 N) (e : ContactDart P) :
    NormedSpace.normalize '' segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) =
      sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) := by
  rw [segment_eq_image,sphericalSegment_eq_image_arc (norm_liftedPoint P.property.1 e.fst)
    (norm_liftedPoint P.property.1 e.snd) (by rw [e.adj.2]; linarith only [coherence_nonneg P.val]),
    Set.image_image]
  rfl

end LinePackings
