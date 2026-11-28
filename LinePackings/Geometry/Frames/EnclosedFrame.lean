module

public import LinePackings.Geometry.Circles.CircleSeedEnclosures
public import LinePackings.Geometry.SeedNormalization
public import LinePackings.Optimality.LinePackingBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Enclosing the normalized coordinates of an actual packing from three Gram rows -/

@[expose] public section

namespace LinePackings
open RationalBounds CircleEnclosures

structure FrameRelabel (N : ℕ) where
  permutation : Equiv.Perm (Fin N)
  switches : Fin N → Bool

namespace FrameRelabel
variable {N : ℕ}

def relabelGram (p : FrameRelabel N) (G : GramCertificates.Box N) : GramCertificates.Box N :=
  ⟨G.coherence,fun i j => GramCertificates.signedInterval (p.switches i ^^ p.switches j)
    (G.entry (p.permutation i) (p.permutation j))⟩

theorem mem_relabelGram (p : FrameRelabel N) {X : Configuration 3 N} {c : ℝ}
    {G : GramCertificates.Box N} (hG : G.Mem X c) : (p.relabelGram G).Mem
      (fun i => signValue (p.switches i) • X (p.permutation i)) c := by
  refine ⟨hG.1,fun i j => ?_⟩
  have h := GramCertificates.mem_signedInterval (p.switches i ^^ p.switches j)
    (hG.2 (p.permutation i) (p.permutation j))
  cases hi : p.switches i <;> cases hj : p.switches j <;>
    simpa [relabelGram,hi,hj,signValue,gram,Matrix.gram_apply,real_inner_smul_left,real_inner_smul_right] using h

end FrameRelabel

namespace EnclosedFrame
variable {N : ℕ}

def seedHeight (e : Fin 3 → Fin N) (G : GramCertificates.Box N) : Interval := rootInterval (seedRadicand G e)

def coordinateBox (e : Fin 3 → Fin N) (G : GramCertificates.Box N) (i : Fin N) : VectorBox :=
  let x := G.entry (e 0) i
  let y := divInterval (subInterval (G.entry (e 1) i) (mulInterval (G.entry (e 0) (e 1)) x)) (seedAxis G e)
  let z := divInterval (subInterval (subInterval (G.entry (e 2) i) (mulInterval (G.entry (e 0) (e 2)) x))
    (mulInterval (seedSecond G e) y)) (seedHeight e G)
  ![x,y,z]

/-- The positive seed and all coordinate intervals refer to one common orthogonal normalization. -/
theorem exists_normalized_with_gram {e : Fin 3 → Fin N} (he : Function.Injective e) {Y : Configuration 3 N}
    (hY : IsLinePacking Y) {c : ℝ} {G : GramCertificates.Box N} (hG : G.Mem Y c)
    (haxis : 0 < (seedAxis G e).1) (hradpos : 0 < (seedRadicand G e).1) (hheight : 0 < (seedHeight e G).1) :
    ∃ Q : Configuration 3 N, Congruent Y Q ∧ gram Q = gram Y ∧ Q (e 0) 1 = 0 ∧ Q (e 0) 2 = 0 ∧ Q (e 1) 2 = 0 ∧
      ∀ i k, Mem (coordinateBox e G i k) (Q i k) := by
  let a := gram Y (e 0) (e 1)
  let b := gram Y (e 0) (e 2)
  let z := gram Y (e 1) (e 2)
  let q := Real.sqrt (1-a^2)
  let h := (z-a*b)/q
  let rad := 1-b^2-h^2
  have hA : 0 < 1-a^2 := by
    apply sub_pos.mpr
    exact (sq_lt_one_iff_abs_lt_one a).mpr (hY.abs_inner_lt_one (he.ne (by decide : (0 : Fin 3) ≠ 1)))
  have hq₀ : 0 < q := Real.sqrt_pos.mpr hA
  have hq_sq : q^2 = 1-a^2 := Real.sq_sqrt hA.le
  have hq : Mem (seedAxis G e) q := by
    apply mem_rootInterval _ hA.le
    simpa only [parentDenominator,scalar,Rat.cast_one,a] using
      mem_subInterval (exact_mem 1) (mem_squareInterval (hG.2 (e 0) (e 1)))
  have hh : Mem (seedSecond G e) h :=
    mem_divInterval (mem_subInterval (hG.2 (e 1) (e 2)) (mem_mulInterval (hG.2 (e 0) (e 1)) (hG.2 (e 0) (e 2)))) hq haxis
  have hrad : Mem (seedRadicand G e) rad := by
    simpa only [seedRadicand,scalar,Rat.cast_one,rad,b] using
      mem_subInterval (mem_subInterval (exact_mem 1) (mem_squareInterval (hG.2 (e 0) (e 2)))) (mem_squareInterval hh)
  have hrad₀ : 0 < rad := (Rat.cast_pos.mpr hradpos).trans_le hrad.1
  have hpoly : q^2*rad = 1+2*a*b*z-a^2-b^2-z^2 := by
    calc
      _ = q^2*(1-b^2)-(z-a*b)^2 := by dsimp only [rad,h]; field_simp [hq₀.ne']
      _ = _ := by rw [hq_sq]; ring
  let S : SeededConfiguration e :=
    ⟨Y,fun i => hY.1 (e i),hA,hpoly ▸ mul_pos (sq_pos_of_pos hq₀) hrad₀⟩
  let Q := seedNormalize S
  let t := Real.sqrt rad
  have ht : Mem (seedHeight e G) t := mem_rootInterval hrad hrad₀.le
  have hmem (i : Fin N) (k : Fin 3) : Mem (coordinateBox e G i k) (Q i k) := by
    let d := (gram Y (e 1) i-a*gram Y (e 0) i)/q
    have hd : Mem (divInterval (subInterval (G.entry (e 1) i) (mulInterval (G.entry (e 0) (e 1)) (G.entry (e 0) i)))
        (seedAxis G e)) d :=
      mem_divInterval (mem_subInterval (hG.2 (e 1) i) (mem_mulInterval (hG.2 (e 0) (e 1)) (hG.2 (e 0) i))) hq haxis
    have hthird := mem_divInterval
      (mem_subInterval (mem_subInterval (hG.2 (e 2) i) (mem_mulInterval (hG.2 (e 0) (e 2)) (hG.2 (e 0) i))) (mem_mulInterval hh hd))
      ht hheight
    have hQ : Q i = vector3 (gram Y (e 0) i) d ((gram Y (e 2) i-b*gram Y (e 0) i-h*d)/t) :=
      (seedParameters S).coordinates_eq_formula _
    rw [hQ]
    fin_cases k
    · exact hG.2 (e 0) i
    · exact hd
    · exact hthird
  obtain ⟨hz₀,hz₁,hz₂⟩ := seedNormalize_gauge S
  exact ⟨Q,congruent_seedNormalize S,gram_seedNormalize S,hz₀,hz₁,hz₂,hmem⟩

theorem exists_normalized {e : Fin 3 → Fin N} (he : Function.Injective e) {Y : Configuration 3 N}
    (hY : IsLinePacking Y) {c : ℝ} {G : GramCertificates.Box N} (hG : G.Mem Y c)
    (haxis : 0 < (seedAxis G e).1) (hradpos : 0 < (seedRadicand G e).1) (hheight : 0 < (seedHeight e G).1) :
    ∃ Q : Configuration 3 N, Congruent Y Q ∧ Q (e 0) 1 = 0 ∧ Q (e 0) 2 = 0 ∧ Q (e 1) 2 = 0 ∧
      ∀ i k, Mem (coordinateBox e G i k) (Q i k) := by
  obtain ⟨Q,hc,_,h0,h1,h2,hm⟩ := exists_normalized_with_gram he hY hG haxis hradpos hheight
  exact ⟨Q,hc,h0,h1,h2,hm⟩

end EnclosedFrame
end LinePackings
