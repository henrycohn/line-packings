module

public import LinePackings.Certificates.Angles.FaceChecks
public import LinePackings.Certificates.Angles.Rows
import LinePackings.Certificates.Map.AngleSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The supported linear angle rows on the actual packing

For triangles the cap row follows from the lower bound on the triangle
angle. For a rhombus it follows from the lower bound on the sum of its
two distinct corners. These proofs use the literal caps in the table.
-/

@[expose] public section
namespace LinePackings.Certificates.PackedCorners
open LinePackings.Certificates.Map LinePackings.Certificates.Angles Census InnerProductGeometry Real
variable {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}

def smallConstants (P : Par) : Bool :=
  decide (P.C*P.loD ≤ 3*P.loN*P.D) && P.secs.all fun e => decide (4 ≤ e.k)

private structure QuadRows (P : Par) (a : ℝ) (x : Nat → ℝ) (f : List ℕ) where
  p : ℝ
  q : ℝ
  corners : (cornersOf f).map x = [p,q,p,q]
  p_lt : p < 2*a
  q_lt : q < 2*a
  sum_gt : 3*a < p+q
  secant : ∀ e ∈ P.secs, e.k = 4 → (e.L : ℝ)*(p+q) + 2*e.In < 2*(e.S*a+e.Ip)

private theorem quadRows {cLo cHi c : ℝ} {P : Par} {X : Configuration 3 N} {entry : CatalogueRotation N}
    (H : Realization X c entry) (hp : ParOk P cLo cHi) (hlo : 0 ≤ cLo) (hl : cLo ≤ c) (hu : c ≤ cHi)
    (hc : 0 < c) {hN : 0 < N} {f : List ℕ} (hf : checkFace hN t entry f = true) (hn : f.length = 4) :
    Nonempty (QuadRows P (triangleFraction c) ((Corner.angle X c) ∘ corner hN t) f) := by
  let Q : Configuration 3 4 := point X ∘ quadVertex hN f
  let p := SphericalRhombus.corner Q c 0
  let q := SphericalRhombus.corner Q c 1
  have hc1 := H.coherence_eq ▸ H.packing.coherence_lt_one
  obtain ⟨hQ,h13,h02,heq⟩ := checkFace_quad H hf hn
  obtain ⟨hP,hR,hS⟩ := hQ.strict_angle_rows hc hc1 h13 h02
  refine ⟨⟨p/π,q/π, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hc2 : SphericalRhombus.corner Q c 2 = p := hQ.opposite_corners 0
    have hc3 : SphericalRhombus.corner Q c 3 = q := hQ.opposite_corners 1
    have hlen := (cornersOf_length f).trans hn
    match hcs : cornersOf f, hlen with
    | [d0,d1,d2,d3], _ =>
      have eqn (i : Fin 4) := heq i
      simp only [quadCorner,hcs] at eqn
      change [_,_,_,_] = _
      simp only [Function.comp_apply]
      rw [show (corner hN t d0).angle X c = p/π from eqn 0,
                show (corner hN t d1).angle X c = q/π from eqn 1,
                show (corner hN t d2).angle X c = p/π from (eqn 2).trans (congrArg (· / π) hc2),
                show (corner hN t d3).angle X c = q/π from (eqn 3).trans (congrArg (· / π) hc3)]
  · change p/π < 2*(arccos (c/(1+c))/π)
    rw [← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right pi_pos).mpr hP.2
  · change q/π < 2*(arccos (c/(1+c))/π)
    rw [← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right pi_pos).mpr hR.2
  · change 3*(arccos (c/(1+c))/π) < p/π+q/π
    rw [← add_div,← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right pi_pos).mpr hS
  · intro e he hk
    have h := hp.rhombus_secant hlo hl hu hc1 hQ he hk
    change (e.L : ℝ)*((p+q)/(2*π)) + e.In < e.S*triangleFraction c+e.Ip at h
    rw [← div_div] at h
    calc
      _ = 2*((e.L : ℝ)*((p+q)/2/π) + e.In) := by ring
      _ < _ := mul_lt_mul_of_pos_left h zero_lt_two

/-- The exact local inequalities used by a linear certificate hold on the
selected packing, whenever its checked rotation and local polygon rows agree. -/
theorem localSystem (s : SelectedPeeling N cap r K) {w : RotationWitness N} {entry : CatalogueRotation N}
    (hm : w.Matches entry s.walk.length s.leaf.state) (hc : 0 < coherence s.packing.val)
    {hN : 0 < N} (hv : verticesOk hN t entry = true)
    {fs : List (List ℕ)} (ho : FaceOrbits t fs) (hf : checkFaceStarts hN t entry fs = true)
    {P : Par} {cLo cHi : ℝ} (hp : ParOk P cLo cHi) (hC : smallConstants P = true)
    (hlo : 0 ≤ cLo) (hl : cLo ≤ coherence s.packing.val) (hu : coherence s.packing.val ≤ cHi) :
    let c := coherence s.packing.val
    AngleSatOn P t (triangleFraction c) ((Corner.angle (s.inRotation w) c) ∘ corner hN t) localAngleRows := by
  let c := coherence s.packing.val
  let a := triangleFraction c
  let x := (Corner.angle (s.inRotation w) c) ∘ corner hN t
  have H := realization_of_match s hm hc
  have ok (f) (h : Face t f) := checkFace_of_mem ho hf h
  have tri (f) (h : Face t f) (hn : f.length = 3) (d) (hd : d ∈ cornersOf f) : x d = a := by
    obtain ⟨_,hz,_,hedge⟩ := checkFace_corner (ok f h) hd
    exact Corner.triangle H hz (hedge.mpr hn)
  have quad (f) (h : Face t f) (hn : f.length = 4) : Nonempty (QuadRows P a x f) :=
    quadRows H hp hlo hl hu hc (ok f h) hn
  have hh := hp.angle (by linarith only [hlo]) hl hu (div_nonneg (arccos_nonneg _) pi_pos.le)
    ((div_le_one pi_pos).mpr (arccos_le_pi _)) (cos_triangleFraction (hlo.trans hl)) P.strictA
  have hsmall := Bool.and_eq_true_iff.mp hC
  have hcap : (P.C : ℝ) < P.D*(3*a) := by
    have hcoef := of_decide_eq_true hsmall.1
    have hfrac : (P.C : ℝ)/P.D ≤ 3*((P.loN : ℝ)/P.loD) := by
      have hd : (0:ℝ) < P.D := Nat.cast_pos.mpr hp.pos.2.2.2
      have hlD : (0:ℝ) < P.loD := Nat.cast_pos.mpr hp.pos.1
      rw [← mul_div_assoc, div_le_div_iff₀ hd hlD]
      exact_mod_cast hcoef
    have ha := (hp.triangleFraction_bounds hlo hl hu).1
    have H' : (P.C : ℝ)/P.D < 3*a := hfrac.trans_lt (mul_lt_mul_of_pos_left ha (by norm_num))
    linarith only [(div_lt_iff₀ (Nat.cast_pos.mpr hp.pos.2.2.2)).mp H']
  refine ⟨vertex s hm hc hv, tri, ?_, ?_, ?_, ?_, ?_, hh.1, hh.2.1, hh.2.2, ?_, ?_, ?_, ?_⟩
  · intro f h d0 d1 d2 d3 hs
    have hn : f.length = 4 := by rw [← cornersOf_length f,hs]; rfl
    obtain ⟨row⟩ := quad f h hn
    have H' := row.corners
    rw [hs] at H'
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at H'
    exact ⟨H'.1.trans H'.2.2.1.symm, H'.2.1.trans H'.2.2.2.symm⟩
  · intro f h hn d hd
    obtain ⟨_,hz,hne,hedge⟩ := checkFace_corner (ok f h) hd
    exact Corner.triangle_lt H hz hne (fun eq => Nat.not_lt_of_ge hn ((hedge.mp eq) ▸ (by decide : 3 < 4)))
  · intro f h _ d hd
    exact (strict s hm hc hv (checkFace_corner (ok f h) hd).1).2
  · intro f h hn d hd
    obtain ⟨row⟩ := quad f h hn
    have hmem := List.mem_map_of_mem (f := x) hd
    rw [row.corners] at hmem
    change x d < 2*a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with he | he | he | he <;> rw [he] <;> first | exact row.p_lt | exact row.q_lt
  · intro f h d0 d1 d2 d3 hs
    have hn : f.length = 4 := by rw [← cornersOf_length f,hs]; rfl
    obtain ⟨row⟩ := quad f h hn
    have H' := row.corners
    rw [hs] at H'
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at H'
    change 3*a < x d0 + x d1
    rw [H'.1,H'.2.1]
    exact row.sum_gt
  · intro f h e he hlen huse
    have hk := of_decide_eq_true (List.all_eq_true.mp hsmall.2 e he)
    have h4 : f.length = 4 := by simp [localAngleRows] at huse; omega
    obtain ⟨row⟩ := quad f h h4
    have hs := row.secant e he (hlen.trans h4)
    change Le _ (_*angSum x (cornersOf f) + _) _
    rw [angSum,row.corners,h4]
    simp only [List.sum_cons,List.sum_nil,add_zero,Nat.cast_ofNat]
    constructor
    · linarith only [hs]
    · intro _
      linarith only [hs]
  · intro _ _ _ hu
    contradiction
  · intro f h _ hu
    have lim : f.length ≤ 4 := by simpa [localAngleRows] using hu
    have low := h.1
    have hn : f.length = 3 ∨ f.length = 4 := by omega
    have capStrict : (P.C : ℝ) * ((f.length : ℝ) - 2) < P.D * angSum x (cornersOf f) := by
      rcases hn with hn | hn
      · have ha : (cornersOf f).map x = List.replicate 3 a :=
          List.eq_replicate_iff.mpr ⟨by rw [List.length_map,cornersOf_length,hn], fun z hz => by
            obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
            exact tri f h hn d hd⟩
        rw [angSum,ha,hn]
        norm_num
        linarith only [hcap]
      · obtain ⟨row⟩ := quad f h hn
        have hs := mul_lt_mul_of_pos_left row.sum_gt (Nat.cast_pos.mpr hp.pos.2.2.2 : (0:ℝ) < P.D)
        rw [angSum,row.corners,hn]
        simp only [Nat.cast_ofNat,List.sum_cons,List.sum_nil,add_zero]
        linarith only [hcap,hs]
    exact ⟨capStrict.le, fun _ => capStrict⟩
  · intro hu
    contradiction

end LinePackings.Certificates.PackedCorners
