module

public import LinePackings.Geometry.ThreeContactAngleSums
public import LinePackings.Geometry.LiftedQuadrilateralAngles
import Mathlib.Tactic.Linarith

/-! # A four-quadrilateral obstruction at two adjacent three-contact vertices

Two strict quadrilateral inequalities account for four of the six actual
star corners. Two further contact quadrilaterals bound the other corners.
The two complete original three-neighbor angle identities give a contradiction.
Only the actual contact graph and original strict stars are used.
-/

public section

namespace LinePackings

theorem four_quadrilateral_three_contact_impossible {N : ℕ} (P : LinePacking 3 N)
    (hc : 1/2 < coherence P.val) (hstar : StrictContactStars P.val)
    (u v a b c d e f : LiftedVertex N)
    (hdistinct : Function.Injective (![u,v,a,b,c,d,e,f] : Fin 8 → LiftedVertex N))
    (huv : (liftedContactGraph P.val).Adj u v)
    (hua : (liftedContactGraph P.val).Adj u a) (hub : (liftedContactGraph P.val).Adj u b)
    (hvc : (liftedContactGraph P.val).Adj v c) (hvd : (liftedContactGraph P.val).Adj v d)
    (hac : (liftedContactGraph P.val).Adj a c) (hbd : (liftedContactGraph P.val).Adj b d)
    (hae : (liftedContactGraph P.val).Adj a e) (heb : (liftedContactGraph P.val).Adj e b)
    (hcf : (liftedContactGraph P.val).Adj c f) (hfd : (liftedContactGraph P.val).Adj f d)
    (honlyu : ∀ w, (liftedContactGraph P.val).Adj u w → w = v ∨ w = a ∨ w = b)
    (honlyv : ∀ w, (liftedContactGraph P.val).Adj v w → w = u ∨ w = c ∨ w = d) : False := by
  let α := Real.arccos (coherence P.val/(1+coherence P.val))
  let A (x y z : LiftedVertex N) := InnerProductGeometry.angle
    (liftedPoint P.val y-coherence P.val • liftedPoint P.val x)
    (liftedPoint P.val z-coherence P.val • liftedPoint P.val x)
  have hcomm (x y z) : A x y z = A x z y := InnerProductGeometry.angle_comm _ _
  have hc0 : 0 < coherence P.val := by linarith only [hc]
  have hsu := three_lifted_neighbors_angle_sum P hc0 hstar u v a b huv hua hub honlyu
  have hsv := three_lifted_neighbors_angle_sum P hc0 hstar v u c d huv.symm hvc hvd honlyv
  change A u v a + A u a b + A u b v = 2*Real.pi at hsu
  change A v u c + A v c d + A v d u = 2*Real.pi at hsv
  rw [hcomm u b v] at hsu
  rw [hcomm v d u] at hsv
  have hfirst := lifted_contact_quadrilateral_corner_sum_add_triangle_lt P hc u v c a
    huv hvc hac.symm hua.symm
    (hdistinct.ne (by decide : (0 : Fin 8) ≠ 4))
    (hdistinct.ne (by decide : (1 : Fin 8) ≠ 2))
  have hsecond := lifted_contact_quadrilateral_corner_sum_add_triangle_lt P hc u v d b
    huv hvd hbd.symm hub.symm
    (hdistinct.ne (by decide : (0 : Fin 8) ≠ 5))
    (hdistinct.ne (by decide : (1 : Fin 8) ≠ 3))
  have houteru := lifted_contact_quadrilateral_corner_le_twice_triangle P hc0 u a e b
    hua hae heb hub.symm
    (hdistinct.ne (by decide : (0 : Fin 8) ≠ 6))
    (hdistinct.ne (by decide : (2 : Fin 8) ≠ 3))
  have houterv := lifted_contact_quadrilateral_corner_le_twice_triangle P hc0 v c f d
    hvc hcf hfd hvd.symm
    (hdistinct.ne (by decide : (1 : Fin 8) ≠ 7))
    (hdistinct.ne (by decide : (4 : Fin 8) ≠ 5))
  change A u v a + A v u c + 2*α < 2*Real.pi at hfirst
  change A u v b + A v u d + 2*α < 2*Real.pi at hsecond
  change A u a b ≤ 2*α at houteru
  change A v c d ≤ 2*α at houterv
  linarith only [hsu,hsv,hfirst,hsecond,houteru,houterv]

end LinePackings
