module

public import LinePackings.Geometry.QuadrilateralCornerBounds
public import LinePackings.Geometry.Contact.LiftedContacts
public import LinePackings.Optimality.LinePackingBounds
import Mathlib.Tactic.FinCases

/-! # Quadrilateral angle bounds in the original lifted packing

The four-vector Gram identities and every diagonal packing bound are
supplied internally from the same original packing and its contact edges.
-/

public section

namespace LinePackings

theorem lifted_contact_quadrilateral_corner_le_twice_triangle {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (u₀ u₁ u₂ u₃ : LiftedVertex N)
    (h01 : (liftedContactGraph P.val).Adj u₀ u₁)
    (h12 : (liftedContactGraph P.val).Adj u₁ u₂)
    (h23 : (liftedContactGraph P.val).Adj u₂ u₃)
    (h30 : (liftedContactGraph P.val).Adj u₃ u₀)
    (h02 : u₀ ≠ u₂) (h13 : u₁ ≠ u₃) :
    InnerProductGeometry.angle
      (liftedPoint P.val u₁-coherence P.val • liftedPoint P.val u₀)
      (liftedPoint P.val u₃-coherence P.val • liftedPoint P.val u₀) ≤
      2*Real.arccos (coherence P.val/(1+coherence P.val)) := by
  let Y : Configuration 3 4 := ![liftedPoint P.val u₀, liftedPoint P.val u₁,
    liftedPoint P.val u₂, liftedPoint P.val u₃]
  have hunit (i) : ‖Y i‖ = 1 := by
    fin_cases i <;> exact norm_liftedPoint P.property.1 _
  exact equilateral_quadrilateral_corner_le_twice_triangle Y hunit hc P.property.coherence_lt_one
    h01.2 h12.2 h23.2 h30.2 ((liftedPoint_injective P.property).ne h02)
    ((liftedPoint_injective P.property).ne h13) (liftedPoint_inner_le_coherence P.property.1 h02)

theorem lifted_contact_quadrilateral_corner_sum_add_triangle_lt {N : ℕ} (P : LinePacking 3 N)
    (hc : 1/2 < coherence P.val) (u₀ u₁ u₂ u₃ : LiftedVertex N)
    (h01 : (liftedContactGraph P.val).Adj u₀ u₁)
    (h12 : (liftedContactGraph P.val).Adj u₁ u₂)
    (h23 : (liftedContactGraph P.val).Adj u₂ u₃)
    (h30 : (liftedContactGraph P.val).Adj u₃ u₀)
    (h02 : u₀ ≠ u₂) (h13 : u₁ ≠ u₃) :
    InnerProductGeometry.angle
      (liftedPoint P.val u₁-coherence P.val • liftedPoint P.val u₀)
      (liftedPoint P.val u₃-coherence P.val • liftedPoint P.val u₀) +
    InnerProductGeometry.angle
      (liftedPoint P.val u₀-coherence P.val • liftedPoint P.val u₁)
      (liftedPoint P.val u₂-coherence P.val • liftedPoint P.val u₁) +
      2*Real.arccos (coherence P.val/(1+coherence P.val)) < 2*Real.pi := by
  let Y : Configuration 3 4 := ![liftedPoint P.val u₀, liftedPoint P.val u₁,
    liftedPoint P.val u₂, liftedPoint P.val u₃]
  have hunit (i) : ‖Y i‖ = 1 := by
    fin_cases i <;> exact norm_liftedPoint P.property.1 _
  exact equilateral_quadrilateral_corner_sum_add_triangle_lt Y hunit hc P.property.coherence_lt_one
    h01.2 h12.2 h23.2 h30.2 ((liftedPoint_injective P.property).ne h02)
    ((liftedPoint_injective P.property).ne h13)

end LinePackings
