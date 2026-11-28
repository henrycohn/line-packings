module

public import LinePackings.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Explicit reference configurations

These are literal coordinate and Gram-matrix formulas. Their geometric
properties are separate proof obligations. Polynomial parameters are supplied
explicitly, so no unproved root-existence assertion enters a definition.
-/

@[expose] public section

namespace LinePackings

noncomputable section

def vector3 (a b c : ℝ) : Space 3 := WithLp.toLp 2 ![a, b, c]
def vector4 (a b c d : ℝ) : Space 4 := WithLp.toLp 2 ![a, b, c, d]

def coordinateAxes {d N : ℕ} (h : N ≤ d) : Configuration d N :=
  fun i => EuclideanSpace.single (Fin.castLE h i) 1

def cubeDiagonals : Configuration 3 4 :=
  fun i => (Real.sqrt 3)⁻¹ •
    ![vector3 1 1 1, vector3 1 1 (-1), vector3 1 (-1) 1, vector3 1 (-1) (-1)] i

def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

def icosahedralLines : Configuration 3 6 :=
  fun i => (Real.sqrt (1 + goldenRatio ^ 2))⁻¹ •
    ![vector3 0 1 goldenRatio, vector3 0 1 (-goldenRatio),
      vector3 1 goldenRatio 0, vector3 1 (-goldenRatio) 0,
      vector3 goldenRatio 0 1, vector3 goldenRatio 0 (-1)] i

def fiveLines : Configuration 3 5 :=
  fun i => icosahedralLines (Fin.castLE (by decide : 5 ≤ 6) i)

def sevenLines : Configuration 3 7 :=
  Fin.append (coordinateAxes (le_refl 3)) cubeDiagonals

def polynomial8 (c : ℝ) : ℝ :=
  1537*c^9 + 677*c^8 - 584*c^7 - 80*c^6 + 146*c^5 -
    78*c^4 - 80*c^3 - 8*c^2 + 5*c + 1

def polynomial9 (c : ℝ) : ℝ := 13*c^3 + c^2 - 5*c - 1

def polynomial11 (c : ℝ) : ℝ :=
  5*c^6 + 200*c^5 - 115*c^4 - 40*c^3 + 15*c^2 - 1

def IsRoot8 (c : ℝ) : Prop :=
  647588/1000000 < c ∧ c < 647589/1000000 ∧ polynomial8 c = 0

def IsRoot9 (c : ℝ) : Prop :=
  669362/1000000 < c ∧ c < 669363/1000000 ∧ polynomial9 c = 0

def IsRoot11 (c : ℝ) : Prop :=
  714434/1000000 < c ∧ c < 714435/1000000 ∧ polynomial11 c = 0

def fan2 (c : ℝ) : ℝ := (4*c^2-c-1)/(c+1)
def fan3 (c : ℝ) : ℝ := c*(9*c^2-2*c-3)/(c+1)^2
def fan4 (c : ℝ) : ℝ := (16*c^4-7*c^3-5*c^2+3*c+1)/(c+1)^3

def gram8 (c : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  let a := -(57*c^4-498*c^3-196*c^2+98*c+43) /
    (1537*c^4+914*c^3+96*c^2+62*c+31)
  let b := -fan2 c
  let d := -(c-1)*(13*c^3+3*c^2-3*c-1)/(2*c*(c+1)*(3*c+1))
  let e := c*(31*c^3+11*c^2-7*c-3)/((c+1)^2*(3*c+1))
  let f := (1537*c^5+419*c^4-582*c^3-186*c^2+29*c+15) /
    (8*(65*c^3+31*c^2-4*c-2))
  let h := (1537*c^5-51*c^4-1020*c^3-284*c^2+75*c+31) /
    (2*(5*c+3)*(35*c^2+10*c-1))
  let j := -fan3 c
  let k := fan4 c
  !![1,a,a,c,c,c,-c,-d;
     a,1,-c,c,-c,d,a,-c;
     a,-c,1,-c,c,c,f,-j;
     c,c,-c,1,b,-b,-c,b;
     c,-c,c,b,1,e,h,k;
     c,d,c,-b,e,1,j,-c;
     -c,a,f,-c,h,j,1,-c;
     -d,-c,-j,b,k,-c,-c,1]

def gram9a (c : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  let a := (13*c^2-4*c-3)/2
  let b := (13*c^2-6*c-1)/2
  !![1,-c,-a,-c,a,c,-c,-c,-a;
     -c,1,c,c,a,-c,a,a,-c;
     -a,c,1,c,c,a,-c,-a,-c;
     -c,c,c,1,c,-a,-a,c,-a;
     a,a,c,c,1,c,-c,b,a;
     c,-c,a,-a,c,1,-c,a,b;
     -c,a,-c,-a,-c,-c,1,b,b;
     -c,a,-a,c,b,a,b,1,c;
     -a,-c,-c,-a,a,b,b,c,1]

def gram9b (c : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  let a := (13*c^2-4*c-3)/2
  let b := (13*c^2-6*c-1)/2
  !![1,c,c,c,a,b,a,b,b;
     c,1,a,c,c,c,-a,-b,-a;
     c,a,1,-a,-c,b,c,c,a;
     c,c,-a,1,c,-a,-c,a,c;
     a,c,-c,c,1,a,-c,-c,a;
     b,c,b,-a,a,1,c,-b,-c;
     a,-a,c,-c,-c,c,1,a,-c;
     b,-b,c,a,-c,-b,a,1,c;
     b,-a,a,c,a,-c,-c,c,1]

def coherence10 : ℝ := (Real.sqrt 33 - 3) / 4
def latitude10 : ℝ := Real.sqrt (2*coherence10-1)
def radius10 : ℝ := Real.sqrt (2-2*coherence10)

def core10 : Configuration 3 9 :=
  Fin.append
    (fun k : Fin 6 => vector3
      (radius10 * Real.cos ((k : ℝ) * Real.pi / 3))
      (radius10 * Real.sin ((k : ℝ) * Real.pi / 3)) latitude10)
    (fun k : Fin 3 => vector3
      (Real.cos ((2*(k : ℝ)+1)*Real.pi/6))
      (Real.sin ((2*(k : ℝ)+1)*Real.pi/6)) 0)

def polarVector (θ φ : ℝ) : Space 3 :=
  vector3 (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) (Real.cos θ)

def tenLines (θ φ : ℝ) : Configuration 3 10 := Fin.snoc core10 (polarVector θ φ)

def rattlerBoundary (φ : ℝ) : ℝ :=
  let a := radius10 * Real.cos φ
  2 * Real.arctan ((a - Real.sqrt (a^2 + latitude10^2 - coherence10^2)) /
    (coherence10 + latitude10))

def AdmissibleRattler (θ φ : ℝ) : Prop :=
  0 ≤ φ ∧ φ ≤ Real.pi/6 ∧ 0 ≤ θ ∧ θ ≤ rattlerBoundary φ

def elevenLines (c : ℝ) : Configuration 3 11 :=
  let a := Real.sqrt ((1 + Real.sqrt 5 - 4*c)/(5 + Real.sqrt 5))
  Fin.cons (vector3 0 0 1) (Fin.append
    (fun k : Fin 5 => vector3
      (Real.sqrt (1-a^2) * Real.cos (2*(k : ℝ)*Real.pi/5))
      (Real.sqrt (1-a^2) * Real.sin (2*(k : ℝ)*Real.pi/5)) a)
    (fun k : Fin 5 => vector3
      (Real.sqrt (1-c^2) * Real.cos ((2*(k : ℝ)+1)*Real.pi/5))
      (Real.sqrt (1-c^2) * Real.sin ((2*(k : ℝ)+1)*Real.pi/5)) c))

def coherence12 : ℝ := (7 + 4*Real.sqrt 2)/17

def rhombicuboctahedralLines : Configuration 3 12 :=
  let a := 1 + Real.sqrt 2
  fun i => (Real.sqrt (a^2+2))⁻¹ •
    ![vector3 a 1 1, vector3 a 1 (-1), vector3 a (-1) 1, vector3 a (-1) (-1),
      vector3 1 a 1, vector3 1 a (-1), vector3 (-1) a 1, vector3 (-1) a (-1),
      vector3 1 1 a, vector3 1 (-1) a, vector3 (-1) 1 a, vector3 (-1) (-1) a] i

def flatLines4 : Configuration 4 8 :=
  fun i => (1/2 : ℝ) •
    ![vector4 1 1 1 1, vector4 1 1 1 (-1), vector4 1 1 (-1) 1,
      vector4 1 1 (-1) (-1), vector4 1 (-1) 1 1, vector4 1 (-1) 1 (-1),
      vector4 1 (-1) (-1) 1, vector4 1 (-1) (-1) (-1)] i

def cell24 : Configuration 4 12 :=
  Fin.append (coordinateAxes (le_refl 4)) flatLines4

def cell24Deletion : Configuration 4 11 :=
  Fin.append (coordinateAxes (le_refl 4))
    (fun i => flatLines4 (Fin.castLE (by decide : 7 ≤ 8) i))

def cohnWoo : Configuration 4 11 :=
  let q := (Real.sqrt 3)⁻¹
  let r := Real.sqrt 3 / 2
  ![vector4 q q q 0, vector4 q q (-q) 0,
    vector4 q (-q) q 0, vector4 q (-q) (-q) 0,
    vector4 0 0 0 1,
    vector4 r 0 0 (1/2), vector4 (-r) 0 0 (1/2),
    vector4 0 r 0 (1/2), vector4 0 (-r) 0 (1/2),
    vector4 0 0 r (1/2), vector4 0 0 (-r) (1/2)]

end
end LinePackings
