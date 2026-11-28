module

public import LinePackings.Arithmetic.LegendrePolynomials
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exact Legendre values through degree fourteen
Every identity is proved in Lean.
-/

@[expose] public section

namespace LinePackings

theorem legendreValue_2 (t : ℝ) :
    legendreValue 2 t = ((-1/2))*t^0 + ((3/2))*t^2 := by
  rw [legendreValue_add_two 0, legendreValue_one, legendreValue_zero]
  norm_num
  ring

theorem legendreValue_3 (t : ℝ) :
    legendreValue 3 t = ((-3/2))*t^1 + ((5/2))*t^3 := by
  rw [legendreValue_add_two 1, legendreValue_2, legendreValue_one]
  norm_num
  ring

theorem legendreValue_4 (t : ℝ) :
    legendreValue 4 t = ((3/8))*t^0 + ((-15/4))*t^2 + ((35/8))*t^4 := by
  rw [legendreValue_add_two 2, legendreValue_3, legendreValue_2]
  norm_num
  ring

theorem legendreValue_5 (t : ℝ) :
    legendreValue 5 t = ((15/8))*t^1 + ((-35/4))*t^3 + ((63/8))*t^5 := by
  rw [legendreValue_add_two 3, legendreValue_4, legendreValue_3]
  norm_num
  ring

theorem legendreValue_6 (t : ℝ) :
    legendreValue 6 t = ((-5/16))*t^0 + ((105/16))*t^2 + ((-315/16))*t^4 + ((231/16))*t^6 := by
  rw [legendreValue_add_two 4, legendreValue_5, legendreValue_4]
  norm_num
  ring

theorem legendreValue_7 (t : ℝ) :
    legendreValue 7 t = ((-35/16))*t^1 + ((315/16))*t^3 + ((-693/16))*t^5 + ((429/16))*t^7 := by
  rw [legendreValue_add_two 5, legendreValue_6, legendreValue_5]
  norm_num
  ring

theorem legendreValue_8 (t : ℝ) :
    legendreValue 8 t = ((35/128))*t^0 + ((-315/32))*t^2 + ((3465/64))*t^4 + ((-3003/32))*t^6 + ((6435/128))*t^8 := by
  rw [legendreValue_add_two 6, legendreValue_7, legendreValue_6]
  norm_num
  ring

theorem legendreValue_9 (t : ℝ) :
    legendreValue 9 t = ((315/128))*t^1 + ((-1155/32))*t^3 + ((9009/64))*t^5 + ((-6435/32))*t^7 + ((12155/128))*t^9 := by
  rw [legendreValue_add_two 7, legendreValue_8, legendreValue_7]
  norm_num
  ring

theorem legendreValue_10 (t : ℝ) :
    legendreValue 10 t = ((-63/256))*t^0 + ((3465/256))*t^2 + ((-15015/128))*t^4 + ((45045/128))*t^6 + ((-109395/256))*t^8 + ((46189/256))*t^10 := by
  rw [legendreValue_add_two 8, legendreValue_9, legendreValue_8]
  norm_num
  ring

theorem legendreValue_11 (t : ℝ) :
    legendreValue 11 t = ((-693/256))*t^1 + ((15015/256))*t^3 + ((-45045/128))*t^5 + ((109395/128))*t^7 + ((-230945/256))*t^9 + ((88179/256))*t^11 := by
  rw [legendreValue_add_two 9, legendreValue_10, legendreValue_9]
  norm_num
  ring

theorem legendreValue_12 (t : ℝ) :
    legendreValue 12 t = ((231/1024))*t^0 + ((-9009/512))*t^2 + ((225225/1024))*t^4 + ((-255255/256))*t^6 + ((2078505/1024))*t^8 + ((-969969/512))*t^10 + ((676039/1024))*t^12 := by
  rw [legendreValue_add_two 10, legendreValue_11, legendreValue_10]
  norm_num
  ring

theorem legendreValue_13 (t : ℝ) :
    legendreValue 13 t = ((3003/1024))*t^1 + ((-45045/512))*t^3 + ((765765/1024))*t^5 + ((-692835/256))*t^7 + ((4849845/1024))*t^9 + ((-2028117/512))*t^11 + ((1300075/1024))*t^13 := by
  rw [legendreValue_add_two 11, legendreValue_12, legendreValue_11]
  norm_num
  ring

theorem legendreValue_14 (t : ℝ) :
    legendreValue 14 t = ((-429/2048))*t^0 + ((45045/2048))*t^2 + ((-765765/2048))*t^4 + ((4849845/2048))*t^6 + ((-14549535/2048))*t^8 + ((22309287/2048))*t^10 + ((-16900975/2048))*t^12 + ((5014575/2048))*t^14 := by
  rw [legendreValue_add_two 12, legendreValue_13, legendreValue_12]
  norm_num
  ring

end LinePackings
