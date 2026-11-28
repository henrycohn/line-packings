module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27959 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27959_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27959Pattern row27959Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27959_9_start : Option (Grid 12) := box27959_9_startRows.map Grid.ofRows
private theorem box27959_9_start_eq : (some (angleStart row27959Pattern row27959Cuts (208959985835573, 209329421742506))) = box27959_9_start := by decide +kernel

private def box27959_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_9_start.bind (run row27959Orientation.signs 12 0x4350321073985021215097a8a7815021a184847182718541))).map Grid.toRows)
private def box27959_9_gram0_run0 : Option (Grid 12) := box27959_9_gram0_run0Rows.map Grid.ofRows
private theorem box27959_9_gram0_run0_eq : (box27959_9_start.bind (run row27959Orientation.signs 12 0x4350321073985021215097a8a7815021a184847182718541)) = box27959_9_gram0_run0 := by decide +kernel

private theorem box27959_9_gram0_run : box27959_9_start.bind (run row27959Orientation.signs 12 0x4350321073985021215097a8a7815021a184847182718541) = box27959_9_gram0_run0 :=
  box27959_9_gram0_run0_eq

private def box27959_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_9_gram0_run0 0 0 3 7 (99103276486588) false).map Grid.toRows)
private def box27959_9_gram0_left : Option (Grid 12) := box27959_9_gram0_leftRows.map Grid.ofRows
private theorem box27959_9_gram0_left_eq : splitChild? row27959Orientation.signs box27959_9_gram0_run0 0 0 3 7 (99103276486588) false = box27959_9_gram0_left := by decide +kernel

private def box27959_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_9_gram0_run0 0 0 3 7 (99103276486588) true).map Grid.toRows)
private def box27959_9_gram0_right : Option (Grid 12) := box27959_9_gram0_rightRows.map Grid.ofRows
private theorem box27959_9_gram0_right_eq : splitChild? row27959Orientation.signs box27959_9_gram0_run0 0 0 3 7 (99103276486588) true = box27959_9_gram0_right := by decide +kernel

private theorem box27959_9_gram1_run : box27959_9_gram0_left.bind (run row27959Orientation.signs 0 0x0) = box27959_9_gram0_left :=
  run_from_zero row27959Orientation.signs 0 box27959_9_gram0_left

private def box27959_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_9_gram0_left 0 0 3 7 (63940819372649) false).map Grid.toRows)
private def box27959_9_gram1_left : Option (Grid 12) := box27959_9_gram1_leftRows.map Grid.ofRows
private theorem box27959_9_gram1_left_eq : splitChild? row27959Orientation.signs box27959_9_gram0_left 0 0 3 7 (63940819372649) false = box27959_9_gram1_left := by decide +kernel

private def box27959_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_9_gram0_left 0 0 3 7 (63940819372649) true).map Grid.toRows)
private def box27959_9_gram1_right : Option (Grid 12) := box27959_9_gram1_rightRows.map Grid.ofRows
private theorem box27959_9_gram1_right_eq : splitChild? row27959Orientation.signs box27959_9_gram0_left 0 0 3 7 (63940819372649) true = box27959_9_gram1_right := by decide +kernel

private def box27959_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_9_gram1_left.bind (run row27959Orientation.signs 10 0x9781534192309173914343713270437597837031))).map Grid.toRows)
private def box27959_9_gram2_run0 : Option (Grid 12) := box27959_9_gram2_run0Rows.map Grid.ofRows
private theorem box27959_9_gram2_run0_eq : (box27959_9_gram1_left.bind (run row27959Orientation.signs 10 0x9781534192309173914343713270437597837031)) = box27959_9_gram2_run0 := by decide +kernel

private theorem box27959_9_gram2_run : box27959_9_gram1_left.bind (run row27959Orientation.signs 10 0x9781534192309173914343713270437597837031) = box27959_9_gram2_run0 :=
  box27959_9_gram2_run0_eq

private def box27959_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_9_gram2_run0 0 0 3 7 (46359590815679) false).map Grid.toRows)
private def box27959_9_gram2_left : Option (Grid 12) := box27959_9_gram2_leftRows.map Grid.ofRows
private theorem box27959_9_gram2_left_eq : splitChild? row27959Orientation.signs box27959_9_gram2_run0 0 0 3 7 (46359590815679) false = box27959_9_gram2_left := by decide +kernel

private def box27959_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_9_gram2_run0 0 0 3 7 (46359590815679) true).map Grid.toRows)
private def box27959_9_gram2_right : Option (Grid 12) := box27959_9_gram2_rightRows.map Grid.ofRows
private theorem box27959_9_gram2_right_eq : splitChild? row27959Orientation.signs box27959_9_gram2_run0 0 0 3 7 (46359590815679) true = box27959_9_gram2_right := by decide +kernel

private def box27959_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_9_gram2_left.bind (run row27959Orientation.signs 28 0xb2a6ba74a793b273b753a253a3523250b397a2b6b475b2735273ba53b75397815341504140313270b397a384978391738173b75343717031))).map Grid.toRows)
private def box27959_9_gram3_run0 : Option (Grid 12) := box27959_9_gram3_run0Rows.map Grid.ofRows
private theorem box27959_9_gram3_run0_eq : (box27959_9_gram2_left.bind (run row27959Orientation.signs 28 0xb2a6ba74a793b273b753a253a3523250b397a2b6b475b2735273ba53b75397815341504140313270b397a384978391738173b75343717031)) = box27959_9_gram3_run0 := by decide +kernel

private theorem box27959_9_gram3_run : box27959_9_gram2_left.bind (run row27959Orientation.signs 28 0xb2a6ba74a793b273b753a253a3523250b397a2b6b475b2735273ba53b75397815341504140313270b397a384978391738173b75343717031) = box27959_9_gram3_run0 :=
  box27959_9_gram3_run0_eq

def box27959_9_gram3 : Tree 12 := .close 28 0xb2a6ba74a793b273b753a253a3523250b397a2b6b475b2735273ba53b75397815341504140313270b397a384978391738173b75343717031
private theorem box27959_9_gram3_checked : box27959_9_gram3.checkToFrom row27959Orientation.signs (fun _ => false) box27959_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27959_9_gram3_run (by decide +kernel)

private def box27959_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_9_gram2_right.bind (run row27959Orientation.signs 32 0x214042a921a9a2b692b6b2a696b4ba74a174a793b273b753a352a29194712190b397a2b692b6b2a6b47596b4a184b273927352739173ba53b753a2534253a35294718471534140313270b397978390835273917381738073b753a253537143717031))).map Grid.toRows)
private def box27959_9_gram4_run0 : Option (Grid 12) := box27959_9_gram4_run0Rows.map Grid.ofRows
private theorem box27959_9_gram4_run0_eq : (box27959_9_gram2_right.bind (run row27959Orientation.signs 32 0x214042a921a9a2b692b6b2a696b4ba74a174a793b273b753a352a29194712190b397a2b692b6b2a6b47596b4a184b273927352739173ba53b753a2534253a35294718471534140313270b397978390835273917381738073b753a253537143717031)) = box27959_9_gram4_run0 := by decide +kernel

private def box27959_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_9_gram4_run0.bind (run row27959Orientation.signs 17 0x214042a921a9a2b692b6b2a696b4ba74a174a793b273b753a352a29194712190b397))).map Grid.toRows)
private def box27959_9_gram4_run32 : Option (Grid 12) := box27959_9_gram4_run32Rows.map Grid.ofRows
private theorem box27959_9_gram4_run32_eq : (box27959_9_gram4_run0.bind (run row27959Orientation.signs 17 0x214042a921a9a2b692b6b2a696b4ba74a174a793b273b753a352a29194712190b397)) = box27959_9_gram4_run32 := by decide +kernel

private theorem box27959_9_gram4_run : box27959_9_gram2_right.bind (run row27959Orientation.signs 49 0x214042a921a9a2b692b6b2a696b4ba74a174a793b273b753a352a29194712190b397a2b692b6b2a6b47596b4a184b273927352739173ba53b753a2534253a35294718471534140313270b397978390835273917381738073b753a253537143717031) = box27959_9_gram4_run32 :=
  run_from_eq row27959Orientation.signs 32 17 0x214042a921a9a2b692b6b2a696b4ba74a174a793b273b753a352a29194712190b397a2b692b6b2a6b47596b4a184b273927352739173ba53b753a2534253a35294718471534140313270b397978390835273917381738073b753a253537143717031 box27959_9_gram4_run0_eq (box27959_9_gram4_run32_eq)

def box27959_9_gram4 : Tree 12 := .close 49 0x214042a921a9a2b692b6b2a696b4ba74a174a793b273b753a352a29194712190b397a2b692b6b2a6b47596b4a184b273927352739173ba53b753a2534253a35294718471534140313270b397978390835273917381738073b753a253537143717031
private theorem box27959_9_gram4_checked : box27959_9_gram4.checkToFrom row27959Orientation.signs (fun _ => false) box27959_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box27959_9_gram4_run (by decide +kernel)

def box27959_9_gram2 : Tree 12 := .split 10 0x9781534192309173914343713270437597837031 3 7 (46359590815679) box27959_9_gram3 box27959_9_gram4
private theorem box27959_9_gram2_checked : box27959_9_gram2.checkToFrom row27959Orientation.signs (fun _ => false) box27959_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27959_9_gram2_run box27959_9_gram2_left_eq box27959_9_gram2_right_eq box27959_9_gram3_checked box27959_9_gram4_checked

private def box27959_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_9_gram1_right.bind (run row27959Orientation.signs 7 0xa784847197839283827381733271))).map Grid.toRows)
private def box27959_9_gram5_run0 : Option (Grid 12) := box27959_9_gram5_run0Rows.map Grid.ofRows
private theorem box27959_9_gram5_run0_eq : (box27959_9_gram1_right.bind (run row27959Orientation.signs 7 0xa784847197839283827381733271)) = box27959_9_gram5_run0 := by decide +kernel

private theorem box27959_9_gram5_run : box27959_9_gram1_right.bind (run row27959Orientation.signs 7 0xa784847197839283827381733271) = box27959_9_gram5_run0 :=
  box27959_9_gram5_run0_eq

private def box27959_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_9_gram5_run0 0 0 3 7 (81522047929618) false).map Grid.toRows)
private def box27959_9_gram5_left : Option (Grid 12) := box27959_9_gram5_leftRows.map Grid.ofRows
private theorem box27959_9_gram5_left_eq : splitChild? row27959Orientation.signs box27959_9_gram5_run0 0 0 3 7 (81522047929618) false = box27959_9_gram5_left := by decide +kernel

private def box27959_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_9_gram5_run0 0 0 3 7 (81522047929618) true).map Grid.toRows)
private def box27959_9_gram5_right : Option (Grid 12) := box27959_9_gram5_rightRows.map Grid.ofRows
private theorem box27959_9_gram5_right_eq : splitChild? row27959Orientation.signs box27959_9_gram5_run0 0 0 3 7 (81522047929618) true = box27959_9_gram5_right := by decide +kernel

private def box27959_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_9_gram5_left.bind (run row27959Orientation.signs 32 0x21a9a2b692b6b2a6ba74a274a174a793b253a352427121905287a2b692b6b2a6a395b47596b4a784a284ba74a574a2749573b2739273827391739073b7534253a791857194718471927142715341218082703270b475a1849783917381738073b753537143717031))).map Grid.toRows)
private def box27959_9_gram6_run0 : Option (Grid 12) := box27959_9_gram6_run0Rows.map Grid.ofRows
private theorem box27959_9_gram6_run0_eq : (box27959_9_gram5_left.bind (run row27959Orientation.signs 32 0x21a9a2b692b6b2a6ba74a274a174a793b253a352427121905287a2b692b6b2a6a395b47596b4a784a284ba74a574a2749573b2739273827391739073b7534253a791857194718471927142715341218082703270b475a1849783917381738073b753537143717031)) = box27959_9_gram6_run0 := by decide +kernel

private def box27959_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_9_gram6_run0.bind (run row27959Orientation.signs 20 0x21a9a2b692b6b2a6ba74a274a174a793b253a352427121905287a2b692b6b2a6a395b47596b4a784))).map Grid.toRows)
private def box27959_9_gram6_run32 : Option (Grid 12) := box27959_9_gram6_run32Rows.map Grid.ofRows
private theorem box27959_9_gram6_run32_eq : (box27959_9_gram6_run0.bind (run row27959Orientation.signs 20 0x21a9a2b692b6b2a6ba74a274a174a793b253a352427121905287a2b692b6b2a6a395b47596b4a784)) = box27959_9_gram6_run32 := by decide +kernel

private theorem box27959_9_gram6_run : box27959_9_gram5_left.bind (run row27959Orientation.signs 52 0x21a9a2b692b6b2a6ba74a274a174a793b253a352427121905287a2b692b6b2a6a395b47596b4a784a284ba74a574a2749573b2739273827391739073b7534253a791857194718471927142715341218082703270b475a1849783917381738073b753537143717031) = box27959_9_gram6_run32 :=
  run_from_eq row27959Orientation.signs 32 20 0x21a9a2b692b6b2a6ba74a274a174a793b253a352427121905287a2b692b6b2a6a395b47596b4a784a284ba74a574a2749573b2739273827391739073b7534253a791857194718471927142715341218082703270b475a1849783917381738073b753537143717031 box27959_9_gram6_run0_eq (box27959_9_gram6_run32_eq)

def box27959_9_gram6 : Tree 12 := .close 52 0x21a9a2b692b6b2a6ba74a274a174a793b253a352427121905287a2b692b6b2a6a395b47596b4a784a284ba74a574a2749573b2739273827391739073b7534253a791857194718471927142715341218082703270b475a1849783917381738073b753537143717031
private theorem box27959_9_gram6_checked : box27959_9_gram6.checkToFrom row27959Orientation.signs (fun _ => false) box27959_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27959_9_gram6_run (by decide +kernel)

private def box27959_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_9_gram5_right.bind (run row27959Orientation.signs 32 0x42a942a8a2b692a59273ba53b253a35294a03210b397a2b6a574ba53b753b253a072a352a791a2819471827142712130b3975287a395a784a184957391739073b75385718471927153414031327021309783917381734253437132717031))).map Grid.toRows)
private def box27959_9_gram7_run0 : Option (Grid 12) := box27959_9_gram7_run0Rows.map Grid.ofRows
private theorem box27959_9_gram7_run0_eq : (box27959_9_gram5_right.bind (run row27959Orientation.signs 32 0x42a942a8a2b692a59273ba53b253a35294a03210b397a2b6a574ba53b753b253a072a352a791a2819471827142712130b3975287a395a784a184957391739073b75385718471927153414031327021309783917381734253437132717031)) = box27959_9_gram7_run0 := by decide +kernel

private def box27959_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_9_gram7_run0.bind (run row27959Orientation.signs 15 0x42a942a8a2b692a59273ba53b253a35294a03210b397a2b6a574ba53b753))).map Grid.toRows)
private def box27959_9_gram7_run32 : Option (Grid 12) := box27959_9_gram7_run32Rows.map Grid.ofRows
private theorem box27959_9_gram7_run32_eq : (box27959_9_gram7_run0.bind (run row27959Orientation.signs 15 0x42a942a8a2b692a59273ba53b253a35294a03210b397a2b6a574ba53b753)) = box27959_9_gram7_run32 := by decide +kernel

private theorem box27959_9_gram7_run : box27959_9_gram5_right.bind (run row27959Orientation.signs 47 0x42a942a8a2b692a59273ba53b253a35294a03210b397a2b6a574ba53b753b253a072a352a791a2819471827142712130b3975287a395a784a184957391739073b75385718471927153414031327021309783917381734253437132717031) = box27959_9_gram7_run32 :=
  run_from_eq row27959Orientation.signs 32 15 0x42a942a8a2b692a59273ba53b253a35294a03210b397a2b6a574ba53b753b253a072a352a791a2819471827142712130b3975287a395a784a184957391739073b75385718471927153414031327021309783917381734253437132717031 box27959_9_gram7_run0_eq (box27959_9_gram7_run32_eq)

def box27959_9_gram7 : Tree 12 := .close 47 0x42a942a8a2b692a59273ba53b253a35294a03210b397a2b6a574ba53b753b253a072a352a791a2819471827142712130b3975287a395a784a184957391739073b75385718471927153414031327021309783917381734253437132717031
private theorem box27959_9_gram7_checked : box27959_9_gram7.checkToFrom row27959Orientation.signs (fun _ => false) box27959_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box27959_9_gram7_run (by decide +kernel)

def box27959_9_gram5 : Tree 12 := .split 7 0xa784847197839283827381733271 3 7 (81522047929618) box27959_9_gram6 box27959_9_gram7
private theorem box27959_9_gram5_checked : box27959_9_gram5.checkToFrom row27959Orientation.signs (fun _ => false) box27959_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27959_9_gram5_run box27959_9_gram5_left_eq box27959_9_gram5_right_eq box27959_9_gram6_checked box27959_9_gram7_checked

def box27959_9_gram1 : Tree 12 := .split 0 0x0 3 7 (63940819372649) box27959_9_gram2 box27959_9_gram5
private theorem box27959_9_gram1_checked : box27959_9_gram1.checkToFrom row27959Orientation.signs (fun _ => false) box27959_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27959_9_gram1_run box27959_9_gram1_left_eq box27959_9_gram1_right_eq box27959_9_gram2_checked box27959_9_gram5_checked

private def box27959_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_9_gram0_right.bind (run row27959Orientation.signs 32 0xa2b6a295ba74a574b793a7939783928395738273b453b253a352a7425371437152714271a340213032107398b397a284a084b793978382738073a0626052a2818271527142714251705140517031502121303210739897832173b753504343713271))).map Grid.toRows)
private def box27959_9_gram8_run0 : Option (Grid 12) := box27959_9_gram8_run0Rows.map Grid.ofRows
private theorem box27959_9_gram8_run0_eq : (box27959_9_gram0_right.bind (run row27959Orientation.signs 32 0xa2b6a295ba74a574b793a7939783928395738273b453b253a352a7425371437152714271a340213032107398b397a284a084b793978382738073a0626052a2818271527142714251705140517031502121303210739897832173b753504343713271)) = box27959_9_gram8_run0 := by decide +kernel

private def box27959_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_9_gram8_run0.bind (run row27959Orientation.signs 17 0xa2b6a295ba74a574b793a7939783928395738273b453b253a352a742537143715271))).map Grid.toRows)
private def box27959_9_gram8_run32 : Option (Grid 12) := box27959_9_gram8_run32Rows.map Grid.ofRows
private theorem box27959_9_gram8_run32_eq : (box27959_9_gram8_run0.bind (run row27959Orientation.signs 17 0xa2b6a295ba74a574b793a7939783928395738273b453b253a352a742537143715271)) = box27959_9_gram8_run32 := by decide +kernel

private theorem box27959_9_gram8_run : box27959_9_gram0_right.bind (run row27959Orientation.signs 49 0xa2b6a295ba74a574b793a7939783928395738273b453b253a352a7425371437152714271a340213032107398b397a284a084b793978382738073a0626052a2818271527142714251705140517031502121303210739897832173b753504343713271) = box27959_9_gram8_run32 :=
  run_from_eq row27959Orientation.signs 32 17 0xa2b6a295ba74a574b793a7939783928395738273b453b253a352a7425371437152714271a340213032107398b397a284a084b793978382738073a0626052a2818271527142714251705140517031502121303210739897832173b753504343713271 box27959_9_gram8_run0_eq (box27959_9_gram8_run32_eq)

def box27959_9_gram8 : Tree 12 := .close 49 0xa2b6a295ba74a574b793a7939783928395738273b453b253a352a7425371437152714271a340213032107398b397a284a084b793978382738073a0626052a2818271527142714251705140517031502121303210739897832173b753504343713271
private theorem box27959_9_gram8_checked : box27959_9_gram8.checkToFrom row27959Orientation.signs (fun _ => false) box27959_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box27959_9_gram8_run (by decide +kernel)

def box27959_9_gram0 : Tree 12 := .split 12 0x4350321073985021215097a8a7815021a184847182718541 3 7 (99103276486588) box27959_9_gram1 box27959_9_gram8
private theorem box27959_9_gram0_checked : box27959_9_gram0.checkToFrom row27959Orientation.signs (fun _ => false) box27959_9_start = true :=
  Tree.checkToFrom_split_eq box27959_9_gram0_run box27959_9_gram0_left_eq box27959_9_gram0_right_eq box27959_9_gram1_checked box27959_9_gram8_checked

def box27959_9 : CoherenceTree 12 := .box box27959_9_gram0

theorem box27959_9_checked : box27959_9.withAngles row27959Pattern row27959Orientation.signs row27959Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27959Pattern) (s := row27959Orientation.signs) (cuts := row27959Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27959_9_gram0)
    box27959_9_start_eq box27959_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
