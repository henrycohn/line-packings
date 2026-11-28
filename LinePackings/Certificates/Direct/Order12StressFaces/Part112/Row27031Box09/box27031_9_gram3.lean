module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.Bounds

/-! # Gram checks for row 27031 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram2_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_9_gram3_run0 : Option (Grid 12) := box27031_9_gram3_run0Rows.map Grid.ofRows
private theorem box27031_9_gram3_run0_eq : (box27031_9_gram2_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_9_gram3_run0 := by decide +kernel

private theorem box27031_9_gram3_run : box27031_9_gram2_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_9_gram3_run0 :=
  box27031_9_gram3_run0_eq

private def box27031_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram3_run0 0 0 4 7 (-115399824534878) false).map Grid.toRows)
private def box27031_9_gram3_left : Option (Grid 12) := box27031_9_gram3_leftRows.map Grid.ofRows
private theorem box27031_9_gram3_left_eq : splitChild? row27031Orientation.signs box27031_9_gram3_run0 0 0 4 7 (-115399824534878) false = box27031_9_gram3_left := by decide +kernel

private def box27031_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram3_run0 0 0 4 7 (-115399824534878) true).map Grid.toRows)
private def box27031_9_gram3_right : Option (Grid 12) := box27031_9_gram3_rightRows.map Grid.ofRows
private theorem box27031_9_gram3_right_eq : splitChild? row27031Orientation.signs box27031_9_gram3_run0 0 0 4 7 (-115399824534878) true = box27031_9_gram3_right := by decide +kernel

private def box27031_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram3_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_9_gram4_run0 : Option (Grid 12) := box27031_9_gram4_run0Rows.map Grid.ofRows
private theorem box27031_9_gram4_run0_eq : (box27031_9_gram3_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_9_gram4_run0 := by decide +kernel

private theorem box27031_9_gram4_run : box27031_9_gram3_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_9_gram4_run0 :=
  box27031_9_gram4_run0_eq

private def box27031_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram4_run0 0 0 0 10 (-160487578222320) false).map Grid.toRows)
private def box27031_9_gram4_left : Option (Grid 12) := box27031_9_gram4_leftRows.map Grid.ofRows
private theorem box27031_9_gram4_left_eq : splitChild? row27031Orientation.signs box27031_9_gram4_run0 0 0 0 10 (-160487578222320) false = box27031_9_gram4_left := by decide +kernel

private def box27031_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram4_run0 0 0 0 10 (-160487578222320) true).map Grid.toRows)
private def box27031_9_gram4_right : Option (Grid 12) := box27031_9_gram4_rightRows.map Grid.ofRows
private theorem box27031_9_gram4_right_eq : splitChild? row27031Orientation.signs box27031_9_gram4_run0 0 0 0 10 (-160487578222320) true = box27031_9_gram4_right := by decide +kernel

private def box27031_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram4_left.bind (run row27031Orientation.signs 9 0x423032102150a23050a1a130a320a410a310))).map Grid.toRows)
private def box27031_9_gram5_run0 : Option (Grid 12) := box27031_9_gram5_run0Rows.map Grid.ofRows
private theorem box27031_9_gram5_run0_eq : (box27031_9_gram4_left.bind (run row27031Orientation.signs 9 0x423032102150a23050a1a130a320a410a310)) = box27031_9_gram5_run0 := by decide +kernel

private theorem box27031_9_gram5_run : box27031_9_gram4_left.bind (run row27031Orientation.signs 9 0x423032102150a23050a1a130a320a410a310) = box27031_9_gram5_run0 :=
  box27031_9_gram5_run0_eq

private def box27031_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram5_run0 0 0 0 7 (69358615698395) false).map Grid.toRows)
private def box27031_9_gram5_left : Option (Grid 12) := box27031_9_gram5_leftRows.map Grid.ofRows
private theorem box27031_9_gram5_left_eq : splitChild? row27031Orientation.signs box27031_9_gram5_run0 0 0 0 7 (69358615698395) false = box27031_9_gram5_left := by decide +kernel

private def box27031_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram5_run0 0 0 0 7 (69358615698395) true).map Grid.toRows)
private def box27031_9_gram5_right : Option (Grid 12) := box27031_9_gram5_rightRows.map Grid.ofRows
private theorem box27031_9_gram5_right_eq : splitChild? row27031Orientation.signs box27031_9_gram5_run0 0 0 0 7 (69358615698395) true = box27031_9_gram5_right := by decide +kernel

private def box27031_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram5_left.bind (run row27031Orientation.signs 32 0x52a7a253a35250a15431532175a032502150a1302130a320a253a35250a1532132502150a1302130a320a253a35250a1532132502150a1302130a320a253532132502130a320a253a35250a13250a130a320a25353212130a352325052a775a071a0a270))).map Grid.toRows)
private def box27031_9_gram6_run0 : Option (Grid 12) := box27031_9_gram6_run0Rows.map Grid.ofRows
private theorem box27031_9_gram6_run0_eq : (box27031_9_gram5_left.bind (run row27031Orientation.signs 32 0x52a7a253a35250a15431532175a032502150a1302130a320a253a35250a1532132502150a1302130a320a253a35250a1532132502150a1302130a320a253532132502130a320a253a35250a13250a130a320a25353212130a352325052a775a071a0a270)) = box27031_9_gram6_run0 := by decide +kernel

private def box27031_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram6_run0.bind (run row27031Orientation.signs 18 0x52a7a253a35250a15431532175a032502150a1302130a320a253a35250a1532132502150))).map Grid.toRows)
private def box27031_9_gram6_run32 : Option (Grid 12) := box27031_9_gram6_run32Rows.map Grid.ofRows
private theorem box27031_9_gram6_run32_eq : (box27031_9_gram6_run0.bind (run row27031Orientation.signs 18 0x52a7a253a35250a15431532175a032502150a1302130a320a253a35250a1532132502150)) = box27031_9_gram6_run32 := by decide +kernel

private theorem box27031_9_gram6_run : box27031_9_gram5_left.bind (run row27031Orientation.signs 50 0x52a7a253a35250a15431532175a032502150a1302130a320a253a35250a1532132502150a1302130a320a253a35250a1532132502150a1302130a320a253532132502130a320a253a35250a13250a130a320a25353212130a352325052a775a071a0a270) = box27031_9_gram6_run32 :=
  run_from_eq row27031Orientation.signs 32 18 0x52a7a253a35250a15431532175a032502150a1302130a320a253a35250a1532132502150a1302130a320a253a35250a1532132502150a1302130a320a253532132502130a320a253a35250a13250a130a320a25353212130a352325052a775a071a0a270 box27031_9_gram6_run0_eq (box27031_9_gram6_run32_eq)

private def box27031_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram6_run32 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box27031_9_gram6_left : Option (Grid 12) := box27031_9_gram6_leftRows.map Grid.ofRows
private theorem box27031_9_gram6_left_eq : splitChild? row27031Orientation.signs box27031_9_gram6_run32 0 0 4 7 (-161441033371360) false = box27031_9_gram6_left := by decide +kernel

private def box27031_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram6_run32 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box27031_9_gram6_right : Option (Grid 12) := box27031_9_gram6_rightRows.map Grid.ofRows
private theorem box27031_9_gram6_right_eq : splitChild? row27031Orientation.signs box27031_9_gram6_run32 0 0 4 7 (-161441033371360) true = box27031_9_gram6_right := by decide +kernel

private def box27031_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram6_left.bind (run row27031Orientation.signs 32 0xa043a472a4525432423153213240214021304210321052a742a7a2532143a352a43142315321325021507540a13021305420a32052a742a7a253a35250a1a4315321325021507540a1302130a3205410))).map Grid.toRows)
private def box27031_9_gram7_run0 : Option (Grid 12) := box27031_9_gram7_run0Rows.map Grid.ofRows
private theorem box27031_9_gram7_run0_eq : (box27031_9_gram6_left.bind (run row27031Orientation.signs 32 0xa043a472a4525432423153213240214021304210321052a742a7a2532143a352a43142315321325021507540a13021305420a32052a742a7a253a35250a1a4315321325021507540a1302130a3205410)) = box27031_9_gram7_run0 := by decide +kernel

private def box27031_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram7_run0.bind (run row27031Orientation.signs 8 0xa043a472a45254324231532132402140))).map Grid.toRows)
private def box27031_9_gram7_run32 : Option (Grid 12) := box27031_9_gram7_run32Rows.map Grid.ofRows
private theorem box27031_9_gram7_run32_eq : (box27031_9_gram7_run0.bind (run row27031Orientation.signs 8 0xa043a472a45254324231532132402140)) = box27031_9_gram7_run32 := by decide +kernel

private theorem box27031_9_gram7_run : box27031_9_gram6_left.bind (run row27031Orientation.signs 40 0xa043a472a4525432423153213240214021304210321052a742a7a2532143a352a43142315321325021507540a13021305420a32052a742a7a253a35250a1a4315321325021507540a1302130a3205410) = box27031_9_gram7_run32 :=
  run_from_eq row27031Orientation.signs 32 8 0xa043a472a4525432423153213240214021304210321052a742a7a2532143a352a43142315321325021507540a13021305420a32052a742a7a253a35250a1a4315321325021507540a1302130a3205410 box27031_9_gram7_run0_eq (box27031_9_gram7_run32_eq)

def box27031_9_gram7 : Tree 12 := .close 40 0xa043a472a4525432423153213240214021304210321052a742a7a2532143a352a43142315321325021507540a13021305420a32052a742a7a253a35250a1a4315321325021507540a1302130a3205410
private theorem box27031_9_gram7_checked : box27031_9_gram7.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram7_run (by decide +kernel)

private def box27031_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram6_right.bind (run row27031Orientation.signs 5 0x70437341734071407320))).map Grid.toRows)
private def box27031_9_gram8_run0 : Option (Grid 12) := box27031_9_gram8_run0Rows.map Grid.ofRows
private theorem box27031_9_gram8_run0_eq : (box27031_9_gram6_right.bind (run row27031Orientation.signs 5 0x70437341734071407320)) = box27031_9_gram8_run0 := by decide +kernel

private theorem box27031_9_gram8_run : box27031_9_gram6_right.bind (run row27031Orientation.signs 5 0x70437341734071407320) = box27031_9_gram8_run0 :=
  box27031_9_gram8_run0_eq

def box27031_9_gram8 : Tree 12 := .close 5 0x70437341734071407320
private theorem box27031_9_gram8_checked : box27031_9_gram8.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram8_run (by decide +kernel)

def box27031_9_gram6 : Tree 12 := .split 50 0x52a7a253a35250a15431532175a032502150a1302130a320a253a35250a1532132502150a1302130a320a253a35250a1532132502150a1302130a320a253532132502130a320a253a35250a13250a130a320a25353212130a352325052a775a071a0a270 4 7 (-161441033371360) box27031_9_gram7 box27031_9_gram8
private theorem box27031_9_gram6_checked : box27031_9_gram6.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram6_run box27031_9_gram6_left_eq box27031_9_gram6_right_eq box27031_9_gram7_checked box27031_9_gram8_checked

private def box27031_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram5_right.bind (run row27031Orientation.signs 18 0x325052102130325052102130325052102130325052102130325052102130325052102130))).map Grid.toRows)
private def box27031_9_gram9_run0 : Option (Grid 12) := box27031_9_gram9_run0Rows.map Grid.ofRows
private theorem box27031_9_gram9_run0_eq : (box27031_9_gram5_right.bind (run row27031Orientation.signs 18 0x325052102130325052102130325052102130325052102130325052102130325052102130)) = box27031_9_gram9_run0 := by decide +kernel

private theorem box27031_9_gram9_run : box27031_9_gram5_right.bind (run row27031Orientation.signs 18 0x325052102130325052102130325052102130325052102130325052102130325052102130) = box27031_9_gram9_run0 :=
  box27031_9_gram9_run0_eq

private def box27031_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram9_run0 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box27031_9_gram9_left : Option (Grid 12) := box27031_9_gram9_leftRows.map Grid.ofRows
private theorem box27031_9_gram9_left_eq : splitChild? row27031Orientation.signs box27031_9_gram9_run0 0 0 4 7 (-161441033371360) false = box27031_9_gram9_left := by decide +kernel

private def box27031_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram9_run0 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box27031_9_gram9_right : Option (Grid 12) := box27031_9_gram9_rightRows.map Grid.ofRows
private theorem box27031_9_gram9_right_eq : splitChild? row27031Orientation.signs box27031_9_gram9_run0 0 0 4 7 (-161441033371360) true = box27031_9_gram9_right := by decide +kernel

private theorem box27031_9_gram10_run : box27031_9_gram9_left.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram9_left :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram9_left

private def box27031_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram9_left 0 0 0 10 (-183984910215081) false).map Grid.toRows)
private def box27031_9_gram10_left : Option (Grid 12) := box27031_9_gram10_leftRows.map Grid.ofRows
private theorem box27031_9_gram10_left_eq : splitChild? row27031Orientation.signs box27031_9_gram9_left 0 0 0 10 (-183984910215081) false = box27031_9_gram10_left := by decide +kernel

private def box27031_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram9_left 0 0 0 10 (-183984910215081) true).map Grid.toRows)
private def box27031_9_gram10_right : Option (Grid 12) := box27031_9_gram10_rightRows.map Grid.ofRows
private theorem box27031_9_gram10_right_eq : splitChild? row27031Orientation.signs box27031_9_gram9_left 0 0 0 10 (-183984910215081) true = box27031_9_gram10_right := by decide +kernel

private def box27031_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram10_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_9_gram11_run0 : Option (Grid 12) := box27031_9_gram11_run0Rows.map Grid.ofRows
private theorem box27031_9_gram11_run0_eq : (box27031_9_gram10_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_9_gram11_run0 := by decide +kernel

private theorem box27031_9_gram11_run : box27031_9_gram10_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_9_gram11_run0 :=
  box27031_9_gram11_run0_eq

def box27031_9_gram11 : Tree 12 := .close 1 0xa210
private theorem box27031_9_gram11_checked : box27031_9_gram11.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram11_run (by decide +kernel)

private def box27031_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram10_right.bind (run row27031Orientation.signs 19 0x3120214042102143324042313240213042312150324042a750a1a4314231a230a130a410a310))).map Grid.toRows)
private def box27031_9_gram12_run0 : Option (Grid 12) := box27031_9_gram12_run0Rows.map Grid.ofRows
private theorem box27031_9_gram12_run0_eq : (box27031_9_gram10_right.bind (run row27031Orientation.signs 19 0x3120214042102143324042313240213042312150324042a750a1a4314231a230a130a410a310)) = box27031_9_gram12_run0 := by decide +kernel

private theorem box27031_9_gram12_run : box27031_9_gram10_right.bind (run row27031Orientation.signs 19 0x3120214042102143324042313240213042312150324042a750a1a4314231a230a130a410a310) = box27031_9_gram12_run0 :=
  box27031_9_gram12_run0_eq

def box27031_9_gram12 : Tree 12 := .close 19 0x3120214042102143324042313240213042312150324042a750a1a4314231a230a130a410a310
private theorem box27031_9_gram12_checked : box27031_9_gram12.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram12_run (by decide +kernel)

def box27031_9_gram10 : Tree 12 := .split 0 0x0 0 10 (-183984910215081) box27031_9_gram11 box27031_9_gram12
private theorem box27031_9_gram10_checked : box27031_9_gram10.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram10_run box27031_9_gram10_left_eq box27031_9_gram10_right_eq box27031_9_gram11_checked box27031_9_gram12_checked

private def box27031_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram9_right.bind (run row27031Orientation.signs 11 0x7420421042a72143704242313240742042a742312130))).map Grid.toRows)
private def box27031_9_gram13_run0 : Option (Grid 12) := box27031_9_gram13_run0Rows.map Grid.ofRows
private theorem box27031_9_gram13_run0_eq : (box27031_9_gram9_right.bind (run row27031Orientation.signs 11 0x7420421042a72143704242313240742042a742312130)) = box27031_9_gram13_run0 := by decide +kernel

private theorem box27031_9_gram13_run : box27031_9_gram9_right.bind (run row27031Orientation.signs 11 0x7420421042a72143704242313240742042a742312130) = box27031_9_gram13_run0 :=
  box27031_9_gram13_run0_eq

def box27031_9_gram13 : Tree 12 := .close 11 0x7420421042a72143704242313240742042a742312130
private theorem box27031_9_gram13_checked : box27031_9_gram13.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram13_run (by decide +kernel)

def box27031_9_gram9 : Tree 12 := .split 18 0x325052102130325052102130325052102130325052102130325052102130325052102130 4 7 (-161441033371360) box27031_9_gram10 box27031_9_gram13
private theorem box27031_9_gram9_checked : box27031_9_gram9.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram9_run box27031_9_gram9_left_eq box27031_9_gram9_right_eq box27031_9_gram10_checked box27031_9_gram13_checked

def box27031_9_gram5 : Tree 12 := .split 9 0x423032102150a23050a1a130a320a410a310 0 7 (69358615698395) box27031_9_gram6 box27031_9_gram9
private theorem box27031_9_gram5_checked : box27031_9_gram5.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram5_run box27031_9_gram5_left_eq box27031_9_gram5_right_eq box27031_9_gram6_checked box27031_9_gram9_checked

private theorem box27031_9_gram14_run : box27031_9_gram4_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram4_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram4_right

private def box27031_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram4_right 0 0 0 7 (69358615698395) false).map Grid.toRows)
private def box27031_9_gram14_left : Option (Grid 12) := box27031_9_gram14_leftRows.map Grid.ofRows
private theorem box27031_9_gram14_left_eq : splitChild? row27031Orientation.signs box27031_9_gram4_right 0 0 0 7 (69358615698395) false = box27031_9_gram14_left := by decide +kernel

private def box27031_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram4_right 0 0 0 7 (69358615698395) true).map Grid.toRows)
private def box27031_9_gram14_right : Option (Grid 12) := box27031_9_gram14_rightRows.map Grid.ofRows
private theorem box27031_9_gram14_right_eq : splitChild? row27031Orientation.signs box27031_9_gram4_right 0 0 0 7 (69358615698395) true = box27031_9_gram14_right := by decide +kernel

private theorem box27031_9_gram15_run : box27031_9_gram14_left.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram14_left :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram14_left

private def box27031_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram14_left 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box27031_9_gram15_left : Option (Grid 12) := box27031_9_gram15_leftRows.map Grid.ofRows
private theorem box27031_9_gram15_left_eq : splitChild? row27031Orientation.signs box27031_9_gram14_left 0 0 4 7 (-161441033371360) false = box27031_9_gram15_left := by decide +kernel

private def box27031_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram14_left 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box27031_9_gram15_right : Option (Grid 12) := box27031_9_gram15_rightRows.map Grid.ofRows
private theorem box27031_9_gram15_right_eq : splitChild? row27031Orientation.signs box27031_9_gram14_left 0 0 4 7 (-161441033371360) true = box27031_9_gram15_right := by decide +kernel

private def box27031_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram15_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_9_gram16_run0 : Option (Grid 12) := box27031_9_gram16_run0Rows.map Grid.ofRows
private theorem box27031_9_gram16_run0_eq : (box27031_9_gram15_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_9_gram16_run0 := by decide +kernel

private theorem box27031_9_gram16_run : box27031_9_gram15_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_9_gram16_run0 :=
  box27031_9_gram16_run0_eq

private def box27031_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram16_run0 0 0 0 10 (-136990246229560) false).map Grid.toRows)
private def box27031_9_gram16_left : Option (Grid 12) := box27031_9_gram16_leftRows.map Grid.ofRows
private theorem box27031_9_gram16_left_eq : splitChild? row27031Orientation.signs box27031_9_gram16_run0 0 0 0 10 (-136990246229560) false = box27031_9_gram16_left := by decide +kernel

private def box27031_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram16_run0 0 0 0 10 (-136990246229560) true).map Grid.toRows)
private def box27031_9_gram16_right : Option (Grid 12) := box27031_9_gram16_rightRows.map Grid.ofRows
private theorem box27031_9_gram16_right_eq : splitChild? row27031Orientation.signs box27031_9_gram16_run0 0 0 0 10 (-136990246229560) true = box27031_9_gram16_right := by decide +kernel

private def box27031_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram16_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_9_gram17_run0 : Option (Grid 12) := box27031_9_gram17_run0Rows.map Grid.ofRows
private theorem box27031_9_gram17_run0_eq : (box27031_9_gram16_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_9_gram17_run0 := by decide +kernel

private theorem box27031_9_gram17_run : box27031_9_gram16_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_9_gram17_run0 :=
  box27031_9_gram17_run0_eq

private def box27031_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram17_run0 0 0 0 7 (46338011280154) false).map Grid.toRows)
private def box27031_9_gram17_left : Option (Grid 12) := box27031_9_gram17_leftRows.map Grid.ofRows
private theorem box27031_9_gram17_left_eq : splitChild? row27031Orientation.signs box27031_9_gram17_run0 0 0 0 7 (46338011280154) false = box27031_9_gram17_left := by decide +kernel

private def box27031_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram17_run0 0 0 0 7 (46338011280154) true).map Grid.toRows)
private def box27031_9_gram17_right : Option (Grid 12) := box27031_9_gram17_rightRows.map Grid.ofRows
private theorem box27031_9_gram17_right_eq : splitChild? row27031Orientation.signs box27031_9_gram17_run0 0 0 0 7 (46338011280154) true = box27031_9_gram17_right := by decide +kernel

private def box27031_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram17_left.bind (run row27031Orientation.signs 10 0xa7527540541050a775407520541050a775a0a270))).map Grid.toRows)
private def box27031_9_gram18_run0 : Option (Grid 12) := box27031_9_gram18_run0Rows.map Grid.ofRows
private theorem box27031_9_gram18_run0_eq : (box27031_9_gram17_left.bind (run row27031Orientation.signs 10 0xa7527540541050a775407520541050a775a0a270)) = box27031_9_gram18_run0 := by decide +kernel

private theorem box27031_9_gram18_run : box27031_9_gram17_left.bind (run row27031Orientation.signs 10 0xa7527540541050a775407520541050a775a0a270) = box27031_9_gram18_run0 :=
  box27031_9_gram18_run0_eq

def box27031_9_gram18 : Tree 12 := .close 10 0xa7527540541050a775407520541050a775a0a270
private theorem box27031_9_gram18_checked : box27031_9_gram18.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram18_run (by decide +kernel)

private theorem box27031_9_gram19_run : box27031_9_gram17_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram17_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram17_right

private def box27031_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram17_right 0 0 4 7 (-184461637789601) false).map Grid.toRows)
private def box27031_9_gram19_left : Option (Grid 12) := box27031_9_gram19_leftRows.map Grid.ofRows
private theorem box27031_9_gram19_left_eq : splitChild? row27031Orientation.signs box27031_9_gram17_right 0 0 4 7 (-184461637789601) false = box27031_9_gram19_left := by decide +kernel

private def box27031_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram17_right 0 0 4 7 (-184461637789601) true).map Grid.toRows)
private def box27031_9_gram19_right : Option (Grid 12) := box27031_9_gram19_rightRows.map Grid.ofRows
private theorem box27031_9_gram19_right_eq : splitChild? row27031Orientation.signs box27031_9_gram17_right 0 0 4 7 (-184461637789601) true = box27031_9_gram19_right := by decide +kernel

private def box27031_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram19_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_9_gram20_run0 : Option (Grid 12) := box27031_9_gram20_run0Rows.map Grid.ofRows
private theorem box27031_9_gram20_run0_eq : (box27031_9_gram19_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_9_gram20_run0 := by decide +kernel

private theorem box27031_9_gram20_run : box27031_9_gram19_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_9_gram20_run0 :=
  box27031_9_gram20_run0_eq

def box27031_9_gram20 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_9_gram20_checked : box27031_9_gram20.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram20_run (by decide +kernel)

private def box27031_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram19_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_9_gram21_run0 : Option (Grid 12) := box27031_9_gram21_run0Rows.map Grid.ofRows
private theorem box27031_9_gram21_run0_eq : (box27031_9_gram19_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_9_gram21_run0 := by decide +kernel

private theorem box27031_9_gram21_run : box27031_9_gram19_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_9_gram21_run0 :=
  box27031_9_gram21_run0_eq

def box27031_9_gram21 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_9_gram21_checked : box27031_9_gram21.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram21_run (by decide +kernel)

def box27031_9_gram19 : Tree 12 := .split 0 0x0 4 7 (-184461637789601) box27031_9_gram20 box27031_9_gram21
private theorem box27031_9_gram19_checked : box27031_9_gram19.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram19_run box27031_9_gram19_left_eq box27031_9_gram19_right_eq box27031_9_gram20_checked box27031_9_gram21_checked

def box27031_9_gram17 : Tree 12 := .split 1 0xa130 0 7 (46338011280154) box27031_9_gram18 box27031_9_gram19
private theorem box27031_9_gram17_checked : box27031_9_gram17.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram17_run box27031_9_gram17_left_eq box27031_9_gram17_right_eq box27031_9_gram18_checked box27031_9_gram19_checked

private def box27031_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram16_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_9_gram22_run0 : Option (Grid 12) := box27031_9_gram22_run0Rows.map Grid.ofRows
private theorem box27031_9_gram22_run0_eq : (box27031_9_gram16_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_9_gram22_run0 := by decide +kernel

private theorem box27031_9_gram22_run : box27031_9_gram16_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_9_gram22_run0 :=
  box27031_9_gram22_run0_eq

private def box27031_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram22_run0 0 0 0 7 (46338011280154) false).map Grid.toRows)
private def box27031_9_gram22_left : Option (Grid 12) := box27031_9_gram22_leftRows.map Grid.ofRows
private theorem box27031_9_gram22_left_eq : splitChild? row27031Orientation.signs box27031_9_gram22_run0 0 0 0 7 (46338011280154) false = box27031_9_gram22_left := by decide +kernel

private def box27031_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram22_run0 0 0 0 7 (46338011280154) true).map Grid.toRows)
private def box27031_9_gram22_right : Option (Grid 12) := box27031_9_gram22_rightRows.map Grid.ofRows
private theorem box27031_9_gram22_right_eq : splitChild? row27031Orientation.signs box27031_9_gram22_run0 0 0 0 7 (46338011280154) true = box27031_9_gram22_right := by decide +kernel

private def box27031_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram22_left.bind (run row27031Orientation.signs 3 0x907292a7a270))).map Grid.toRows)
private def box27031_9_gram23_run0 : Option (Grid 12) := box27031_9_gram23_run0Rows.map Grid.ofRows
private theorem box27031_9_gram23_run0_eq : (box27031_9_gram22_left.bind (run row27031Orientation.signs 3 0x907292a7a270)) = box27031_9_gram23_run0 := by decide +kernel

private theorem box27031_9_gram23_run : box27031_9_gram22_left.bind (run row27031Orientation.signs 3 0x907292a7a270) = box27031_9_gram23_run0 :=
  box27031_9_gram23_run0_eq

private def box27031_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram23_run0 0 0 4 7 (-184461637789601) false).map Grid.toRows)
private def box27031_9_gram23_left : Option (Grid 12) := box27031_9_gram23_leftRows.map Grid.ofRows
private theorem box27031_9_gram23_left_eq : splitChild? row27031Orientation.signs box27031_9_gram23_run0 0 0 4 7 (-184461637789601) false = box27031_9_gram23_left := by decide +kernel

private def box27031_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram23_run0 0 0 4 7 (-184461637789601) true).map Grid.toRows)
private def box27031_9_gram23_right : Option (Grid 12) := box27031_9_gram23_rightRows.map Grid.ofRows
private theorem box27031_9_gram23_right_eq : splitChild? row27031Orientation.signs box27031_9_gram23_run0 0 0 4 7 (-184461637789601) true = box27031_9_gram23_right := by decide +kernel

private def box27031_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram23_left.bind (run row27031Orientation.signs 8 0x90319170934071407194917490747140))).map Grid.toRows)
private def box27031_9_gram24_run0 : Option (Grid 12) := box27031_9_gram24_run0Rows.map Grid.ofRows
private theorem box27031_9_gram24_run0_eq : (box27031_9_gram23_left.bind (run row27031Orientation.signs 8 0x90319170934071407194917490747140)) = box27031_9_gram24_run0 := by decide +kernel

private theorem box27031_9_gram24_run : box27031_9_gram23_left.bind (run row27031Orientation.signs 8 0x90319170934071407194917490747140) = box27031_9_gram24_run0 :=
  box27031_9_gram24_run0_eq

def box27031_9_gram24 : Tree 12 := .close 8 0x90319170934071407194917490747140
private theorem box27031_9_gram24_checked : box27031_9_gram24.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram24_run (by decide +kernel)

private def box27031_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram23_right.bind (run row27031Orientation.signs 2 0xa174a470))).map Grid.toRows)
private def box27031_9_gram25_run0 : Option (Grid 12) := box27031_9_gram25_run0Rows.map Grid.ofRows
private theorem box27031_9_gram25_run0_eq : (box27031_9_gram23_right.bind (run row27031Orientation.signs 2 0xa174a470)) = box27031_9_gram25_run0 := by decide +kernel

private theorem box27031_9_gram25_run : box27031_9_gram23_right.bind (run row27031Orientation.signs 2 0xa174a470) = box27031_9_gram25_run0 :=
  box27031_9_gram25_run0_eq

def box27031_9_gram25 : Tree 12 := .close 2 0xa174a470
private theorem box27031_9_gram25_checked : box27031_9_gram25.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram25_run (by decide +kernel)

def box27031_9_gram23 : Tree 12 := .split 3 0x907292a7a270 4 7 (-184461637789601) box27031_9_gram24 box27031_9_gram25
private theorem box27031_9_gram23_checked : box27031_9_gram23.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram23_run box27031_9_gram23_left_eq box27031_9_gram23_right_eq box27031_9_gram24_checked box27031_9_gram25_checked

private theorem box27031_9_gram26_run : box27031_9_gram22_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram22_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram22_right

private def box27031_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram22_right 0 0 4 7 (-184461637789601) false).map Grid.toRows)
private def box27031_9_gram26_left : Option (Grid 12) := box27031_9_gram26_leftRows.map Grid.ofRows
private theorem box27031_9_gram26_left_eq : splitChild? row27031Orientation.signs box27031_9_gram22_right 0 0 4 7 (-184461637789601) false = box27031_9_gram26_left := by decide +kernel

private def box27031_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram22_right 0 0 4 7 (-184461637789601) true).map Grid.toRows)
private def box27031_9_gram26_right : Option (Grid 12) := box27031_9_gram26_rightRows.map Grid.ofRows
private theorem box27031_9_gram26_right_eq : splitChild? row27031Orientation.signs box27031_9_gram22_right 0 0 4 7 (-184461637789601) true = box27031_9_gram26_right := by decide +kernel

private def box27031_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram26_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_9_gram27_run0 : Option (Grid 12) := box27031_9_gram27_run0Rows.map Grid.ofRows
private theorem box27031_9_gram27_run0_eq : (box27031_9_gram26_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_9_gram27_run0 := by decide +kernel

private theorem box27031_9_gram27_run : box27031_9_gram26_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_9_gram27_run0 :=
  box27031_9_gram27_run0_eq

def box27031_9_gram27 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_9_gram27_checked : box27031_9_gram27.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram27_run (by decide +kernel)

private def box27031_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram26_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_9_gram28_run0 : Option (Grid 12) := box27031_9_gram28_run0Rows.map Grid.ofRows
private theorem box27031_9_gram28_run0_eq : (box27031_9_gram26_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_9_gram28_run0 := by decide +kernel

private theorem box27031_9_gram28_run : box27031_9_gram26_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_9_gram28_run0 :=
  box27031_9_gram28_run0_eq

def box27031_9_gram28 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_9_gram28_checked : box27031_9_gram28.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram28_run (by decide +kernel)

def box27031_9_gram26 : Tree 12 := .split 0 0x0 4 7 (-184461637789601) box27031_9_gram27 box27031_9_gram28
private theorem box27031_9_gram26_checked : box27031_9_gram26.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram26_run box27031_9_gram26_left_eq box27031_9_gram26_right_eq box27031_9_gram27_checked box27031_9_gram28_checked

def box27031_9_gram22 : Tree 12 := .split 1 0xa130 0 7 (46338011280154) box27031_9_gram23 box27031_9_gram26
private theorem box27031_9_gram22_checked : box27031_9_gram22.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram22_run box27031_9_gram22_left_eq box27031_9_gram22_right_eq box27031_9_gram23_checked box27031_9_gram26_checked

def box27031_9_gram16 : Tree 12 := .split 2 0xa4977194 0 10 (-136990246229560) box27031_9_gram17 box27031_9_gram22
private theorem box27031_9_gram16_checked : box27031_9_gram16.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram16_run box27031_9_gram16_left_eq box27031_9_gram16_right_eq box27031_9_gram17_checked box27031_9_gram22_checked

private theorem box27031_9_gram29_run : box27031_9_gram15_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram15_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram15_right

private def box27031_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram15_right 0 0 0 10 (-136990246229560) false).map Grid.toRows)
private def box27031_9_gram29_left : Option (Grid 12) := box27031_9_gram29_leftRows.map Grid.ofRows
private theorem box27031_9_gram29_left_eq : splitChild? row27031Orientation.signs box27031_9_gram15_right 0 0 0 10 (-136990246229560) false = box27031_9_gram29_left := by decide +kernel

private def box27031_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram15_right 0 0 0 10 (-136990246229560) true).map Grid.toRows)
private def box27031_9_gram29_right : Option (Grid 12) := box27031_9_gram29_rightRows.map Grid.ofRows
private theorem box27031_9_gram29_right_eq : splitChild? row27031Orientation.signs box27031_9_gram15_right 0 0 0 10 (-136990246229560) true = box27031_9_gram29_right := by decide +kernel

private def box27031_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram29_left.bind (run row27031Orientation.signs 15 0x43212140213032102143423132a0a340213042a732a0a470a270a410a310))).map Grid.toRows)
private def box27031_9_gram30_run0 : Option (Grid 12) := box27031_9_gram30_run0Rows.map Grid.ofRows
private theorem box27031_9_gram30_run0_eq : (box27031_9_gram29_left.bind (run row27031Orientation.signs 15 0x43212140213032102143423132a0a340213042a732a0a470a270a410a310)) = box27031_9_gram30_run0 := by decide +kernel

private theorem box27031_9_gram30_run : box27031_9_gram29_left.bind (run row27031Orientation.signs 15 0x43212140213032102143423132a0a340213042a732a0a470a270a410a310) = box27031_9_gram30_run0 :=
  box27031_9_gram30_run0_eq

def box27031_9_gram30 : Tree 12 := .close 15 0x43212140213032102143423132a0a340213042a732a0a470a270a410a310
private theorem box27031_9_gram30_checked : box27031_9_gram30.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram30_run (by decide +kernel)

private def box27031_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram29_right.bind (run row27031Orientation.signs 3 0xa270a130a410))).map Grid.toRows)
private def box27031_9_gram31_run0 : Option (Grid 12) := box27031_9_gram31_run0Rows.map Grid.ofRows
private theorem box27031_9_gram31_run0_eq : (box27031_9_gram29_right.bind (run row27031Orientation.signs 3 0xa270a130a410)) = box27031_9_gram31_run0 := by decide +kernel

private theorem box27031_9_gram31_run : box27031_9_gram29_right.bind (run row27031Orientation.signs 3 0xa270a130a410) = box27031_9_gram31_run0 :=
  box27031_9_gram31_run0_eq

private def box27031_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram31_run0 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box27031_9_gram31_left : Option (Grid 12) := box27031_9_gram31_leftRows.map Grid.ofRows
private theorem box27031_9_gram31_left_eq : splitChild? row27031Orientation.signs box27031_9_gram31_run0 0 0 4 7 (-138420428953119) false = box27031_9_gram31_left := by decide +kernel

private def box27031_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram31_run0 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box27031_9_gram31_right : Option (Grid 12) := box27031_9_gram31_rightRows.map Grid.ofRows
private theorem box27031_9_gram31_right_eq : splitChild? row27031Orientation.signs box27031_9_gram31_run0 0 0 4 7 (-138420428953119) true = box27031_9_gram31_right := by decide +kernel

private def box27031_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram31_left.bind (run row27031Orientation.signs 12 0x7130731071a4a174734173a0a470a42042a7a49771947140))).map Grid.toRows)
private def box27031_9_gram32_run0 : Option (Grid 12) := box27031_9_gram32_run0Rows.map Grid.ofRows
private theorem box27031_9_gram32_run0_eq : (box27031_9_gram31_left.bind (run row27031Orientation.signs 12 0x7130731071a4a174734173a0a470a42042a7a49771947140)) = box27031_9_gram32_run0 := by decide +kernel

private theorem box27031_9_gram32_run : box27031_9_gram31_left.bind (run row27031Orientation.signs 12 0x7130731071a4a174734173a0a470a42042a7a49771947140) = box27031_9_gram32_run0 :=
  box27031_9_gram32_run0_eq

def box27031_9_gram32 : Tree 12 := .close 12 0x7130731071a4a174734173a0a470a42042a7a49771947140
private theorem box27031_9_gram32_checked : box27031_9_gram32.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram32_run (by decide +kernel)

private def box27031_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram31_right.bind (run row27031Orientation.signs 7 0x7130731073a471a4a174a4707340))).map Grid.toRows)
private def box27031_9_gram33_run0 : Option (Grid 12) := box27031_9_gram33_run0Rows.map Grid.ofRows
private theorem box27031_9_gram33_run0_eq : (box27031_9_gram31_right.bind (run row27031Orientation.signs 7 0x7130731073a471a4a174a4707340)) = box27031_9_gram33_run0 := by decide +kernel

private theorem box27031_9_gram33_run : box27031_9_gram31_right.bind (run row27031Orientation.signs 7 0x7130731073a471a4a174a4707340) = box27031_9_gram33_run0 :=
  box27031_9_gram33_run0_eq

def box27031_9_gram33 : Tree 12 := .close 7 0x7130731073a471a4a174a4707340
private theorem box27031_9_gram33_checked : box27031_9_gram33.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram33_run (by decide +kernel)

def box27031_9_gram31 : Tree 12 := .split 3 0xa270a130a410 4 7 (-138420428953119) box27031_9_gram32 box27031_9_gram33
private theorem box27031_9_gram31_checked : box27031_9_gram31.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram31_run box27031_9_gram31_left_eq box27031_9_gram31_right_eq box27031_9_gram32_checked box27031_9_gram33_checked

def box27031_9_gram29 : Tree 12 := .split 0 0x0 0 10 (-136990246229560) box27031_9_gram30 box27031_9_gram31
private theorem box27031_9_gram29_checked : box27031_9_gram29.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram29_run box27031_9_gram29_left_eq box27031_9_gram29_right_eq box27031_9_gram30_checked box27031_9_gram31_checked

def box27031_9_gram15 : Tree 12 := .split 0 0x0 4 7 (-161441033371360) box27031_9_gram16 box27031_9_gram29
private theorem box27031_9_gram15_checked : box27031_9_gram15.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram15_run box27031_9_gram15_left_eq box27031_9_gram15_right_eq box27031_9_gram16_checked box27031_9_gram29_checked

private def box27031_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram14_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_9_gram34_run0 : Option (Grid 12) := box27031_9_gram34_run0Rows.map Grid.ofRows
private theorem box27031_9_gram34_run0_eq : (box27031_9_gram14_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_9_gram34_run0 := by decide +kernel

private theorem box27031_9_gram34_run : box27031_9_gram14_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_9_gram34_run0 :=
  box27031_9_gram34_run0_eq

private def box27031_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram34_run0 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box27031_9_gram34_left : Option (Grid 12) := box27031_9_gram34_leftRows.map Grid.ofRows
private theorem box27031_9_gram34_left_eq : splitChild? row27031Orientation.signs box27031_9_gram34_run0 0 0 4 7 (-161441033371360) false = box27031_9_gram34_left := by decide +kernel

private def box27031_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram34_run0 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box27031_9_gram34_right : Option (Grid 12) := box27031_9_gram34_rightRows.map Grid.ofRows
private theorem box27031_9_gram34_right_eq : splitChild? row27031Orientation.signs box27031_9_gram34_run0 0 0 4 7 (-161441033371360) true = box27031_9_gram34_right := by decide +kernel

private def box27031_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram34_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_9_gram35_run0 : Option (Grid 12) := box27031_9_gram35_run0Rows.map Grid.ofRows
private theorem box27031_9_gram35_run0_eq : (box27031_9_gram34_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_9_gram35_run0 := by decide +kernel

private theorem box27031_9_gram35_run : box27031_9_gram34_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_9_gram35_run0 :=
  box27031_9_gram35_run0_eq

private def box27031_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram35_run0 0 0 0 10 (-136990246229560) false).map Grid.toRows)
private def box27031_9_gram35_left : Option (Grid 12) := box27031_9_gram35_leftRows.map Grid.ofRows
private theorem box27031_9_gram35_left_eq : splitChild? row27031Orientation.signs box27031_9_gram35_run0 0 0 0 10 (-136990246229560) false = box27031_9_gram35_left := by decide +kernel

private def box27031_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram35_run0 0 0 0 10 (-136990246229560) true).map Grid.toRows)
private def box27031_9_gram35_right : Option (Grid 12) := box27031_9_gram35_rightRows.map Grid.ofRows
private theorem box27031_9_gram35_right_eq : splitChild? row27031Orientation.signs box27031_9_gram35_run0 0 0 0 10 (-136990246229560) true = box27031_9_gram35_right := by decide +kernel

private def box27031_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram35_left.bind (run row27031Orientation.signs 1 0xa310))).map Grid.toRows)
private def box27031_9_gram36_run0 : Option (Grid 12) := box27031_9_gram36_run0Rows.map Grid.ofRows
private theorem box27031_9_gram36_run0_eq : (box27031_9_gram35_left.bind (run row27031Orientation.signs 1 0xa310)) = box27031_9_gram36_run0 := by decide +kernel

private theorem box27031_9_gram36_run : box27031_9_gram35_left.bind (run row27031Orientation.signs 1 0xa310) = box27031_9_gram36_run0 :=
  box27031_9_gram36_run0_eq

private def box27031_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram36_run0 0 0 0 7 (92379220116636) false).map Grid.toRows)
private def box27031_9_gram36_left : Option (Grid 12) := box27031_9_gram36_leftRows.map Grid.ofRows
private theorem box27031_9_gram36_left_eq : splitChild? row27031Orientation.signs box27031_9_gram36_run0 0 0 0 7 (92379220116636) false = box27031_9_gram36_left := by decide +kernel

private def box27031_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram36_run0 0 0 0 7 (92379220116636) true).map Grid.toRows)
private def box27031_9_gram36_right : Option (Grid 12) := box27031_9_gram36_rightRows.map Grid.ofRows
private theorem box27031_9_gram36_right_eq : splitChild? row27031Orientation.signs box27031_9_gram36_run0 0 0 0 7 (92379220116636) true = box27031_9_gram36_right := by decide +kernel

private def box27031_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram36_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_9_gram37_run0 : Option (Grid 12) := box27031_9_gram37_run0Rows.map Grid.ofRows
private theorem box27031_9_gram37_run0_eq : (box27031_9_gram36_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_9_gram37_run0 := by decide +kernel

private theorem box27031_9_gram37_run : box27031_9_gram36_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_9_gram37_run0 :=
  box27031_9_gram37_run0_eq

private def box27031_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram37_run0 0 0 4 7 (-184461637789601) false).map Grid.toRows)
private def box27031_9_gram37_left : Option (Grid 12) := box27031_9_gram37_leftRows.map Grid.ofRows
private theorem box27031_9_gram37_left_eq : splitChild? row27031Orientation.signs box27031_9_gram37_run0 0 0 4 7 (-184461637789601) false = box27031_9_gram37_left := by decide +kernel

private def box27031_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram37_run0 0 0 4 7 (-184461637789601) true).map Grid.toRows)
private def box27031_9_gram37_right : Option (Grid 12) := box27031_9_gram37_rightRows.map Grid.ofRows
private theorem box27031_9_gram37_right_eq : splitChild? row27031Orientation.signs box27031_9_gram37_run0 0 0 4 7 (-184461637789601) true = box27031_9_gram37_right := by decide +kernel

private def box27031_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram37_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194))).map Grid.toRows)
private def box27031_9_gram38_run0 : Option (Grid 12) := box27031_9_gram38_run0Rows.map Grid.ofRows
private theorem box27031_9_gram38_run0_eq : (box27031_9_gram37_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194)) = box27031_9_gram38_run0 := by decide +kernel

private theorem box27031_9_gram38_run : box27031_9_gram37_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194) = box27031_9_gram38_run0 :=
  box27031_9_gram38_run0_eq

def box27031_9_gram38 : Tree 12 := .close 4 0xa174a470a4977194
private theorem box27031_9_gram38_checked : box27031_9_gram38.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram38_run (by decide +kernel)

private def box27031_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram37_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_9_gram39_run0 : Option (Grid 12) := box27031_9_gram39_run0Rows.map Grid.ofRows
private theorem box27031_9_gram39_run0_eq : (box27031_9_gram37_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_9_gram39_run0 := by decide +kernel

private theorem box27031_9_gram39_run : box27031_9_gram37_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_9_gram39_run0 :=
  box27031_9_gram39_run0_eq

def box27031_9_gram39 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_9_gram39_checked : box27031_9_gram39.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram39_run (by decide +kernel)

def box27031_9_gram37 : Tree 12 := .split 1 0xa130 4 7 (-184461637789601) box27031_9_gram38 box27031_9_gram39
private theorem box27031_9_gram37_checked : box27031_9_gram37.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram37_run box27031_9_gram37_left_eq box27031_9_gram37_right_eq box27031_9_gram38_checked box27031_9_gram39_checked

private def box27031_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram36_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270))).map Grid.toRows)
private def box27031_9_gram40_run0 : Option (Grid 12) := box27031_9_gram40_run0Rows.map Grid.ofRows
private theorem box27031_9_gram40_run0_eq : (box27031_9_gram36_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270)) = box27031_9_gram40_run0 := by decide +kernel

private theorem box27031_9_gram40_run : box27031_9_gram36_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270) = box27031_9_gram40_run0 :=
  box27031_9_gram40_run0_eq

private def box27031_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram40_run0 0 0 4 7 (-184461637789601) false).map Grid.toRows)
private def box27031_9_gram40_left : Option (Grid 12) := box27031_9_gram40_leftRows.map Grid.ofRows
private theorem box27031_9_gram40_left_eq : splitChild? row27031Orientation.signs box27031_9_gram40_run0 0 0 4 7 (-184461637789601) false = box27031_9_gram40_left := by decide +kernel

private def box27031_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram40_run0 0 0 4 7 (-184461637789601) true).map Grid.toRows)
private def box27031_9_gram40_right : Option (Grid 12) := box27031_9_gram40_rightRows.map Grid.ofRows
private theorem box27031_9_gram40_right_eq : splitChild? row27031Orientation.signs box27031_9_gram40_run0 0 0 4 7 (-184461637789601) true = box27031_9_gram40_right := by decide +kernel

private def box27031_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram40_left.bind (run row27031Orientation.signs 16 0x70949074907292a1903193109174907292a1a971907193417140719491747140))).map Grid.toRows)
private def box27031_9_gram41_run0 : Option (Grid 12) := box27031_9_gram41_run0Rows.map Grid.ofRows
private theorem box27031_9_gram41_run0_eq : (box27031_9_gram40_left.bind (run row27031Orientation.signs 16 0x70949074907292a1903193109174907292a1a971907193417140719491747140)) = box27031_9_gram41_run0 := by decide +kernel

private theorem box27031_9_gram41_run : box27031_9_gram40_left.bind (run row27031Orientation.signs 16 0x70949074907292a1903193109174907292a1a971907193417140719491747140) = box27031_9_gram41_run0 :=
  box27031_9_gram41_run0_eq

def box27031_9_gram41 : Tree 12 := .close 16 0x70949074907292a1903193109174907292a1a971907193417140719491747140
private theorem box27031_9_gram41_checked : box27031_9_gram41.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram41_run (by decide +kernel)

private def box27031_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram40_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a9719341904173a07340917473417140))).map Grid.toRows)
private def box27031_9_gram42_run0 : Option (Grid 12) := box27031_9_gram42_run0Rows.map Grid.ofRows
private theorem box27031_9_gram42_run0_eq : (box27031_9_gram40_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a9719341904173a07340917473417140)) = box27031_9_gram42_run0 := by decide +kernel

private theorem box27031_9_gram42_run : box27031_9_gram40_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a9719341904173a07340917473417140) = box27031_9_gram42_run0 :=
  box27031_9_gram42_run0_eq

def box27031_9_gram42 : Tree 12 := .close 12 0x90439372907292a1a9719341904173a07340917473417140
private theorem box27031_9_gram42_checked : box27031_9_gram42.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram42_run (by decide +kernel)

def box27031_9_gram40 : Tree 12 := .split 5 0x213032a0a130a320a270 4 7 (-184461637789601) box27031_9_gram41 box27031_9_gram42
private theorem box27031_9_gram40_checked : box27031_9_gram40.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram40_run box27031_9_gram40_left_eq box27031_9_gram40_right_eq box27031_9_gram41_checked box27031_9_gram42_checked

def box27031_9_gram36 : Tree 12 := .split 1 0xa310 0 7 (92379220116636) box27031_9_gram37 box27031_9_gram40
private theorem box27031_9_gram36_checked : box27031_9_gram36.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram36_run box27031_9_gram36_left_eq box27031_9_gram36_right_eq box27031_9_gram37_checked box27031_9_gram40_checked

private def box27031_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram35_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_9_gram43_run0 : Option (Grid 12) := box27031_9_gram43_run0Rows.map Grid.ofRows
private theorem box27031_9_gram43_run0_eq : (box27031_9_gram35_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_9_gram43_run0 := by decide +kernel

private theorem box27031_9_gram43_run : box27031_9_gram35_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_9_gram43_run0 :=
  box27031_9_gram43_run0_eq

private def box27031_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram43_run0 0 0 0 7 (92379220116636) false).map Grid.toRows)
private def box27031_9_gram43_left : Option (Grid 12) := box27031_9_gram43_leftRows.map Grid.ofRows
private theorem box27031_9_gram43_left_eq : splitChild? row27031Orientation.signs box27031_9_gram43_run0 0 0 0 7 (92379220116636) false = box27031_9_gram43_left := by decide +kernel

private def box27031_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram43_run0 0 0 0 7 (92379220116636) true).map Grid.toRows)
private def box27031_9_gram43_right : Option (Grid 12) := box27031_9_gram43_rightRows.map Grid.ofRows
private theorem box27031_9_gram43_right_eq : splitChild? row27031Orientation.signs box27031_9_gram43_run0 0 0 0 7 (92379220116636) true = box27031_9_gram43_right := by decide +kernel

private theorem box27031_9_gram44_run : box27031_9_gram43_left.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram43_left :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram43_left

private def box27031_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram43_left 0 0 4 7 (-184461637789601) false).map Grid.toRows)
private def box27031_9_gram44_left : Option (Grid 12) := box27031_9_gram44_leftRows.map Grid.ofRows
private theorem box27031_9_gram44_left_eq : splitChild? row27031Orientation.signs box27031_9_gram43_left 0 0 4 7 (-184461637789601) false = box27031_9_gram44_left := by decide +kernel

private def box27031_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram43_left 0 0 4 7 (-184461637789601) true).map Grid.toRows)
private def box27031_9_gram44_right : Option (Grid 12) := box27031_9_gram44_rightRows.map Grid.ofRows
private theorem box27031_9_gram44_right_eq : splitChild? row27031Orientation.signs box27031_9_gram43_left 0 0 4 7 (-184461637789601) true = box27031_9_gram44_right := by decide +kernel

private def box27031_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram44_left.bind (run row27031Orientation.signs 9 0x70949074904190a79174a971714071949174))).map Grid.toRows)
private def box27031_9_gram45_run0 : Option (Grid 12) := box27031_9_gram45_run0Rows.map Grid.ofRows
private theorem box27031_9_gram45_run0_eq : (box27031_9_gram44_left.bind (run row27031Orientation.signs 9 0x70949074904190a79174a971714071949174)) = box27031_9_gram45_run0 := by decide +kernel

private theorem box27031_9_gram45_run : box27031_9_gram44_left.bind (run row27031Orientation.signs 9 0x70949074904190a79174a971714071949174) = box27031_9_gram45_run0 :=
  box27031_9_gram45_run0_eq

def box27031_9_gram45 : Tree 12 := .close 9 0x70949074904190a79174a971714071949174
private theorem box27031_9_gram45_checked : box27031_9_gram45.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram45_run (by decide +kernel)

private def box27031_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram44_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_9_gram46_run0 : Option (Grid 12) := box27031_9_gram46_run0Rows.map Grid.ofRows
private theorem box27031_9_gram46_run0_eq : (box27031_9_gram44_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_9_gram46_run0 := by decide +kernel

private theorem box27031_9_gram46_run : box27031_9_gram44_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_9_gram46_run0 :=
  box27031_9_gram46_run0_eq

def box27031_9_gram46 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_9_gram46_checked : box27031_9_gram46.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram46_run (by decide +kernel)

def box27031_9_gram44 : Tree 12 := .split 0 0x0 4 7 (-184461637789601) box27031_9_gram45 box27031_9_gram46
private theorem box27031_9_gram44_checked : box27031_9_gram44.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram44_run box27031_9_gram44_left_eq box27031_9_gram44_right_eq box27031_9_gram45_checked box27031_9_gram46_checked

private def box27031_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram43_right.bind (run row27031Orientation.signs 4 0x2130a32032a0a270))).map Grid.toRows)
private def box27031_9_gram47_run0 : Option (Grid 12) := box27031_9_gram47_run0Rows.map Grid.ofRows
private theorem box27031_9_gram47_run0_eq : (box27031_9_gram43_right.bind (run row27031Orientation.signs 4 0x2130a32032a0a270)) = box27031_9_gram47_run0 := by decide +kernel

private theorem box27031_9_gram47_run : box27031_9_gram43_right.bind (run row27031Orientation.signs 4 0x2130a32032a0a270) = box27031_9_gram47_run0 :=
  box27031_9_gram47_run0_eq

private def box27031_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram47_run0 0 0 4 7 (-184461637789601) false).map Grid.toRows)
private def box27031_9_gram47_left : Option (Grid 12) := box27031_9_gram47_leftRows.map Grid.ofRows
private theorem box27031_9_gram47_left_eq : splitChild? row27031Orientation.signs box27031_9_gram47_run0 0 0 4 7 (-184461637789601) false = box27031_9_gram47_left := by decide +kernel

private def box27031_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram47_run0 0 0 4 7 (-184461637789601) true).map Grid.toRows)
private def box27031_9_gram47_right : Option (Grid 12) := box27031_9_gram47_rightRows.map Grid.ofRows
private theorem box27031_9_gram47_right_eq : splitChild? row27031Orientation.signs box27031_9_gram47_run0 0 0 4 7 (-184461637789601) true = box27031_9_gram47_right := by decide +kernel

private def box27031_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram47_left.bind (run row27031Orientation.signs 14 0x93109074907292a1a971934190412130917432a0a3407140a4977194))).map Grid.toRows)
private def box27031_9_gram48_run0 : Option (Grid 12) := box27031_9_gram48_run0Rows.map Grid.ofRows
private theorem box27031_9_gram48_run0_eq : (box27031_9_gram47_left.bind (run row27031Orientation.signs 14 0x93109074907292a1a971934190412130917432a0a3407140a4977194)) = box27031_9_gram48_run0 := by decide +kernel

private theorem box27031_9_gram48_run : box27031_9_gram47_left.bind (run row27031Orientation.signs 14 0x93109074907292a1a971934190412130917432a0a3407140a4977194) = box27031_9_gram48_run0 :=
  box27031_9_gram48_run0_eq

def box27031_9_gram48 : Tree 12 := .close 14 0x93109074907292a1a971934190412130917432a0a3407140a4977194
private theorem box27031_9_gram48_checked : box27031_9_gram48.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram48_run (by decide +kernel)

private def box27031_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram47_right.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719071934173a032a0a340a1309174a074a47173417140))).map Grid.toRows)
private def box27031_9_gram49_run0 : Option (Grid 12) := box27031_9_gram49_run0Rows.map Grid.ofRows
private theorem box27031_9_gram49_run0_eq : (box27031_9_gram47_right.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719071934173a032a0a340a1309174a074a47173417140)) = box27031_9_gram49_run0 := by decide +kernel

private theorem box27031_9_gram49_run : box27031_9_gram47_right.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719071934173a032a0a340a1309174a074a47173417140) = box27031_9_gram49_run0 :=
  box27031_9_gram49_run0_eq

def box27031_9_gram49 : Tree 12 := .close 16 0x90439372907292a1a9719071934173a032a0a340a1309174a074a47173417140
private theorem box27031_9_gram49_checked : box27031_9_gram49.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram49_run (by decide +kernel)

def box27031_9_gram47 : Tree 12 := .split 4 0x2130a32032a0a270 4 7 (-184461637789601) box27031_9_gram48 box27031_9_gram49
private theorem box27031_9_gram47_checked : box27031_9_gram47.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram47_run box27031_9_gram47_left_eq box27031_9_gram47_right_eq box27031_9_gram48_checked box27031_9_gram49_checked

def box27031_9_gram43 : Tree 12 := .split 1 0xa130 0 7 (92379220116636) box27031_9_gram44 box27031_9_gram47
private theorem box27031_9_gram43_checked : box27031_9_gram43.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram43_run box27031_9_gram43_left_eq box27031_9_gram43_right_eq box27031_9_gram44_checked box27031_9_gram47_checked

def box27031_9_gram35 : Tree 12 := .split 2 0xa4977194 0 10 (-136990246229560) box27031_9_gram36 box27031_9_gram43
private theorem box27031_9_gram35_checked : box27031_9_gram35.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram35_run box27031_9_gram35_left_eq box27031_9_gram35_right_eq box27031_9_gram36_checked box27031_9_gram43_checked

private theorem box27031_9_gram50_run : box27031_9_gram34_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram34_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram34_right

private def box27031_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram34_right 0 0 0 10 (-136990246229560) false).map Grid.toRows)
private def box27031_9_gram50_left : Option (Grid 12) := box27031_9_gram50_leftRows.map Grid.ofRows
private theorem box27031_9_gram50_left_eq : splitChild? row27031Orientation.signs box27031_9_gram34_right 0 0 0 10 (-136990246229560) false = box27031_9_gram50_left := by decide +kernel

private def box27031_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram34_right 0 0 0 10 (-136990246229560) true).map Grid.toRows)
private def box27031_9_gram50_right : Option (Grid 12) := box27031_9_gram50_rightRows.map Grid.ofRows
private theorem box27031_9_gram50_right_eq : splitChild? row27031Orientation.signs box27031_9_gram34_right 0 0 0 10 (-136990246229560) true = box27031_9_gram50_right := by decide +kernel

private def box27031_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram50_left.bind (run row27031Orientation.signs 20 0x4072704242313240213042a72143423132a0a2304230213042a7a34132a0a470a270a130a410a310))).map Grid.toRows)
private def box27031_9_gram51_run0 : Option (Grid 12) := box27031_9_gram51_run0Rows.map Grid.ofRows
private theorem box27031_9_gram51_run0_eq : (box27031_9_gram50_left.bind (run row27031Orientation.signs 20 0x4072704242313240213042a72143423132a0a2304230213042a7a34132a0a470a270a130a410a310)) = box27031_9_gram51_run0 := by decide +kernel

private theorem box27031_9_gram51_run : box27031_9_gram50_left.bind (run row27031Orientation.signs 20 0x4072704242313240213042a72143423132a0a2304230213042a7a34132a0a470a270a130a410a310) = box27031_9_gram51_run0 :=
  box27031_9_gram51_run0_eq

def box27031_9_gram51 : Tree 12 := .close 20 0x4072704242313240213042a72143423132a0a2304230213042a7a34132a0a470a270a130a410a310
private theorem box27031_9_gram51_checked : box27031_9_gram51.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram50_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram51_run (by decide +kernel)

private def box27031_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram50_right.bind (run row27031Orientation.signs 7 0x423032a0a270a430a130a410a310))).map Grid.toRows)
private def box27031_9_gram52_run0 : Option (Grid 12) := box27031_9_gram52_run0Rows.map Grid.ofRows
private theorem box27031_9_gram52_run0_eq : (box27031_9_gram50_right.bind (run row27031Orientation.signs 7 0x423032a0a270a430a130a410a310)) = box27031_9_gram52_run0 := by decide +kernel

private theorem box27031_9_gram52_run : box27031_9_gram50_right.bind (run row27031Orientation.signs 7 0x423032a0a270a430a130a410a310) = box27031_9_gram52_run0 :=
  box27031_9_gram52_run0_eq

private def box27031_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram52_run0 0 0 0 7 (92379220116636) false).map Grid.toRows)
private def box27031_9_gram52_left : Option (Grid 12) := box27031_9_gram52_leftRows.map Grid.ofRows
private theorem box27031_9_gram52_left_eq : splitChild? row27031Orientation.signs box27031_9_gram52_run0 0 0 0 7 (92379220116636) false = box27031_9_gram52_left := by decide +kernel

private def box27031_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram52_run0 0 0 0 7 (92379220116636) true).map Grid.toRows)
private def box27031_9_gram52_right : Option (Grid 12) := box27031_9_gram52_rightRows.map Grid.ofRows
private theorem box27031_9_gram52_right_eq : splitChild? row27031Orientation.signs box27031_9_gram52_run0 0 0 0 7 (92379220116636) true = box27031_9_gram52_right := by decide +kernel

private def box27031_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram52_left.bind (run row27031Orientation.signs 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270))).map Grid.toRows)
private def box27031_9_gram53_run0 : Option (Grid 12) := box27031_9_gram53_run0Rows.map Grid.ofRows
private theorem box27031_9_gram53_run0_eq : (box27031_9_gram52_left.bind (run row27031Orientation.signs 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270)) = box27031_9_gram53_run0 := by decide +kernel

private theorem box27031_9_gram53_run : box27031_9_gram52_left.bind (run row27031Orientation.signs 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270) = box27031_9_gram53_run0 :=
  box27031_9_gram53_run0_eq

def box27031_9_gram53 : Tree 12 := .close 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270
private theorem box27031_9_gram53_checked : box27031_9_gram53.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram53_run (by decide +kernel)

private def box27031_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram52_right.bind (run row27031Orientation.signs 3 0xa430a320a270))).map Grid.toRows)
private def box27031_9_gram54_run0 : Option (Grid 12) := box27031_9_gram54_run0Rows.map Grid.ofRows
private theorem box27031_9_gram54_run0_eq : (box27031_9_gram52_right.bind (run row27031Orientation.signs 3 0xa430a320a270)) = box27031_9_gram54_run0 := by decide +kernel

private theorem box27031_9_gram54_run : box27031_9_gram52_right.bind (run row27031Orientation.signs 3 0xa430a320a270) = box27031_9_gram54_run0 :=
  box27031_9_gram54_run0_eq

private def box27031_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram54_run0 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box27031_9_gram54_left : Option (Grid 12) := box27031_9_gram54_leftRows.map Grid.ofRows
private theorem box27031_9_gram54_left_eq : splitChild? row27031Orientation.signs box27031_9_gram54_run0 0 0 4 7 (-138420428953119) false = box27031_9_gram54_left := by decide +kernel

private def box27031_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram54_run0 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box27031_9_gram54_right : Option (Grid 12) := box27031_9_gram54_rightRows.map Grid.ofRows
private theorem box27031_9_gram54_right_eq : splitChild? row27031Orientation.signs box27031_9_gram54_run0 0 0 4 7 (-138420428953119) true = box27031_9_gram54_right := by decide +kernel

private def box27031_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram54_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_9_gram55_run0 : Option (Grid 12) := box27031_9_gram55_run0Rows.map Grid.ofRows
private theorem box27031_9_gram55_run0_eq : (box27031_9_gram54_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_9_gram55_run0 := by decide +kernel

private theorem box27031_9_gram55_run : box27031_9_gram54_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_9_gram55_run0 :=
  box27031_9_gram55_run0_eq

def box27031_9_gram55 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_9_gram55_checked : box27031_9_gram55.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram54_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram55_run (by decide +kernel)

private def box27031_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram54_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_9_gram56_run0 : Option (Grid 12) := box27031_9_gram56_run0Rows.map Grid.ofRows
private theorem box27031_9_gram56_run0_eq : (box27031_9_gram54_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_9_gram56_run0 := by decide +kernel

private theorem box27031_9_gram56_run : box27031_9_gram54_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_9_gram56_run0 :=
  box27031_9_gram56_run0_eq

def box27031_9_gram56 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_9_gram56_checked : box27031_9_gram56.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram56_run (by decide +kernel)

def box27031_9_gram54 : Tree 12 := .split 3 0xa430a320a270 4 7 (-138420428953119) box27031_9_gram55 box27031_9_gram56
private theorem box27031_9_gram54_checked : box27031_9_gram54.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram54_run box27031_9_gram54_left_eq box27031_9_gram54_right_eq box27031_9_gram55_checked box27031_9_gram56_checked

def box27031_9_gram52 : Tree 12 := .split 7 0x423032a0a270a430a130a410a310 0 7 (92379220116636) box27031_9_gram53 box27031_9_gram54
private theorem box27031_9_gram52_checked : box27031_9_gram52.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram52_run box27031_9_gram52_left_eq box27031_9_gram52_right_eq box27031_9_gram53_checked box27031_9_gram54_checked

def box27031_9_gram50 : Tree 12 := .split 0 0x0 0 10 (-136990246229560) box27031_9_gram51 box27031_9_gram52
private theorem box27031_9_gram50_checked : box27031_9_gram50.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram50_run box27031_9_gram50_left_eq box27031_9_gram50_right_eq box27031_9_gram51_checked box27031_9_gram52_checked

def box27031_9_gram34 : Tree 12 := .split 1 0x7320 4 7 (-161441033371360) box27031_9_gram35 box27031_9_gram50
private theorem box27031_9_gram34_checked : box27031_9_gram34.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram34_run box27031_9_gram34_left_eq box27031_9_gram34_right_eq box27031_9_gram35_checked box27031_9_gram50_checked

def box27031_9_gram14 : Tree 12 := .split 0 0x0 0 7 (69358615698395) box27031_9_gram15 box27031_9_gram34
private theorem box27031_9_gram14_checked : box27031_9_gram14.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram14_run box27031_9_gram14_left_eq box27031_9_gram14_right_eq box27031_9_gram15_checked box27031_9_gram34_checked

def box27031_9_gram4 : Tree 12 := .split 1 0x7194 0 10 (-160487578222320) box27031_9_gram5 box27031_9_gram14
private theorem box27031_9_gram4_checked : box27031_9_gram4.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram4_run box27031_9_gram4_left_eq box27031_9_gram4_right_eq box27031_9_gram5_checked box27031_9_gram14_checked

private theorem box27031_9_gram57_run : box27031_9_gram3_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram3_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram3_right

private def box27031_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram3_right 0 0 0 10 (-160487578222320) false).map Grid.toRows)
private def box27031_9_gram57_left : Option (Grid 12) := box27031_9_gram57_leftRows.map Grid.ofRows
private theorem box27031_9_gram57_left_eq : splitChild? row27031Orientation.signs box27031_9_gram3_right 0 0 0 10 (-160487578222320) false = box27031_9_gram57_left := by decide +kernel

private def box27031_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram3_right 0 0 0 10 (-160487578222320) true).map Grid.toRows)
private def box27031_9_gram57_right : Option (Grid 12) := box27031_9_gram57_rightRows.map Grid.ofRows
private theorem box27031_9_gram57_right_eq : splitChild? row27031Orientation.signs box27031_9_gram3_right 0 0 0 10 (-160487578222320) true = box27031_9_gram57_right := by decide +kernel

private def box27031_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram57_left.bind (run row27031Orientation.signs 26 0x314232414231325021505240214042302130321052a742a721a771a4a4717540a230541071a450a1a341a43171a0a130a320a410))).map Grid.toRows)
private def box27031_9_gram58_run0 : Option (Grid 12) := box27031_9_gram58_run0Rows.map Grid.ofRows
private theorem box27031_9_gram58_run0_eq : (box27031_9_gram57_left.bind (run row27031Orientation.signs 26 0x314232414231325021505240214042302130321052a742a721a771a4a4717540a230541071a450a1a341a43171a0a130a320a410)) = box27031_9_gram58_run0 := by decide +kernel

private theorem box27031_9_gram58_run : box27031_9_gram57_left.bind (run row27031Orientation.signs 26 0x314232414231325021505240214042302130321052a742a721a771a4a4717540a230541071a450a1a341a43171a0a130a320a410) = box27031_9_gram58_run0 :=
  box27031_9_gram58_run0_eq

def box27031_9_gram58 : Tree 12 := .close 26 0x314232414231325021505240214042302130321052a742a721a771a4a4717540a230541071a450a1a341a43171a0a130a320a410
private theorem box27031_9_gram58_checked : box27031_9_gram58.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram58_run (by decide +kernel)

private def box27031_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram57_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310))).map Grid.toRows)
private def box27031_9_gram59_run0 : Option (Grid 12) := box27031_9_gram59_run0Rows.map Grid.ofRows
private theorem box27031_9_gram59_run0_eq : (box27031_9_gram57_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310)) = box27031_9_gram59_run0 := by decide +kernel

private theorem box27031_9_gram59_run : box27031_9_gram57_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310) = box27031_9_gram59_run0 :=
  box27031_9_gram59_run0_eq

private def box27031_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram59_run0 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box27031_9_gram59_left : Option (Grid 12) := box27031_9_gram59_leftRows.map Grid.ofRows
private theorem box27031_9_gram59_left_eq : splitChild? row27031Orientation.signs box27031_9_gram59_run0 0 0 4 7 (-69358615698396) false = box27031_9_gram59_left := by decide +kernel

private def box27031_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram59_run0 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box27031_9_gram59_right : Option (Grid 12) := box27031_9_gram59_rightRows.map Grid.ofRows
private theorem box27031_9_gram59_right_eq : splitChild? row27031Orientation.signs box27031_9_gram59_run0 0 0 4 7 (-69358615698396) true = box27031_9_gram59_right := by decide +kernel

private theorem box27031_9_gram60_run : box27031_9_gram59_left.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram59_left :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram59_left

private def box27031_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram59_left 0 0 0 7 (69358615698395) false).map Grid.toRows)
private def box27031_9_gram60_left : Option (Grid 12) := box27031_9_gram60_leftRows.map Grid.ofRows
private theorem box27031_9_gram60_left_eq : splitChild? row27031Orientation.signs box27031_9_gram59_left 0 0 0 7 (69358615698395) false = box27031_9_gram60_left := by decide +kernel

private def box27031_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram59_left 0 0 0 7 (69358615698395) true).map Grid.toRows)
private def box27031_9_gram60_right : Option (Grid 12) := box27031_9_gram60_rightRows.map Grid.ofRows
private theorem box27031_9_gram60_right_eq : splitChild? row27031Orientation.signs box27031_9_gram59_left 0 0 0 7 (69358615698395) true = box27031_9_gram60_right := by decide +kernel

private def box27031_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram60_left.bind (run row27031Orientation.signs 7 0xa471714071307341a47071407120))).map Grid.toRows)
private def box27031_9_gram61_run0 : Option (Grid 12) := box27031_9_gram61_run0Rows.map Grid.ofRows
private theorem box27031_9_gram61_run0_eq : (box27031_9_gram60_left.bind (run row27031Orientation.signs 7 0xa471714071307341a47071407120)) = box27031_9_gram61_run0 := by decide +kernel

private theorem box27031_9_gram61_run : box27031_9_gram60_left.bind (run row27031Orientation.signs 7 0xa471714071307341a47071407120) = box27031_9_gram61_run0 :=
  box27031_9_gram61_run0_eq

def box27031_9_gram61 : Tree 12 := .close 7 0xa471714071307341a47071407120
private theorem box27031_9_gram61_checked : box27031_9_gram61.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram61_run (by decide +kernel)

private def box27031_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram60_right.bind (run row27031Orientation.signs 11 0x712021a7a1737143734073a0a340a470a27071407320))).map Grid.toRows)
private def box27031_9_gram62_run0 : Option (Grid 12) := box27031_9_gram62_run0Rows.map Grid.ofRows
private theorem box27031_9_gram62_run0_eq : (box27031_9_gram60_right.bind (run row27031Orientation.signs 11 0x712021a7a1737143734073a0a340a470a27071407320)) = box27031_9_gram62_run0 := by decide +kernel

private theorem box27031_9_gram62_run : box27031_9_gram60_right.bind (run row27031Orientation.signs 11 0x712021a7a1737143734073a0a340a470a27071407320) = box27031_9_gram62_run0 :=
  box27031_9_gram62_run0_eq

def box27031_9_gram62 : Tree 12 := .close 11 0x712021a7a1737143734073a0a340a470a27071407320
private theorem box27031_9_gram62_checked : box27031_9_gram62.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram62_run (by decide +kernel)

def box27031_9_gram60 : Tree 12 := .split 0 0x0 0 7 (69358615698395) box27031_9_gram61 box27031_9_gram62
private theorem box27031_9_gram60_checked : box27031_9_gram60.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram60_run box27031_9_gram60_left_eq box27031_9_gram60_right_eq box27031_9_gram61_checked box27031_9_gram62_checked

private def box27031_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram59_right.bind (run row27031Orientation.signs 12 0xa073704374a1a471734173a0a340714071307341a4707140))).map Grid.toRows)
private def box27031_9_gram63_run0 : Option (Grid 12) := box27031_9_gram63_run0Rows.map Grid.ofRows
private theorem box27031_9_gram63_run0_eq : (box27031_9_gram59_right.bind (run row27031Orientation.signs 12 0xa073704374a1a471734173a0a340714071307341a4707140)) = box27031_9_gram63_run0 := by decide +kernel

private theorem box27031_9_gram63_run : box27031_9_gram59_right.bind (run row27031Orientation.signs 12 0xa073704374a1a471734173a0a340714071307341a4707140) = box27031_9_gram63_run0 :=
  box27031_9_gram63_run0_eq

def box27031_9_gram63 : Tree 12 := .close 12 0xa073704374a1a471734173a0a340714071307341a4707140
private theorem box27031_9_gram63_checked : box27031_9_gram63.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram59_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram63_run (by decide +kernel)

def box27031_9_gram59 : Tree 12 := .split 4 0x73a0a130a410a310 4 7 (-69358615698396) box27031_9_gram60 box27031_9_gram63
private theorem box27031_9_gram59_checked : box27031_9_gram59.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram57_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram59_run box27031_9_gram59_left_eq box27031_9_gram59_right_eq box27031_9_gram60_checked box27031_9_gram63_checked

def box27031_9_gram57 : Tree 12 := .split 0 0x0 0 10 (-160487578222320) box27031_9_gram58 box27031_9_gram59
private theorem box27031_9_gram57_checked : box27031_9_gram57.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram57_run box27031_9_gram57_left_eq box27031_9_gram57_right_eq box27031_9_gram58_checked box27031_9_gram59_checked

def box27031_9_gram3 : Tree 12 := .split 1 0x7120 4 7 (-115399824534878) box27031_9_gram4 box27031_9_gram57
theorem box27031_9_gram3_checked : box27031_9_gram3.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram3_run box27031_9_gram3_left_eq box27031_9_gram3_right_eq box27031_9_gram4_checked box27031_9_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
