module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

/-! # Gram checks for row 27031 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_6_gram72_run0 : Option (Grid 12) := box27031_6_gram72_run0Rows.map Grid.ofRows
private theorem box27031_6_gram72_run0_eq : (box27031_6_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_6_gram72_run0 := by decide +kernel

private theorem box27031_6_gram72_run : box27031_6_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_6_gram72_run0 :=
  box27031_6_gram72_run0_eq

private def box27031_6_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram72_run0 0 0 4 7 (-113219021286511) false).map Grid.toRows)
private def box27031_6_gram72_left : Option (Grid 12) := box27031_6_gram72_leftRows.map Grid.ofRows
private theorem box27031_6_gram72_left_eq : splitChild? row27031Orientation.signs box27031_6_gram72_run0 0 0 4 7 (-113219021286511) false = box27031_6_gram72_left := by decide +kernel

private def box27031_6_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram72_run0 0 0 4 7 (-113219021286511) true).map Grid.toRows)
private def box27031_6_gram72_right : Option (Grid 12) := box27031_6_gram72_rightRows.map Grid.ofRows
private theorem box27031_6_gram72_right_eq : splitChild? row27031Orientation.signs box27031_6_gram72_run0 0 0 4 7 (-113219021286511) true = box27031_6_gram72_right := by decide +kernel

private def box27031_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram72_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_6_gram73_run0 : Option (Grid 12) := box27031_6_gram73_run0Rows.map Grid.ofRows
private theorem box27031_6_gram73_run0_eq : (box27031_6_gram72_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_6_gram73_run0 := by decide +kernel

private theorem box27031_6_gram73_run : box27031_6_gram72_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_6_gram73_run0 :=
  box27031_6_gram73_run0_eq

private def box27031_6_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram73_run0 0 0 0 10 (-159072697795019) false).map Grid.toRows)
private def box27031_6_gram73_left : Option (Grid 12) := box27031_6_gram73_leftRows.map Grid.ofRows
private theorem box27031_6_gram73_left_eq : splitChild? row27031Orientation.signs box27031_6_gram73_run0 0 0 0 10 (-159072697795019) false = box27031_6_gram73_left := by decide +kernel

private def box27031_6_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram73_run0 0 0 0 10 (-159072697795019) true).map Grid.toRows)
private def box27031_6_gram73_right : Option (Grid 12) := box27031_6_gram73_rightRows.map Grid.ofRows
private theorem box27031_6_gram73_right_eq : splitChild? row27031Orientation.signs box27031_6_gram73_run0 0 0 0 10 (-159072697795019) true = box27031_6_gram73_right := by decide +kernel

private def box27031_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram73_left.bind (run row27031Orientation.signs 5 0xa230a341a130a320a410))).map Grid.toRows)
private def box27031_6_gram74_run0 : Option (Grid 12) := box27031_6_gram74_run0Rows.map Grid.ofRows
private theorem box27031_6_gram74_run0_eq : (box27031_6_gram73_left.bind (run row27031Orientation.signs 5 0xa230a341a130a320a410)) = box27031_6_gram74_run0 := by decide +kernel

private theorem box27031_6_gram74_run : box27031_6_gram73_left.bind (run row27031Orientation.signs 5 0xa230a341a130a320a410) = box27031_6_gram74_run0 :=
  box27031_6_gram74_run0_eq

private def box27031_6_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram74_run0 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box27031_6_gram74_left : Option (Grid 12) := box27031_6_gram74_leftRows.map Grid.ofRows
private theorem box27031_6_gram74_left_eq : splitChild? row27031Orientation.signs box27031_6_gram74_run0 0 0 0 7 (159796477886776) false = box27031_6_gram74_left := by decide +kernel

private def box27031_6_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram74_run0 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box27031_6_gram74_right : Option (Grid 12) := box27031_6_gram74_rightRows.map Grid.ofRows
private theorem box27031_6_gram74_right_eq : splitChild? row27031Orientation.signs box27031_6_gram74_run0 0 0 0 7 (159796477886776) true = box27031_6_gram74_right := by decide +kernel

private def box27031_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram74_left.bind (run row27031Orientation.signs 19 0x4251213032505210213032505210213032505210213032505410521050a1a431a130a320a270))).map Grid.toRows)
private def box27031_6_gram75_run0 : Option (Grid 12) := box27031_6_gram75_run0Rows.map Grid.ofRows
private theorem box27031_6_gram75_run0_eq : (box27031_6_gram74_left.bind (run row27031Orientation.signs 19 0x4251213032505210213032505210213032505210213032505410521050a1a431a130a320a270)) = box27031_6_gram75_run0 := by decide +kernel

private theorem box27031_6_gram75_run : box27031_6_gram74_left.bind (run row27031Orientation.signs 19 0x4251213032505210213032505210213032505210213032505410521050a1a431a130a320a270) = box27031_6_gram75_run0 :=
  box27031_6_gram75_run0_eq

private def box27031_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram75_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram75_left : Option (Grid 12) := box27031_6_gram75_leftRows.map Grid.ofRows
private theorem box27031_6_gram75_left_eq : splitChild? row27031Orientation.signs box27031_6_gram75_run0 0 0 4 7 (-159796477886777) false = box27031_6_gram75_left := by decide +kernel

private def box27031_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram75_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram75_right : Option (Grid 12) := box27031_6_gram75_rightRows.map Grid.ofRows
private theorem box27031_6_gram75_right_eq : splitChild? row27031Orientation.signs box27031_6_gram75_run0 0 0 4 7 (-159796477886777) true = box27031_6_gram75_right := by decide +kernel

private def box27031_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram75_left.bind (run row27031Orientation.signs 3 0x917471947140))).map Grid.toRows)
private def box27031_6_gram76_run0 : Option (Grid 12) := box27031_6_gram76_run0Rows.map Grid.ofRows
private theorem box27031_6_gram76_run0_eq : (box27031_6_gram75_left.bind (run row27031Orientation.signs 3 0x917471947140)) = box27031_6_gram76_run0 := by decide +kernel

private theorem box27031_6_gram76_run : box27031_6_gram75_left.bind (run row27031Orientation.signs 3 0x917471947140) = box27031_6_gram76_run0 :=
  box27031_6_gram76_run0_eq

private def box27031_6_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram76_run0 0 0 0 10 (-182723316141031) false).map Grid.toRows)
private def box27031_6_gram76_left : Option (Grid 12) := box27031_6_gram76_leftRows.map Grid.ofRows
private theorem box27031_6_gram76_left_eq : splitChild? row27031Orientation.signs box27031_6_gram76_run0 0 0 0 10 (-182723316141031) false = box27031_6_gram76_left := by decide +kernel

private def box27031_6_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram76_run0 0 0 0 10 (-182723316141031) true).map Grid.toRows)
private def box27031_6_gram76_right : Option (Grid 12) := box27031_6_gram76_rightRows.map Grid.ofRows
private theorem box27031_6_gram76_right_eq : splitChild? row27031Orientation.signs box27031_6_gram76_run0 0 0 0 10 (-182723316141031) true = box27031_6_gram76_right := by decide +kernel

private def box27031_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram76_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_6_gram77_run0 : Option (Grid 12) := box27031_6_gram77_run0Rows.map Grid.ofRows
private theorem box27031_6_gram77_run0_eq : (box27031_6_gram76_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_6_gram77_run0 := by decide +kernel

private theorem box27031_6_gram77_run : box27031_6_gram76_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_6_gram77_run0 :=
  box27031_6_gram77_run0_eq

def box27031_6_gram77 : Tree 12 := .close 1 0xa210
private theorem box27031_6_gram77_checked : box27031_6_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram76_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram77_run (by decide +kernel)

private def box27031_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram76_right.bind (run row27031Orientation.signs 32 0x421042979243937292a1a97132402140213042104297214392a132402130421021433240429792a1423173a02150213091a450a1a971a43132a0a130a320a270a230a310))).map Grid.toRows)
private def box27031_6_gram78_run0 : Option (Grid 12) := box27031_6_gram78_run0Rows.map Grid.ofRows
private theorem box27031_6_gram78_run0_eq : (box27031_6_gram76_right.bind (run row27031Orientation.signs 32 0x421042979243937292a1a97132402140213042104297214392a132402130421021433240429792a1423173a02150213091a450a1a971a43132a0a130a320a270a230a310)) = box27031_6_gram78_run0 := by decide +kernel

private def box27031_6_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram78_run0.bind (run row27031Orientation.signs 2 0x42104297))).map Grid.toRows)
private def box27031_6_gram78_run32 : Option (Grid 12) := box27031_6_gram78_run32Rows.map Grid.ofRows
private theorem box27031_6_gram78_run32_eq : (box27031_6_gram78_run0.bind (run row27031Orientation.signs 2 0x42104297)) = box27031_6_gram78_run32 := by decide +kernel

private theorem box27031_6_gram78_run : box27031_6_gram76_right.bind (run row27031Orientation.signs 34 0x421042979243937292a1a97132402140213042104297214392a132402130421021433240429792a1423173a02150213091a450a1a971a43132a0a130a320a270a230a310) = box27031_6_gram78_run32 :=
  run_from_eq row27031Orientation.signs 32 2 0x421042979243937292a1a97132402140213042104297214392a132402130421021433240429792a1423173a02150213091a450a1a971a43132a0a130a320a270a230a310 box27031_6_gram78_run0_eq (box27031_6_gram78_run32_eq)

def box27031_6_gram78 : Tree 12 := .close 34 0x421042979243937292a1a97132402140213042104297214392a132402130421021433240429792a1423173a02150213091a450a1a971a43132a0a130a320a270a230a310
private theorem box27031_6_gram78_checked : box27031_6_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram76_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram78_run (by decide +kernel)

def box27031_6_gram76 : Tree 12 := .split 3 0x917471947140 0 10 (-182723316141031) box27031_6_gram77 box27031_6_gram78
private theorem box27031_6_gram76_checked : box27031_6_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram75_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram76_run box27031_6_gram76_left_eq box27031_6_gram76_right_eq box27031_6_gram77_checked box27031_6_gram78_checked

private def box27031_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram75_right.bind (run row27031Orientation.signs 10 0x21402130421021434231324042a7423132505210))).map Grid.toRows)
private def box27031_6_gram79_run0 : Option (Grid 12) := box27031_6_gram79_run0Rows.map Grid.ofRows
private theorem box27031_6_gram79_run0_eq : (box27031_6_gram75_right.bind (run row27031Orientation.signs 10 0x21402130421021434231324042a7423132505210)) = box27031_6_gram79_run0 := by decide +kernel

private theorem box27031_6_gram79_run : box27031_6_gram75_right.bind (run row27031Orientation.signs 10 0x21402130421021434231324042a7423132505210) = box27031_6_gram79_run0 :=
  box27031_6_gram79_run0_eq

def box27031_6_gram79 : Tree 12 := .close 10 0x21402130421021434231324042a7423132505210
private theorem box27031_6_gram79_checked : box27031_6_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram75_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram79_run (by decide +kernel)

def box27031_6_gram75 : Tree 12 := .split 19 0x4251213032505210213032505210213032505210213032505410521050a1a431a130a320a270 4 7 (-159796477886777) box27031_6_gram76 box27031_6_gram79
private theorem box27031_6_gram75_checked : box27031_6_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram74_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram75_run box27031_6_gram75_left_eq box27031_6_gram75_right_eq box27031_6_gram76_checked box27031_6_gram79_checked

private def box27031_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram74_right.bind (run row27031Orientation.signs 14 0xa271a23071302130a3207320321032a721a7a370a270734071307320))).map Grid.toRows)
private def box27031_6_gram80_run0 : Option (Grid 12) := box27031_6_gram80_run0Rows.map Grid.ofRows
private theorem box27031_6_gram80_run0_eq : (box27031_6_gram74_right.bind (run row27031Orientation.signs 14 0xa271a23071302130a3207320321032a721a7a370a270734071307320)) = box27031_6_gram80_run0 := by decide +kernel

private theorem box27031_6_gram80_run : box27031_6_gram74_right.bind (run row27031Orientation.signs 14 0xa271a23071302130a3207320321032a721a7a370a270734071307320) = box27031_6_gram80_run0 :=
  box27031_6_gram80_run0_eq

def box27031_6_gram80 : Tree 12 := .close 14 0xa271a23071302130a3207320321032a721a7a370a270734071307320
private theorem box27031_6_gram80_checked : box27031_6_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram74_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram80_run (by decide +kernel)

def box27031_6_gram74 : Tree 12 := .split 5 0xa230a341a130a320a410 0 7 (159796477886776) box27031_6_gram75 box27031_6_gram80
private theorem box27031_6_gram74_checked : box27031_6_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram73_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram74_run box27031_6_gram74_left_eq box27031_6_gram74_right_eq box27031_6_gram75_checked box27031_6_gram80_checked

private theorem box27031_6_gram81_run : box27031_6_gram73_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram73_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram73_right

private def box27031_6_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram73_right 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box27031_6_gram81_left : Option (Grid 12) := box27031_6_gram81_leftRows.map Grid.ofRows
private theorem box27031_6_gram81_left_eq : splitChild? row27031Orientation.signs box27031_6_gram73_right 0 0 0 7 (159796477886776) false = box27031_6_gram81_left := by decide +kernel

private def box27031_6_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram73_right 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box27031_6_gram81_right : Option (Grid 12) := box27031_6_gram81_rightRows.map Grid.ofRows
private theorem box27031_6_gram81_right_eq : splitChild? row27031Orientation.signs box27031_6_gram73_right 0 0 0 7 (159796477886776) true = box27031_6_gram81_right := by decide +kernel

private def box27031_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram81_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_6_gram82_run0 : Option (Grid 12) := box27031_6_gram82_run0Rows.map Grid.ofRows
private theorem box27031_6_gram82_run0_eq : (box27031_6_gram81_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_6_gram82_run0 := by decide +kernel

private theorem box27031_6_gram82_run : box27031_6_gram81_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_6_gram82_run0 :=
  box27031_6_gram82_run0_eq

private def box27031_6_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram82_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram82_left : Option (Grid 12) := box27031_6_gram82_leftRows.map Grid.ofRows
private theorem box27031_6_gram82_left_eq : splitChild? row27031Orientation.signs box27031_6_gram82_run0 0 0 4 7 (-159796477886777) false = box27031_6_gram82_left := by decide +kernel

private def box27031_6_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram82_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram82_right : Option (Grid 12) := box27031_6_gram82_rightRows.map Grid.ofRows
private theorem box27031_6_gram82_right_eq : splitChild? row27031Orientation.signs box27031_6_gram82_run0 0 0 4 7 (-159796477886777) true = box27031_6_gram82_right := by decide +kernel

private def box27031_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram82_left.bind (run row27031Orientation.signs 4 0x9174a49771947140))).map Grid.toRows)
private def box27031_6_gram83_run0 : Option (Grid 12) := box27031_6_gram83_run0Rows.map Grid.ofRows
private theorem box27031_6_gram83_run0_eq : (box27031_6_gram82_left.bind (run row27031Orientation.signs 4 0x9174a49771947140)) = box27031_6_gram83_run0 := by decide +kernel

private theorem box27031_6_gram83_run : box27031_6_gram82_left.bind (run row27031Orientation.signs 4 0x9174a49771947140) = box27031_6_gram83_run0 :=
  box27031_6_gram83_run0_eq

private def box27031_6_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram83_run0 0 0 0 10 (-135422079449007) false).map Grid.toRows)
private def box27031_6_gram83_left : Option (Grid 12) := box27031_6_gram83_leftRows.map Grid.ofRows
private theorem box27031_6_gram83_left_eq : splitChild? row27031Orientation.signs box27031_6_gram83_run0 0 0 0 10 (-135422079449007) false = box27031_6_gram83_left := by decide +kernel

private def box27031_6_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram83_run0 0 0 0 10 (-135422079449007) true).map Grid.toRows)
private def box27031_6_gram83_right : Option (Grid 12) := box27031_6_gram83_rightRows.map Grid.ofRows
private theorem box27031_6_gram83_right_eq : splitChild? row27031Orientation.signs box27031_6_gram83_run0 0 0 0 10 (-135422079449007) true = box27031_6_gram83_right := by decide +kernel

private def box27031_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram83_left.bind (run row27031Orientation.signs 8 0x4297213032a0a230a130a320a270a340))).map Grid.toRows)
private def box27031_6_gram84_run0 : Option (Grid 12) := box27031_6_gram84_run0Rows.map Grid.ofRows
private theorem box27031_6_gram84_run0_eq : (box27031_6_gram83_left.bind (run row27031Orientation.signs 8 0x4297213032a0a230a130a320a270a340)) = box27031_6_gram84_run0 := by decide +kernel

private theorem box27031_6_gram84_run : box27031_6_gram83_left.bind (run row27031Orientation.signs 8 0x4297213032a0a230a130a320a270a340) = box27031_6_gram84_run0 :=
  box27031_6_gram84_run0_eq

private def box27031_6_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram84_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram84_left : Option (Grid 12) := box27031_6_gram84_leftRows.map Grid.ofRows
private theorem box27031_6_gram84_left_eq : splitChild? row27031Orientation.signs box27031_6_gram84_run0 0 0 0 7 (136507749586643) false = box27031_6_gram84_left := by decide +kernel

private def box27031_6_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram84_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram84_right : Option (Grid 12) := box27031_6_gram84_rightRows.map Grid.ofRows
private theorem box27031_6_gram84_right_eq : splitChild? row27031Orientation.signs box27031_6_gram84_run0 0 0 0 7 (136507749586643) true = box27031_6_gram84_right := by decide +kernel

private def box27031_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram84_left.bind (run row27031Orientation.signs 22 0x21402130421032104297214392a1a9713240429791a492a1a9714231a430a1302130a32032a0a370a2707140))).map Grid.toRows)
private def box27031_6_gram85_run0 : Option (Grid 12) := box27031_6_gram85_run0Rows.map Grid.ofRows
private theorem box27031_6_gram85_run0_eq : (box27031_6_gram84_left.bind (run row27031Orientation.signs 22 0x21402130421032104297214392a1a9713240429791a492a1a9714231a430a1302130a32032a0a370a2707140)) = box27031_6_gram85_run0 := by decide +kernel

private theorem box27031_6_gram85_run : box27031_6_gram84_left.bind (run row27031Orientation.signs 22 0x21402130421032104297214392a1a9713240429791a492a1a9714231a430a1302130a32032a0a370a2707140) = box27031_6_gram85_run0 :=
  box27031_6_gram85_run0_eq

def box27031_6_gram85 : Tree 12 := .close 22 0x21402130421032104297214392a1a9713240429791a492a1a9714231a430a1302130a32032a0a370a2707140
private theorem box27031_6_gram85_checked : box27031_6_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram84_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram85_run (by decide +kernel)

private def box27031_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram84_right.bind (run row27031Orientation.signs 20 0x2140213042104297214392a1a9713240a1204297917492a1a971423132a021a0a370a27071407320))).map Grid.toRows)
private def box27031_6_gram86_run0 : Option (Grid 12) := box27031_6_gram86_run0Rows.map Grid.ofRows
private theorem box27031_6_gram86_run0_eq : (box27031_6_gram84_right.bind (run row27031Orientation.signs 20 0x2140213042104297214392a1a9713240a1204297917492a1a971423132a021a0a370a27071407320)) = box27031_6_gram86_run0 := by decide +kernel

private theorem box27031_6_gram86_run : box27031_6_gram84_right.bind (run row27031Orientation.signs 20 0x2140213042104297214392a1a9713240a1204297917492a1a971423132a021a0a370a27071407320) = box27031_6_gram86_run0 :=
  box27031_6_gram86_run0_eq

def box27031_6_gram86 : Tree 12 := .close 20 0x2140213042104297214392a1a9713240a1204297917492a1a971423132a021a0a370a27071407320
private theorem box27031_6_gram86_checked : box27031_6_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram84_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram86_run (by decide +kernel)

def box27031_6_gram84 : Tree 12 := .split 8 0x4297213032a0a230a130a320a270a340 0 7 (136507749586643) box27031_6_gram85 box27031_6_gram86
private theorem box27031_6_gram84_checked : box27031_6_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram83_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram84_run box27031_6_gram84_left_eq box27031_6_gram84_right_eq box27031_6_gram85_checked box27031_6_gram86_checked

private def box27031_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram83_right.bind (run row27031Orientation.signs 4 0x213032a0a130a340))).map Grid.toRows)
private def box27031_6_gram87_run0 : Option (Grid 12) := box27031_6_gram87_run0Rows.map Grid.ofRows
private theorem box27031_6_gram87_run0_eq : (box27031_6_gram83_right.bind (run row27031Orientation.signs 4 0x213032a0a130a340)) = box27031_6_gram87_run0 := by decide +kernel

private theorem box27031_6_gram87_run : box27031_6_gram83_right.bind (run row27031Orientation.signs 4 0x213032a0a130a340) = box27031_6_gram87_run0 :=
  box27031_6_gram87_run0_eq

private def box27031_6_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram87_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram87_left : Option (Grid 12) := box27031_6_gram87_leftRows.map Grid.ofRows
private theorem box27031_6_gram87_left_eq : splitChild? row27031Orientation.signs box27031_6_gram87_run0 0 0 0 7 (136507749586643) false = box27031_6_gram87_left := by decide +kernel

private def box27031_6_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram87_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram87_right : Option (Grid 12) := box27031_6_gram87_rightRows.map Grid.ofRows
private theorem box27031_6_gram87_right_eq : splitChild? row27031Orientation.signs box27031_6_gram87_run0 0 0 0 7 (136507749586643) true = box27031_6_gram87_right := by decide +kernel

private def box27031_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram87_left.bind (run row27031Orientation.signs 32 0x214042102143324042104297214392a1324021304231324021304297214392a14231324021302143423132404297214392a1423121303240214342314297214392a12130429792a1a97132a0a1302130a320917432a0a370a2707140))).map Grid.toRows)
private def box27031_6_gram88_run0 : Option (Grid 12) := box27031_6_gram88_run0Rows.map Grid.ofRows
private theorem box27031_6_gram88_run0_eq : (box27031_6_gram87_left.bind (run row27031Orientation.signs 32 0x214042102143324042104297214392a1324021304231324021304297214392a14231324021302143423132404297214392a1423121303240214342314297214392a12130429792a1a97132a0a1302130a320917432a0a370a2707140)) = box27031_6_gram88_run0 := by decide +kernel

private def box27031_6_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram88_run0.bind (run row27031Orientation.signs 14 0x214042102143324042104297214392a1324021304231324021304297))).map Grid.toRows)
private def box27031_6_gram88_run32 : Option (Grid 12) := box27031_6_gram88_run32Rows.map Grid.ofRows
private theorem box27031_6_gram88_run32_eq : (box27031_6_gram88_run0.bind (run row27031Orientation.signs 14 0x214042102143324042104297214392a1324021304231324021304297)) = box27031_6_gram88_run32 := by decide +kernel

private theorem box27031_6_gram88_run : box27031_6_gram87_left.bind (run row27031Orientation.signs 46 0x214042102143324042104297214392a1324021304231324021304297214392a14231324021302143423132404297214392a1423121303240214342314297214392a12130429792a1a97132a0a1302130a320917432a0a370a2707140) = box27031_6_gram88_run32 :=
  run_from_eq row27031Orientation.signs 32 14 0x214042102143324042104297214392a1324021304231324021304297214392a14231324021302143423132404297214392a1423121303240214342314297214392a12130429792a1a97132a0a1302130a320917432a0a370a2707140 box27031_6_gram88_run0_eq (box27031_6_gram88_run32_eq)

private def box27031_6_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram88_run32 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram88_left : Option (Grid 12) := box27031_6_gram88_leftRows.map Grid.ofRows
private theorem box27031_6_gram88_left_eq : splitChild? row27031Orientation.signs box27031_6_gram88_run32 0 0 4 7 (-183085206186910) false = box27031_6_gram88_left := by decide +kernel

private def box27031_6_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram88_run32 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram88_right : Option (Grid 12) := box27031_6_gram88_rightRows.map Grid.ofRows
private theorem box27031_6_gram88_right_eq : splitChild? row27031Orientation.signs box27031_6_gram88_run32 0 0 4 7 (-183085206186910) true = box27031_6_gram88_right := by decide +kernel

private def box27031_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram88_left.bind (run row27031Orientation.signs 7 0x3194937292a1a971734071203210))).map Grid.toRows)
private def box27031_6_gram89_run0 : Option (Grid 12) := box27031_6_gram89_run0Rows.map Grid.ofRows
private theorem box27031_6_gram89_run0_eq : (box27031_6_gram88_left.bind (run row27031Orientation.signs 7 0x3194937292a1a971734071203210)) = box27031_6_gram89_run0 := by decide +kernel

private theorem box27031_6_gram89_run : box27031_6_gram88_left.bind (run row27031Orientation.signs 7 0x3194937292a1a971734071203210) = box27031_6_gram89_run0 :=
  box27031_6_gram89_run0_eq

def box27031_6_gram89 : Tree 12 := .close 7 0x3194937292a1a971734071203210
private theorem box27031_6_gram89_checked : box27031_6_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram88_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram89_run (by decide +kernel)

private def box27031_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram88_right.bind (run row27031Orientation.signs 2 0x72404210))).map Grid.toRows)
private def box27031_6_gram90_run0 : Option (Grid 12) := box27031_6_gram90_run0Rows.map Grid.ofRows
private theorem box27031_6_gram90_run0_eq : (box27031_6_gram88_right.bind (run row27031Orientation.signs 2 0x72404210)) = box27031_6_gram90_run0 := by decide +kernel

private theorem box27031_6_gram90_run : box27031_6_gram88_right.bind (run row27031Orientation.signs 2 0x72404210) = box27031_6_gram90_run0 :=
  box27031_6_gram90_run0_eq

def box27031_6_gram90 : Tree 12 := .close 2 0x72404210
private theorem box27031_6_gram90_checked : box27031_6_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram88_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram90_run (by decide +kernel)

def box27031_6_gram88 : Tree 12 := .split 46 0x214042102143324042104297214392a1324021304231324021304297214392a14231324021302143423132404297214392a1423121303240214342314297214392a12130429792a1a97132a0a1302130a320917432a0a370a2707140 4 7 (-183085206186910) box27031_6_gram89 box27031_6_gram90
private theorem box27031_6_gram88_checked : box27031_6_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram87_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram88_run box27031_6_gram88_left_eq box27031_6_gram88_right_eq box27031_6_gram89_checked box27031_6_gram90_checked

private def box27031_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram87_right.bind (run row27031Orientation.signs 21 0x432121402130429792a4a971423132a0a430a1302130a3204297917492a1a97132a0a370a27071407320))).map Grid.toRows)
private def box27031_6_gram91_run0 : Option (Grid 12) := box27031_6_gram91_run0Rows.map Grid.ofRows
private theorem box27031_6_gram91_run0_eq : (box27031_6_gram87_right.bind (run row27031Orientation.signs 21 0x432121402130429792a4a971423132a0a430a1302130a3204297917492a1a97132a0a370a27071407320)) = box27031_6_gram91_run0 := by decide +kernel

private theorem box27031_6_gram91_run : box27031_6_gram87_right.bind (run row27031Orientation.signs 21 0x432121402130429792a4a971423132a0a430a1302130a3204297917492a1a97132a0a370a27071407320) = box27031_6_gram91_run0 :=
  box27031_6_gram91_run0_eq

def box27031_6_gram91 : Tree 12 := .close 21 0x432121402130429792a4a971423132a0a430a1302130a3204297917492a1a97132a0a370a27071407320
private theorem box27031_6_gram91_checked : box27031_6_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram87_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram91_run (by decide +kernel)

def box27031_6_gram87 : Tree 12 := .split 4 0x213032a0a130a340 0 7 (136507749586643) box27031_6_gram88 box27031_6_gram91
private theorem box27031_6_gram87_checked : box27031_6_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram83_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram87_run box27031_6_gram87_left_eq box27031_6_gram87_right_eq box27031_6_gram88_checked box27031_6_gram91_checked

def box27031_6_gram83 : Tree 12 := .split 4 0x9174a49771947140 0 10 (-135422079449007) box27031_6_gram84 box27031_6_gram87
private theorem box27031_6_gram83_checked : box27031_6_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram82_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram83_run box27031_6_gram83_left_eq box27031_6_gram83_right_eq box27031_6_gram84_checked box27031_6_gram87_checked

private theorem box27031_6_gram92_run : box27031_6_gram82_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram82_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram82_right

private def box27031_6_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram82_right 0 0 0 10 (-135422079449007) false).map Grid.toRows)
private def box27031_6_gram92_left : Option (Grid 12) := box27031_6_gram92_leftRows.map Grid.ofRows
private theorem box27031_6_gram92_left_eq : splitChild? row27031Orientation.signs box27031_6_gram82_right 0 0 0 10 (-135422079449007) false = box27031_6_gram92_left := by decide +kernel

private def box27031_6_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram82_right 0 0 0 10 (-135422079449007) true).map Grid.toRows)
private def box27031_6_gram92_right : Option (Grid 12) := box27031_6_gram92_rightRows.map Grid.ofRows
private theorem box27031_6_gram92_right_eq : splitChild? row27031Orientation.signs box27031_6_gram82_right 0 0 0 10 (-135422079449007) true = box27031_6_gram92_right := by decide +kernel

private def box27031_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram92_left.bind (run row27031Orientation.signs 5 0x73a0a130a320a410a310))).map Grid.toRows)
private def box27031_6_gram93_run0 : Option (Grid 12) := box27031_6_gram93_run0Rows.map Grid.ofRows
private theorem box27031_6_gram93_run0_eq : (box27031_6_gram92_left.bind (run row27031Orientation.signs 5 0x73a0a130a320a410a310)) = box27031_6_gram93_run0 := by decide +kernel

private theorem box27031_6_gram93_run : box27031_6_gram92_left.bind (run row27031Orientation.signs 5 0x73a0a130a320a410a310) = box27031_6_gram93_run0 :=
  box27031_6_gram93_run0_eq

private def box27031_6_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram93_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram93_left : Option (Grid 12) := box27031_6_gram93_leftRows.map Grid.ofRows
private theorem box27031_6_gram93_left_eq : splitChild? row27031Orientation.signs box27031_6_gram93_run0 0 0 0 7 (136507749586643) false = box27031_6_gram93_left := by decide +kernel

private def box27031_6_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram93_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram93_right : Option (Grid 12) := box27031_6_gram93_rightRows.map Grid.ofRows
private theorem box27031_6_gram93_right_eq : splitChild? row27031Orientation.signs box27031_6_gram93_run0 0 0 0 7 (136507749586643) true = box27031_6_gram93_right := by decide +kernel

private def box27031_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram93_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_6_gram94_run0 : Option (Grid 12) := box27031_6_gram94_run0Rows.map Grid.ofRows
private theorem box27031_6_gram94_run0_eq : (box27031_6_gram93_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_6_gram94_run0 := by decide +kernel

private theorem box27031_6_gram94_run : box27031_6_gram93_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_6_gram94_run0 :=
  box27031_6_gram94_run0_eq

def box27031_6_gram94 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_6_gram94_checked : box27031_6_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram93_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram94_run (by decide +kernel)

private def box27031_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram93_right.bind (run row27031Orientation.signs 14 0xa094a074907292a1a971a470a4309174a370a2707340714071307320))).map Grid.toRows)
private def box27031_6_gram95_run0 : Option (Grid 12) := box27031_6_gram95_run0Rows.map Grid.ofRows
private theorem box27031_6_gram95_run0_eq : (box27031_6_gram93_right.bind (run row27031Orientation.signs 14 0xa094a074907292a1a971a470a4309174a370a2707340714071307320)) = box27031_6_gram95_run0 := by decide +kernel

private theorem box27031_6_gram95_run : box27031_6_gram93_right.bind (run row27031Orientation.signs 14 0xa094a074907292a1a971a470a4309174a370a2707340714071307320) = box27031_6_gram95_run0 :=
  box27031_6_gram95_run0_eq

def box27031_6_gram95 : Tree 12 := .close 14 0xa094a074907292a1a971a470a4309174a370a2707340714071307320
private theorem box27031_6_gram95_checked : box27031_6_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram93_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram95_run (by decide +kernel)

def box27031_6_gram93 : Tree 12 := .split 5 0x73a0a130a320a410a310 0 7 (136507749586643) box27031_6_gram94 box27031_6_gram95
private theorem box27031_6_gram93_checked : box27031_6_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram92_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram93_run box27031_6_gram93_left_eq box27031_6_gram93_right_eq box27031_6_gram94_checked box27031_6_gram95_checked

private def box27031_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram92_right.bind (run row27031Orientation.signs 7 0x42314230213073a032a0a410a310))).map Grid.toRows)
private def box27031_6_gram96_run0 : Option (Grid 12) := box27031_6_gram96_run0Rows.map Grid.ofRows
private theorem box27031_6_gram96_run0_eq : (box27031_6_gram92_right.bind (run row27031Orientation.signs 7 0x42314230213073a032a0a410a310)) = box27031_6_gram96_run0 := by decide +kernel

private theorem box27031_6_gram96_run : box27031_6_gram92_right.bind (run row27031Orientation.signs 7 0x42314230213073a032a0a410a310) = box27031_6_gram96_run0 :=
  box27031_6_gram96_run0_eq

private def box27031_6_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram96_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram96_left : Option (Grid 12) := box27031_6_gram96_leftRows.map Grid.ofRows
private theorem box27031_6_gram96_left_eq : splitChild? row27031Orientation.signs box27031_6_gram96_run0 0 0 0 7 (136507749586643) false = box27031_6_gram96_left := by decide +kernel

private def box27031_6_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram96_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram96_right : Option (Grid 12) := box27031_6_gram96_rightRows.map Grid.ofRows
private theorem box27031_6_gram96_right_eq : splitChild? row27031Orientation.signs box27031_6_gram96_run0 0 0 0 7 (136507749586643) true = box27031_6_gram96_right := by decide +kernel

private def box27031_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram96_left.bind (run row27031Orientation.signs 16 0x7420429792a1a9717140a13071302130a320917473a032a0a270427071407130))).map Grid.toRows)
private def box27031_6_gram97_run0 : Option (Grid 12) := box27031_6_gram97_run0Rows.map Grid.ofRows
private theorem box27031_6_gram97_run0_eq : (box27031_6_gram96_left.bind (run row27031Orientation.signs 16 0x7420429792a1a9717140a13071302130a320917473a032a0a270427071407130)) = box27031_6_gram97_run0 := by decide +kernel

private theorem box27031_6_gram97_run : box27031_6_gram96_left.bind (run row27031Orientation.signs 16 0x7420429792a1a9717140a13071302130a320917473a032a0a270427071407130) = box27031_6_gram97_run0 :=
  box27031_6_gram97_run0_eq

def box27031_6_gram97 : Tree 12 := .close 16 0x7420429792a1a9717140a13071302130a320917473a032a0a270427071407130
private theorem box27031_6_gram97_checked : box27031_6_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram96_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram97_run (by decide +kernel)

private def box27031_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram96_right.bind (run row27031Orientation.signs 18 0x109790a49074907292a1a971a4707140a430a13071309174a370a2707340714071307320))).map Grid.toRows)
private def box27031_6_gram98_run0 : Option (Grid 12) := box27031_6_gram98_run0Rows.map Grid.ofRows
private theorem box27031_6_gram98_run0_eq : (box27031_6_gram96_right.bind (run row27031Orientation.signs 18 0x109790a49074907292a1a971a4707140a430a13071309174a370a2707340714071307320)) = box27031_6_gram98_run0 := by decide +kernel

private theorem box27031_6_gram98_run : box27031_6_gram96_right.bind (run row27031Orientation.signs 18 0x109790a49074907292a1a971a4707140a430a13071309174a370a2707340714071307320) = box27031_6_gram98_run0 :=
  box27031_6_gram98_run0_eq

def box27031_6_gram98 : Tree 12 := .close 18 0x109790a49074907292a1a971a4707140a430a13071309174a370a2707340714071307320
private theorem box27031_6_gram98_checked : box27031_6_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram96_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram98_run (by decide +kernel)

def box27031_6_gram96 : Tree 12 := .split 7 0x42314230213073a032a0a410a310 0 7 (136507749586643) box27031_6_gram97 box27031_6_gram98
private theorem box27031_6_gram96_checked : box27031_6_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram92_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram96_run box27031_6_gram96_left_eq box27031_6_gram96_right_eq box27031_6_gram97_checked box27031_6_gram98_checked

def box27031_6_gram92 : Tree 12 := .split 0 0x0 0 10 (-135422079449007) box27031_6_gram93 box27031_6_gram96
private theorem box27031_6_gram92_checked : box27031_6_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram82_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram92_run box27031_6_gram92_left_eq box27031_6_gram92_right_eq box27031_6_gram93_checked box27031_6_gram96_checked

def box27031_6_gram82 : Tree 12 := .split 1 0xa270 4 7 (-159796477886777) box27031_6_gram83 box27031_6_gram92
private theorem box27031_6_gram82_checked : box27031_6_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram81_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram82_run box27031_6_gram82_left_eq box27031_6_gram82_right_eq box27031_6_gram83_checked box27031_6_gram92_checked

private def box27031_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram81_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_6_gram99_run0 : Option (Grid 12) := box27031_6_gram99_run0Rows.map Grid.ofRows
private theorem box27031_6_gram99_run0_eq : (box27031_6_gram81_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_6_gram99_run0 := by decide +kernel

private theorem box27031_6_gram99_run : box27031_6_gram81_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_6_gram99_run0 :=
  box27031_6_gram99_run0_eq

private def box27031_6_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram99_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram99_left : Option (Grid 12) := box27031_6_gram99_leftRows.map Grid.ofRows
private theorem box27031_6_gram99_left_eq : splitChild? row27031Orientation.signs box27031_6_gram99_run0 0 0 4 7 (-159796477886777) false = box27031_6_gram99_left := by decide +kernel

private def box27031_6_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram99_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram99_right : Option (Grid 12) := box27031_6_gram99_rightRows.map Grid.ofRows
private theorem box27031_6_gram99_right_eq : splitChild? row27031Orientation.signs box27031_6_gram99_run0 0 0 4 7 (-159796477886777) true = box27031_6_gram99_right := by decide +kernel

private def box27031_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram99_left.bind (run row27031Orientation.signs 32 0x214021304210321042972197917492a1a97174314231a13071302130a320917470327431a27032707340713070323270734070323270734071947032427032707340))).map Grid.toRows)
private def box27031_6_gram100_run0 : Option (Grid 12) := box27031_6_gram100_run0Rows.map Grid.ofRows
private theorem box27031_6_gram100_run0_eq : (box27031_6_gram99_left.bind (run row27031Orientation.signs 32 0x214021304210321042972197917492a1a97174314231a13071302130a320917470327431a27032707340713070323270734070323270734071947032427032707340)) = box27031_6_gram100_run0 := by decide +kernel

private def box27031_6_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram100_run0.bind (run row27031Orientation.signs 1 0x2140))).map Grid.toRows)
private def box27031_6_gram100_run32 : Option (Grid 12) := box27031_6_gram100_run32Rows.map Grid.ofRows
private theorem box27031_6_gram100_run32_eq : (box27031_6_gram100_run0.bind (run row27031Orientation.signs 1 0x2140)) = box27031_6_gram100_run32 := by decide +kernel

private theorem box27031_6_gram100_run : box27031_6_gram99_left.bind (run row27031Orientation.signs 33 0x214021304210321042972197917492a1a97174314231a13071302130a320917470327431a27032707340713070323270734070323270734071947032427032707340) = box27031_6_gram100_run32 :=
  run_from_eq row27031Orientation.signs 32 1 0x214021304210321042972197917492a1a97174314231a13071302130a320917470327431a27032707340713070323270734070323270734071947032427032707340 box27031_6_gram100_run0_eq (box27031_6_gram100_run32_eq)

def box27031_6_gram100 : Tree 12 := .close 33 0x214021304210321042972197917492a1a97174314231a13071302130a320917470327431a27032707340713070323270734070323270734071947032427032707340
private theorem box27031_6_gram100_checked : box27031_6_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram99_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram100_run (by decide +kernel)

private def box27031_6_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram99_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_6_gram101_run0 : Option (Grid 12) := box27031_6_gram101_run0Rows.map Grid.ofRows
private theorem box27031_6_gram101_run0_eq : (box27031_6_gram99_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_6_gram101_run0 := by decide +kernel

private theorem box27031_6_gram101_run : box27031_6_gram99_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_6_gram101_run0 :=
  box27031_6_gram101_run0_eq

private def box27031_6_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram101_run0 0 0 0 10 (-135422079449007) false).map Grid.toRows)
private def box27031_6_gram101_left : Option (Grid 12) := box27031_6_gram101_leftRows.map Grid.ofRows
private theorem box27031_6_gram101_left_eq : splitChild? row27031Orientation.signs box27031_6_gram101_run0 0 0 0 10 (-135422079449007) false = box27031_6_gram101_left := by decide +kernel

private def box27031_6_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram101_run0 0 0 0 10 (-135422079449007) true).map Grid.toRows)
private def box27031_6_gram101_right : Option (Grid 12) := box27031_6_gram101_rightRows.map Grid.ofRows
private theorem box27031_6_gram101_right_eq : splitChild? row27031Orientation.signs box27031_6_gram101_run0 0 0 0 10 (-135422079449007) true = box27031_6_gram101_right := by decide +kernel

private def box27031_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram101_left.bind (run row27031Orientation.signs 25 0x31202140421021433240429792a1423121303240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310))).map Grid.toRows)
private def box27031_6_gram102_run0 : Option (Grid 12) := box27031_6_gram102_run0Rows.map Grid.ofRows
private theorem box27031_6_gram102_run0_eq : (box27031_6_gram101_left.bind (run row27031Orientation.signs 25 0x31202140421021433240429792a1423121303240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310)) = box27031_6_gram102_run0 := by decide +kernel

private theorem box27031_6_gram102_run : box27031_6_gram101_left.bind (run row27031Orientation.signs 25 0x31202140421021433240429792a1423121303240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310) = box27031_6_gram102_run0 :=
  box27031_6_gram102_run0_eq

def box27031_6_gram102 : Tree 12 := .close 25 0x31202140421021433240429792a1423121303240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310
private theorem box27031_6_gram102_checked : box27031_6_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram101_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram102_run (by decide +kernel)

private def box27031_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram101_right.bind (run row27031Orientation.signs 4 0x427332a0a270a310))).map Grid.toRows)
private def box27031_6_gram103_run0 : Option (Grid 12) := box27031_6_gram103_run0Rows.map Grid.ofRows
private theorem box27031_6_gram103_run0_eq : (box27031_6_gram101_right.bind (run row27031Orientation.signs 4 0x427332a0a270a310)) = box27031_6_gram103_run0 := by decide +kernel

private theorem box27031_6_gram103_run : box27031_6_gram101_right.bind (run row27031Orientation.signs 4 0x427332a0a270a310) = box27031_6_gram103_run0 :=
  box27031_6_gram103_run0_eq

private def box27031_6_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram103_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box27031_6_gram103_left : Option (Grid 12) := box27031_6_gram103_leftRows.map Grid.ofRows
private theorem box27031_6_gram103_left_eq : splitChild? row27031Orientation.signs box27031_6_gram103_run0 0 0 0 7 (183085206186909) false = box27031_6_gram103_left := by decide +kernel

private def box27031_6_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram103_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box27031_6_gram103_right : Option (Grid 12) := box27031_6_gram103_rightRows.map Grid.ofRows
private theorem box27031_6_gram103_right_eq : splitChild? row27031Orientation.signs box27031_6_gram103_run0 0 0 0 7 (183085206186909) true = box27031_6_gram103_right := by decide +kernel

private def box27031_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram103_left.bind (run row27031Orientation.signs 7 0x4231a130213032a021a0a370a270))).map Grid.toRows)
private def box27031_6_gram104_run0 : Option (Grid 12) := box27031_6_gram104_run0Rows.map Grid.ofRows
private theorem box27031_6_gram104_run0_eq : (box27031_6_gram103_left.bind (run row27031Orientation.signs 7 0x4231a130213032a021a0a370a270)) = box27031_6_gram104_run0 := by decide +kernel

private theorem box27031_6_gram104_run : box27031_6_gram103_left.bind (run row27031Orientation.signs 7 0x4231a130213032a021a0a370a270) = box27031_6_gram104_run0 :=
  box27031_6_gram104_run0_eq

private def box27031_6_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram104_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram104_left : Option (Grid 12) := box27031_6_gram104_leftRows.map Grid.ofRows
private theorem box27031_6_gram104_left_eq : splitChild? row27031Orientation.signs box27031_6_gram104_run0 0 0 4 7 (-136507749586644) false = box27031_6_gram104_left := by decide +kernel

private def box27031_6_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram104_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram104_right : Option (Grid 12) := box27031_6_gram104_rightRows.map Grid.ofRows
private theorem box27031_6_gram104_right_eq : splitChild? row27031Orientation.signs box27031_6_gram104_run0 0 0 4 7 (-136507749586644) true = box27031_6_gram104_right := by decide +kernel

private def box27031_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram104_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140))).map Grid.toRows)
private def box27031_6_gram105_run0 : Option (Grid 12) := box27031_6_gram105_run0Rows.map Grid.ofRows
private theorem box27031_6_gram105_run0_eq : (box27031_6_gram104_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140)) = box27031_6_gram105_run0 := by decide +kernel

private theorem box27031_6_gram105_run : box27031_6_gram104_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140) = box27031_6_gram105_run0 :=
  box27031_6_gram105_run0_eq

def box27031_6_gram105 : Tree 12 := .close 9 0x421042972197917492a1a971719491747140
private theorem box27031_6_gram105_checked : box27031_6_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram104_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram105_run (by decide +kernel)

private def box27031_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram104_right.bind (run row27031Orientation.signs 5 0x429792a1a97142707140))).map Grid.toRows)
private def box27031_6_gram106_run0 : Option (Grid 12) := box27031_6_gram106_run0Rows.map Grid.ofRows
private theorem box27031_6_gram106_run0_eq : (box27031_6_gram104_right.bind (run row27031Orientation.signs 5 0x429792a1a97142707140)) = box27031_6_gram106_run0 := by decide +kernel

private theorem box27031_6_gram106_run : box27031_6_gram104_right.bind (run row27031Orientation.signs 5 0x429792a1a97142707140) = box27031_6_gram106_run0 :=
  box27031_6_gram106_run0_eq

def box27031_6_gram106 : Tree 12 := .close 5 0x429792a1a97142707140
private theorem box27031_6_gram106_checked : box27031_6_gram106.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram104_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram106_run (by decide +kernel)

def box27031_6_gram104 : Tree 12 := .split 7 0x4231a130213032a021a0a370a270 4 7 (-136507749586644) box27031_6_gram105 box27031_6_gram106
private theorem box27031_6_gram104_checked : box27031_6_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram103_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram104_run box27031_6_gram104_left_eq box27031_6_gram104_right_eq box27031_6_gram105_checked box27031_6_gram106_checked

private def box27031_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram103_right.bind (run row27031Orientation.signs 15 0x43212140429792a1a9714231a1302130917432a021a0a370a27071307320))).map Grid.toRows)
private def box27031_6_gram107_run0 : Option (Grid 12) := box27031_6_gram107_run0Rows.map Grid.ofRows
private theorem box27031_6_gram107_run0_eq : (box27031_6_gram103_right.bind (run row27031Orientation.signs 15 0x43212140429792a1a9714231a1302130917432a021a0a370a27071307320)) = box27031_6_gram107_run0 := by decide +kernel

private theorem box27031_6_gram107_run : box27031_6_gram103_right.bind (run row27031Orientation.signs 15 0x43212140429792a1a9714231a1302130917432a021a0a370a27071307320) = box27031_6_gram107_run0 :=
  box27031_6_gram107_run0_eq

def box27031_6_gram107 : Tree 12 := .close 15 0x43212140429792a1a9714231a1302130917432a021a0a370a27071307320
private theorem box27031_6_gram107_checked : box27031_6_gram107.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram103_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram107_run (by decide +kernel)

def box27031_6_gram103 : Tree 12 := .split 4 0x427332a0a270a310 0 7 (183085206186909) box27031_6_gram104 box27031_6_gram107
private theorem box27031_6_gram103_checked : box27031_6_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram101_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram103_run box27031_6_gram103_left_eq box27031_6_gram103_right_eq box27031_6_gram104_checked box27031_6_gram107_checked

def box27031_6_gram101 : Tree 12 := .split 2 0x91747140 0 10 (-135422079449007) box27031_6_gram102 box27031_6_gram103
private theorem box27031_6_gram101_checked : box27031_6_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram99_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram101_run box27031_6_gram101_left_eq box27031_6_gram101_right_eq box27031_6_gram102_checked box27031_6_gram103_checked

def box27031_6_gram99 : Tree 12 := .split 1 0x7320 4 7 (-159796477886777) box27031_6_gram100 box27031_6_gram101
private theorem box27031_6_gram99_checked : box27031_6_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram81_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram99_run box27031_6_gram99_left_eq box27031_6_gram99_right_eq box27031_6_gram100_checked box27031_6_gram101_checked

def box27031_6_gram81 : Tree 12 := .split 0 0x0 0 7 (159796477886776) box27031_6_gram82 box27031_6_gram99
private theorem box27031_6_gram81_checked : box27031_6_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram73_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram81_run box27031_6_gram81_left_eq box27031_6_gram81_right_eq box27031_6_gram82_checked box27031_6_gram99_checked

def box27031_6_gram73 : Tree 12 := .split 1 0x7194 0 10 (-159072697795019) box27031_6_gram74 box27031_6_gram81
private theorem box27031_6_gram73_checked : box27031_6_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram72_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram73_run box27031_6_gram73_left_eq box27031_6_gram73_right_eq box27031_6_gram74_checked box27031_6_gram81_checked

private theorem box27031_6_gram108_run : box27031_6_gram72_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram72_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram72_right

private def box27031_6_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram72_right 0 0 0 10 (-159072697795019) false).map Grid.toRows)
private def box27031_6_gram108_left : Option (Grid 12) := box27031_6_gram108_leftRows.map Grid.ofRows
private theorem box27031_6_gram108_left_eq : splitChild? row27031Orientation.signs box27031_6_gram72_right 0 0 0 10 (-159072697795019) false = box27031_6_gram108_left := by decide +kernel

private def box27031_6_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram72_right 0 0 0 10 (-159072697795019) true).map Grid.toRows)
private def box27031_6_gram108_right : Option (Grid 12) := box27031_6_gram108_rightRows.map Grid.ofRows
private theorem box27031_6_gram108_right_eq : splitChild? row27031Orientation.signs box27031_6_gram72_right 0 0 0 10 (-159072697795019) true = box27031_6_gram108_right := by decide +kernel

private def box27031_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram108_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410))).map Grid.toRows)
private def box27031_6_gram109_run0 : Option (Grid 12) := box27031_6_gram109_run0Rows.map Grid.ofRows
private theorem box27031_6_gram109_run0_eq : (box27031_6_gram108_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410)) = box27031_6_gram109_run0 := by decide +kernel

private theorem box27031_6_gram109_run : box27031_6_gram108_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410) = box27031_6_gram109_run0 :=
  box27031_6_gram109_run0_eq

private def box27031_6_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram109_run0 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box27031_6_gram109_left : Option (Grid 12) := box27031_6_gram109_leftRows.map Grid.ofRows
private theorem box27031_6_gram109_left_eq : splitChild? row27031Orientation.signs box27031_6_gram109_run0 0 0 0 7 (159796477886776) false = box27031_6_gram109_left := by decide +kernel

private def box27031_6_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram109_run0 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box27031_6_gram109_right : Option (Grid 12) := box27031_6_gram109_rightRows.map Grid.ofRows
private theorem box27031_6_gram109_right_eq : splitChild? row27031Orientation.signs box27031_6_gram109_run0 0 0 0 7 (159796477886776) true = box27031_6_gram109_right := by decide +kernel

private def box27031_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram109_left.bind (run row27031Orientation.signs 24 0x71204270423142512130325052102130325052102130325052a773a07540a230541042a750a1a341a431a130a320a270))).map Grid.toRows)
private def box27031_6_gram110_run0 : Option (Grid 12) := box27031_6_gram110_run0Rows.map Grid.ofRows
private theorem box27031_6_gram110_run0_eq : (box27031_6_gram109_left.bind (run row27031Orientation.signs 24 0x71204270423142512130325052102130325052102130325052a773a07540a230541042a750a1a341a431a130a320a270)) = box27031_6_gram110_run0 := by decide +kernel

private theorem box27031_6_gram110_run : box27031_6_gram109_left.bind (run row27031Orientation.signs 24 0x71204270423142512130325052102130325052102130325052a773a07540a230541042a750a1a341a431a130a320a270) = box27031_6_gram110_run0 :=
  box27031_6_gram110_run0_eq

private def box27031_6_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram110_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27031_6_gram110_left : Option (Grid 12) := box27031_6_gram110_leftRows.map Grid.ofRows
private theorem box27031_6_gram110_left_eq : splitChild? row27031Orientation.signs box27031_6_gram110_run0 0 0 4 7 (-66641564686245) false = box27031_6_gram110_left := by decide +kernel

private def box27031_6_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram110_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27031_6_gram110_right : Option (Grid 12) := box27031_6_gram110_rightRows.map Grid.ofRows
private theorem box27031_6_gram110_right_eq : splitChild? row27031Orientation.signs box27031_6_gram110_run0 0 0 4 7 (-66641564686245) true = box27031_6_gram110_right := by decide +kernel

private def box27031_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram110_left.bind (run row27031Orientation.signs 2 0x70424270))).map Grid.toRows)
private def box27031_6_gram111_run0 : Option (Grid 12) := box27031_6_gram111_run0Rows.map Grid.ofRows
private theorem box27031_6_gram111_run0_eq : (box27031_6_gram110_left.bind (run row27031Orientation.signs 2 0x70424270)) = box27031_6_gram111_run0 := by decide +kernel

private theorem box27031_6_gram111_run : box27031_6_gram110_left.bind (run row27031Orientation.signs 2 0x70424270) = box27031_6_gram111_run0 :=
  box27031_6_gram111_run0_eq

def box27031_6_gram111 : Tree 12 := .close 2 0x70424270
private theorem box27031_6_gram111_checked : box27031_6_gram111.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram110_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram111_run (by decide +kernel)

private def box27031_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram110_right.bind (run row27031Orientation.signs 3 0x743171407420))).map Grid.toRows)
private def box27031_6_gram112_run0 : Option (Grid 12) := box27031_6_gram112_run0Rows.map Grid.ofRows
private theorem box27031_6_gram112_run0_eq : (box27031_6_gram110_right.bind (run row27031Orientation.signs 3 0x743171407420)) = box27031_6_gram112_run0 := by decide +kernel

private theorem box27031_6_gram112_run : box27031_6_gram110_right.bind (run row27031Orientation.signs 3 0x743171407420) = box27031_6_gram112_run0 :=
  box27031_6_gram112_run0_eq

def box27031_6_gram112 : Tree 12 := .close 3 0x743171407420
private theorem box27031_6_gram112_checked : box27031_6_gram112.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram110_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram112_run (by decide +kernel)

def box27031_6_gram110 : Tree 12 := .split 24 0x71204270423142512130325052102130325052102130325052a773a07540a230541042a750a1a341a431a130a320a270 4 7 (-66641564686245) box27031_6_gram111 box27031_6_gram112
private theorem box27031_6_gram110_checked : box27031_6_gram110.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram109_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram110_run box27031_6_gram110_left_eq box27031_6_gram110_right_eq box27031_6_gram111_checked box27031_6_gram112_checked

private def box27031_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram109_right.bind (run row27031Orientation.signs 14 0x2150523021305320521032a750a1a34173a032a0a130a320a2707320))).map Grid.toRows)
private def box27031_6_gram113_run0 : Option (Grid 12) := box27031_6_gram113_run0Rows.map Grid.ofRows
private theorem box27031_6_gram113_run0_eq : (box27031_6_gram109_right.bind (run row27031Orientation.signs 14 0x2150523021305320521032a750a1a34173a032a0a130a320a2707320)) = box27031_6_gram113_run0 := by decide +kernel

private theorem box27031_6_gram113_run : box27031_6_gram109_right.bind (run row27031Orientation.signs 14 0x2150523021305320521032a750a1a34173a032a0a130a320a2707320) = box27031_6_gram113_run0 :=
  box27031_6_gram113_run0_eq

def box27031_6_gram113 : Tree 12 := .close 14 0x2150523021305320521032a750a1a34173a032a0a130a320a2707320
private theorem box27031_6_gram113_checked : box27031_6_gram113.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram109_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram113_run (by decide +kernel)

def box27031_6_gram109 : Tree 12 := .split 4 0xa230a341a130a410 0 7 (159796477886776) box27031_6_gram110 box27031_6_gram113
private theorem box27031_6_gram109_checked : box27031_6_gram109.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram108_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram109_run box27031_6_gram109_left_eq box27031_6_gram109_right_eq box27031_6_gram110_checked box27031_6_gram113_checked

private def box27031_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram108_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_6_gram114_run0 : Option (Grid 12) := box27031_6_gram114_run0Rows.map Grid.ofRows
private theorem box27031_6_gram114_run0_eq : (box27031_6_gram108_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_6_gram114_run0 := by decide +kernel

private theorem box27031_6_gram114_run : box27031_6_gram108_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_6_gram114_run0 :=
  box27031_6_gram114_run0_eq

private def box27031_6_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram114_run0 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box27031_6_gram114_left : Option (Grid 12) := box27031_6_gram114_leftRows.map Grid.ofRows
private theorem box27031_6_gram114_left_eq : splitChild? row27031Orientation.signs box27031_6_gram114_run0 0 0 0 7 (159796477886776) false = box27031_6_gram114_left := by decide +kernel

private def box27031_6_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram114_run0 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box27031_6_gram114_right : Option (Grid 12) := box27031_6_gram114_rightRows.map Grid.ofRows
private theorem box27031_6_gram114_right_eq : splitChild? row27031Orientation.signs box27031_6_gram114_run0 0 0 0 7 (159796477886776) true = box27031_6_gram114_right := by decide +kernel

private def box27031_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram114_left.bind (run row27031Orientation.signs 3 0x423032a0a270))).map Grid.toRows)
private def box27031_6_gram115_run0 : Option (Grid 12) := box27031_6_gram115_run0Rows.map Grid.ofRows
private theorem box27031_6_gram115_run0_eq : (box27031_6_gram114_left.bind (run row27031Orientation.signs 3 0x423032a0a270)) = box27031_6_gram115_run0 := by decide +kernel

private theorem box27031_6_gram115_run : box27031_6_gram114_left.bind (run row27031Orientation.signs 3 0x423032a0a270) = box27031_6_gram115_run0 :=
  box27031_6_gram115_run0_eq

private def box27031_6_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram115_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27031_6_gram115_left : Option (Grid 12) := box27031_6_gram115_leftRows.map Grid.ofRows
private theorem box27031_6_gram115_left_eq : splitChild? row27031Orientation.signs box27031_6_gram115_run0 0 0 4 7 (-66641564686245) false = box27031_6_gram115_left := by decide +kernel

private def box27031_6_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram115_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27031_6_gram115_right : Option (Grid 12) := box27031_6_gram115_rightRows.map Grid.ofRows
private theorem box27031_6_gram115_right_eq : splitChild? row27031Orientation.signs box27031_6_gram115_run0 0 0 4 7 (-66641564686245) true = box27031_6_gram115_right := by decide +kernel

private theorem box27031_6_gram116_run : box27031_6_gram115_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram115_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram115_left

private def box27031_6_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram115_left 0 0 0 10 (-135422079449007) false).map Grid.toRows)
private def box27031_6_gram116_left : Option (Grid 12) := box27031_6_gram116_leftRows.map Grid.ofRows
private theorem box27031_6_gram116_left_eq : splitChild? row27031Orientation.signs box27031_6_gram115_left 0 0 0 10 (-135422079449007) false = box27031_6_gram116_left := by decide +kernel

private def box27031_6_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram115_left 0 0 0 10 (-135422079449007) true).map Grid.toRows)
private def box27031_6_gram116_right : Option (Grid 12) := box27031_6_gram116_rightRows.map Grid.ofRows
private theorem box27031_6_gram116_right_eq : splitChild? row27031Orientation.signs box27031_6_gram115_left 0 0 0 10 (-135422079449007) true = box27031_6_gram116_right := by decide +kernel

private def box27031_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram116_left.bind (run row27031Orientation.signs 20 0x74323241423173a032a0a3402140a2304230213042a7a34132a0a470a270a430a230a130a320a310))).map Grid.toRows)
private def box27031_6_gram117_run0 : Option (Grid 12) := box27031_6_gram117_run0Rows.map Grid.ofRows
private theorem box27031_6_gram117_run0_eq : (box27031_6_gram116_left.bind (run row27031Orientation.signs 20 0x74323241423173a032a0a3402140a2304230213042a7a34132a0a470a270a430a230a130a320a310)) = box27031_6_gram117_run0 := by decide +kernel

private theorem box27031_6_gram117_run : box27031_6_gram116_left.bind (run row27031Orientation.signs 20 0x74323241423173a032a0a3402140a2304230213042a7a34132a0a470a270a430a230a130a320a310) = box27031_6_gram117_run0 :=
  box27031_6_gram117_run0_eq

def box27031_6_gram117 : Tree 12 := .close 20 0x74323241423173a032a0a3402140a2304230213042a7a34132a0a470a270a430a230a130a320a310
private theorem box27031_6_gram117_checked : box27031_6_gram117.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram116_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram117_run (by decide +kernel)

private def box27031_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram116_right.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a270a410))).map Grid.toRows)
private def box27031_6_gram118_run0 : Option (Grid 12) := box27031_6_gram118_run0Rows.map Grid.ofRows
private theorem box27031_6_gram118_run0_eq : (box27031_6_gram116_right.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a270a410)) = box27031_6_gram118_run0 := by decide +kernel

private theorem box27031_6_gram118_run : box27031_6_gram116_right.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a270a410) = box27031_6_gram118_run0 :=
  box27031_6_gram118_run0_eq

def box27031_6_gram118 : Tree 12 := .close 9 0x704242314230213042a732a0a470a270a410
private theorem box27031_6_gram118_checked : box27031_6_gram118.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram116_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram118_run (by decide +kernel)

def box27031_6_gram116 : Tree 12 := .split 0 0x0 0 10 (-135422079449007) box27031_6_gram117 box27031_6_gram118
private theorem box27031_6_gram116_checked : box27031_6_gram116.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram115_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram116_run box27031_6_gram116_left_eq box27031_6_gram116_right_eq box27031_6_gram117_checked box27031_6_gram118_checked

private def box27031_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram115_right.bind (run row27031Orientation.signs 8 0x40323241423132a04270a34042a7a470))).map Grid.toRows)
private def box27031_6_gram119_run0 : Option (Grid 12) := box27031_6_gram119_run0Rows.map Grid.ofRows
private theorem box27031_6_gram119_run0_eq : (box27031_6_gram115_right.bind (run row27031Orientation.signs 8 0x40323241423132a04270a34042a7a470)) = box27031_6_gram119_run0 := by decide +kernel

private theorem box27031_6_gram119_run : box27031_6_gram115_right.bind (run row27031Orientation.signs 8 0x40323241423132a04270a34042a7a470) = box27031_6_gram119_run0 :=
  box27031_6_gram119_run0_eq

def box27031_6_gram119 : Tree 12 := .close 8 0x40323241423132a04270a34042a7a470
private theorem box27031_6_gram119_checked : box27031_6_gram119.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram115_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram119_run (by decide +kernel)

def box27031_6_gram115 : Tree 12 := .split 3 0x423032a0a270 4 7 (-66641564686245) box27031_6_gram116 box27031_6_gram119
private theorem box27031_6_gram115_checked : box27031_6_gram115.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram114_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram115_run box27031_6_gram115_left_eq box27031_6_gram115_right_eq box27031_6_gram116_checked box27031_6_gram119_checked

private def box27031_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram114_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320))).map Grid.toRows)
private def box27031_6_gram120_run0 : Option (Grid 12) := box27031_6_gram120_run0Rows.map Grid.ofRows
private theorem box27031_6_gram120_run0_eq : (box27031_6_gram114_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320)) = box27031_6_gram120_run0 := by decide +kernel

private theorem box27031_6_gram120_run : box27031_6_gram114_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320) = box27031_6_gram120_run0 :=
  box27031_6_gram120_run0_eq

private def box27031_6_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram120_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27031_6_gram120_left : Option (Grid 12) := box27031_6_gram120_leftRows.map Grid.ofRows
private theorem box27031_6_gram120_left_eq : splitChild? row27031Orientation.signs box27031_6_gram120_run0 0 0 4 7 (-66641564686245) false = box27031_6_gram120_left := by decide +kernel

private def box27031_6_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram120_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27031_6_gram120_right : Option (Grid 12) := box27031_6_gram120_rightRows.map Grid.ofRows
private theorem box27031_6_gram120_right_eq : splitChild? row27031Orientation.signs box27031_6_gram120_run0 0 0 4 7 (-66641564686245) true = box27031_6_gram120_right := by decide +kernel

private theorem box27031_6_gram121_run : box27031_6_gram120_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram120_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram120_left

private def box27031_6_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram120_left 0 0 0 10 (-135422079449007) false).map Grid.toRows)
private def box27031_6_gram121_left : Option (Grid 12) := box27031_6_gram121_leftRows.map Grid.ofRows
private theorem box27031_6_gram121_left_eq : splitChild? row27031Orientation.signs box27031_6_gram120_left 0 0 0 10 (-135422079449007) false = box27031_6_gram121_left := by decide +kernel

private def box27031_6_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram120_left 0 0 0 10 (-135422079449007) true).map Grid.toRows)
private def box27031_6_gram121_right : Option (Grid 12) := box27031_6_gram121_rightRows.map Grid.ofRows
private theorem box27031_6_gram121_right_eq : splitChild? row27031Orientation.signs box27031_6_gram120_left 0 0 0 10 (-135422079449007) true = box27031_6_gram121_right := by decide +kernel

private def box27031_6_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram121_left.bind (run row27031Orientation.signs 6 0x213073a032a0a320a410a310))).map Grid.toRows)
private def box27031_6_gram122_run0 : Option (Grid 12) := box27031_6_gram122_run0Rows.map Grid.ofRows
private theorem box27031_6_gram122_run0_eq : (box27031_6_gram121_left.bind (run row27031Orientation.signs 6 0x213073a032a0a320a410a310)) = box27031_6_gram122_run0 := by decide +kernel

private theorem box27031_6_gram122_run : box27031_6_gram121_left.bind (run row27031Orientation.signs 6 0x213073a032a0a320a410a310) = box27031_6_gram122_run0 :=
  box27031_6_gram122_run0_eq

private def box27031_6_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram122_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box27031_6_gram122_left : Option (Grid 12) := box27031_6_gram122_leftRows.map Grid.ofRows
private theorem box27031_6_gram122_left_eq : splitChild? row27031Orientation.signs box27031_6_gram122_run0 0 0 0 7 (183085206186909) false = box27031_6_gram122_left := by decide +kernel

private def box27031_6_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram122_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box27031_6_gram122_right : Option (Grid 12) := box27031_6_gram122_rightRows.map Grid.ofRows
private theorem box27031_6_gram122_right_eq : splitChild? row27031Orientation.signs box27031_6_gram122_run0 0 0 0 7 (183085206186909) true = box27031_6_gram122_right := by decide +kernel

private def box27031_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram122_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_6_gram123_run0 : Option (Grid 12) := box27031_6_gram123_run0Rows.map Grid.ofRows
private theorem box27031_6_gram123_run0_eq : (box27031_6_gram122_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_6_gram123_run0 := by decide +kernel

private theorem box27031_6_gram123_run : box27031_6_gram122_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_6_gram123_run0 :=
  box27031_6_gram123_run0_eq

def box27031_6_gram123 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_6_gram123_checked : box27031_6_gram123.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram122_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram123_run (by decide +kernel)

private def box27031_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram122_right.bind (run row27031Orientation.signs 13 0x4210429792a1a97142312130a1203210917421a0a27071307320))).map Grid.toRows)
private def box27031_6_gram124_run0 : Option (Grid 12) := box27031_6_gram124_run0Rows.map Grid.ofRows
private theorem box27031_6_gram124_run0_eq : (box27031_6_gram122_right.bind (run row27031Orientation.signs 13 0x4210429792a1a97142312130a1203210917421a0a27071307320)) = box27031_6_gram124_run0 := by decide +kernel

private theorem box27031_6_gram124_run : box27031_6_gram122_right.bind (run row27031Orientation.signs 13 0x4210429792a1a97142312130a1203210917421a0a27071307320) = box27031_6_gram124_run0 :=
  box27031_6_gram124_run0_eq

def box27031_6_gram124 : Tree 12 := .close 13 0x4210429792a1a97142312130a1203210917421a0a27071307320
private theorem box27031_6_gram124_checked : box27031_6_gram124.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram122_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram124_run (by decide +kernel)

def box27031_6_gram122 : Tree 12 := .split 6 0x213073a032a0a320a410a310 0 7 (183085206186909) box27031_6_gram123 box27031_6_gram124
private theorem box27031_6_gram122_checked : box27031_6_gram122.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram121_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram122_run box27031_6_gram122_left_eq box27031_6_gram122_right_eq box27031_6_gram123_checked box27031_6_gram124_checked

private def box27031_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram121_right.bind (run row27031Orientation.signs 7 0x42314230a13073a032a0a410a310))).map Grid.toRows)
private def box27031_6_gram125_run0 : Option (Grid 12) := box27031_6_gram125_run0Rows.map Grid.ofRows
private theorem box27031_6_gram125_run0_eq : (box27031_6_gram121_right.bind (run row27031Orientation.signs 7 0x42314230a13073a032a0a410a310)) = box27031_6_gram125_run0 := by decide +kernel

private theorem box27031_6_gram125_run : box27031_6_gram121_right.bind (run row27031Orientation.signs 7 0x42314230a13073a032a0a410a310) = box27031_6_gram125_run0 :=
  box27031_6_gram125_run0_eq

private def box27031_6_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram125_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box27031_6_gram125_left : Option (Grid 12) := box27031_6_gram125_leftRows.map Grid.ofRows
private theorem box27031_6_gram125_left_eq : splitChild? row27031Orientation.signs box27031_6_gram125_run0 0 0 0 7 (183085206186909) false = box27031_6_gram125_left := by decide +kernel

private def box27031_6_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram125_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box27031_6_gram125_right : Option (Grid 12) := box27031_6_gram125_rightRows.map Grid.ofRows
private theorem box27031_6_gram125_right_eq : splitChild? row27031Orientation.signs box27031_6_gram125_run0 0 0 0 7 (183085206186909) true = box27031_6_gram125_right := by decide +kernel

private def box27031_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram125_left.bind (run row27031Orientation.signs 17 0xa94292a1a97142a071a021a0a470a270a130a4109174a074a471a370734071407130))).map Grid.toRows)
private def box27031_6_gram126_run0 : Option (Grid 12) := box27031_6_gram126_run0Rows.map Grid.ofRows
private theorem box27031_6_gram126_run0_eq : (box27031_6_gram125_left.bind (run row27031Orientation.signs 17 0xa94292a1a97142a071a021a0a470a270a130a4109174a074a471a370734071407130)) = box27031_6_gram126_run0 := by decide +kernel

private theorem box27031_6_gram126_run : box27031_6_gram125_left.bind (run row27031Orientation.signs 17 0xa94292a1a97142a071a021a0a470a270a130a4109174a074a471a370734071407130) = box27031_6_gram126_run0 :=
  box27031_6_gram126_run0_eq

def box27031_6_gram126 : Tree 12 := .close 17 0xa94292a1a97142a071a021a0a470a270a130a4109174a074a471a370734071407130
private theorem box27031_6_gram126_checked : box27031_6_gram126.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram125_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram126_run (by decide +kernel)

private def box27031_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram125_right.bind (run row27031Orientation.signs 15 0x7420429792a1a9717140a130713021309174a370a2704270734071307320))).map Grid.toRows)
private def box27031_6_gram127_run0 : Option (Grid 12) := box27031_6_gram127_run0Rows.map Grid.ofRows
private theorem box27031_6_gram127_run0_eq : (box27031_6_gram125_right.bind (run row27031Orientation.signs 15 0x7420429792a1a9717140a130713021309174a370a2704270734071307320)) = box27031_6_gram127_run0 := by decide +kernel

private theorem box27031_6_gram127_run : box27031_6_gram125_right.bind (run row27031Orientation.signs 15 0x7420429792a1a9717140a130713021309174a370a2704270734071307320) = box27031_6_gram127_run0 :=
  box27031_6_gram127_run0_eq

def box27031_6_gram127 : Tree 12 := .close 15 0x7420429792a1a9717140a130713021309174a370a2704270734071307320
private theorem box27031_6_gram127_checked : box27031_6_gram127.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram125_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram127_run (by decide +kernel)

def box27031_6_gram125 : Tree 12 := .split 7 0x42314230a13073a032a0a410a310 0 7 (183085206186909) box27031_6_gram126 box27031_6_gram127
private theorem box27031_6_gram125_checked : box27031_6_gram125.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram121_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram125_run box27031_6_gram125_left_eq box27031_6_gram125_right_eq box27031_6_gram126_checked box27031_6_gram127_checked

def box27031_6_gram121 : Tree 12 := .split 0 0x0 0 10 (-135422079449007) box27031_6_gram122 box27031_6_gram125
private theorem box27031_6_gram121_checked : box27031_6_gram121.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram120_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram121_run box27031_6_gram121_left_eq box27031_6_gram121_right_eq box27031_6_gram122_checked box27031_6_gram125_checked

private def box27031_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram120_right.bind (run row27031Orientation.signs 10 0x3241423132a04270a34032402140742042a7a470))).map Grid.toRows)
private def box27031_6_gram128_run0 : Option (Grid 12) := box27031_6_gram128_run0Rows.map Grid.ofRows
private theorem box27031_6_gram128_run0_eq : (box27031_6_gram120_right.bind (run row27031Orientation.signs 10 0x3241423132a04270a34032402140742042a7a470)) = box27031_6_gram128_run0 := by decide +kernel

private theorem box27031_6_gram128_run : box27031_6_gram120_right.bind (run row27031Orientation.signs 10 0x3241423132a04270a34032402140742042a7a470) = box27031_6_gram128_run0 :=
  box27031_6_gram128_run0_eq

def box27031_6_gram128 : Tree 12 := .close 10 0x3241423132a04270a34032402140742042a7a470
private theorem box27031_6_gram128_checked : box27031_6_gram128.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram120_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram128_run (by decide +kernel)

def box27031_6_gram120 : Tree 12 := .split 4 0x423032a0a2707320 4 7 (-66641564686245) box27031_6_gram121 box27031_6_gram128
private theorem box27031_6_gram120_checked : box27031_6_gram120.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram114_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram120_run box27031_6_gram120_left_eq box27031_6_gram120_right_eq box27031_6_gram121_checked box27031_6_gram128_checked

def box27031_6_gram114 : Tree 12 := .split 1 0xa410 0 7 (159796477886776) box27031_6_gram115 box27031_6_gram120
private theorem box27031_6_gram114_checked : box27031_6_gram114.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram108_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram114_run box27031_6_gram114_left_eq box27031_6_gram114_right_eq box27031_6_gram115_checked box27031_6_gram120_checked

def box27031_6_gram108 : Tree 12 := .split 0 0x0 0 10 (-159072697795019) box27031_6_gram109 box27031_6_gram114
private theorem box27031_6_gram108_checked : box27031_6_gram108.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram72_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram108_run box27031_6_gram108_left_eq box27031_6_gram108_right_eq box27031_6_gram109_checked box27031_6_gram114_checked

def box27031_6_gram72 : Tree 12 := .split 1 0x7320 4 7 (-113219021286511) box27031_6_gram73 box27031_6_gram108
theorem box27031_6_gram72_checked : box27031_6_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram72_run box27031_6_gram72_left_eq box27031_6_gram72_right_eq box27031_6_gram73_checked box27031_6_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
