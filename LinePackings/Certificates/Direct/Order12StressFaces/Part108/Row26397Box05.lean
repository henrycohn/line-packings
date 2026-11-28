module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26397 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26397_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26397Pattern row26397Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box26397_5_start : Option (Grid 12) := box26397_5_startRows.map Grid.ofRows
private theorem box26397_5_start_eq : (some (angleStart row26397Pattern row26397Cuts (205635062673177, 206004498580110))) = box26397_5_start := by decide +kernel

private def box26397_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_start.bind (run row26397Orientation.signs 7 0x321095a3a04390435261b0616031))).map Grid.toRows)
private def box26397_5_gram0_run0 : Option (Grid 12) := box26397_5_gram0_run0Rows.map Grid.ofRows
private theorem box26397_5_gram0_run0_eq : (box26397_5_start.bind (run row26397Orientation.signs 7 0x321095a3a04390435261b0616031)) = box26397_5_gram0_run0 := by decide +kernel

private theorem box26397_5_gram0_run : box26397_5_start.bind (run row26397Orientation.signs 7 0x321095a3a04390435261b0616031) = box26397_5_gram0_run0 :=
  box26397_5_gram0_run0_eq

private def box26397_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram0_run0 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box26397_5_gram0_left : Option (Grid 12) := box26397_5_gram0_leftRows.map Grid.ofRows
private theorem box26397_5_gram0_left_eq : splitChild? row26397Orientation.signs box26397_5_gram0_run0 0 0 4 7 (-112494026408898) false = box26397_5_gram0_left := by decide +kernel

private def box26397_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram0_run0 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box26397_5_gram0_right : Option (Grid 12) := box26397_5_gram0_rightRows.map Grid.ofRows
private theorem box26397_5_gram0_right_eq : splitChild? row26397Orientation.signs box26397_5_gram0_run0 0 0 4 7 (-112494026408898) true = box26397_5_gram0_right := by decide +kernel

private def box26397_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram0_left.bind (run row26397Orientation.signs 1 0xa784))).map Grid.toRows)
private def box26397_5_gram1_run0 : Option (Grid 12) := box26397_5_gram1_run0Rows.map Grid.ofRows
private theorem box26397_5_gram1_run0_eq : (box26397_5_gram0_left.bind (run row26397Orientation.signs 1 0xa784)) = box26397_5_gram1_run0 := by decide +kernel

private theorem box26397_5_gram1_run : box26397_5_gram0_left.bind (run row26397Orientation.signs 1 0xa784) = box26397_5_gram1_run0 :=
  box26397_5_gram1_run0_eq

private def box26397_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram1_run0 0 0 2 4 (-108048903323528) false).map Grid.toRows)
private def box26397_5_gram1_left : Option (Grid 12) := box26397_5_gram1_leftRows.map Grid.ofRows
private theorem box26397_5_gram1_left_eq : splitChild? row26397Orientation.signs box26397_5_gram1_run0 0 0 2 4 (-108048903323528) false = box26397_5_gram1_left := by decide +kernel

private def box26397_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram1_run0 0 0 2 4 (-108048903323528) true).map Grid.toRows)
private def box26397_5_gram1_right : Option (Grid 12) := box26397_5_gram1_rightRows.map Grid.ofRows
private theorem box26397_5_gram1_right_eq : splitChild? row26397Orientation.signs box26397_5_gram1_run0 0 0 2 4 (-108048903323528) true = box26397_5_gram1_right := by decide +kernel

private def box26397_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram1_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_5_gram2_run0 : Option (Grid 12) := box26397_5_gram2_run0Rows.map Grid.ofRows
private theorem box26397_5_gram2_run0_eq : (box26397_5_gram1_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_5_gram2_run0 := by decide +kernel

private theorem box26397_5_gram2_run : box26397_5_gram1_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_5_gram2_run0 :=
  box26397_5_gram2_run0_eq

private def box26397_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram2_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box26397_5_gram2_left : Option (Grid 12) := box26397_5_gram2_leftRows.map Grid.ofRows
private theorem box26397_5_gram2_left_eq : splitChild? row26397Orientation.signs box26397_5_gram2_run0 0 0 4 7 (-159249262494504) false = box26397_5_gram2_left := by decide +kernel

private def box26397_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram2_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box26397_5_gram2_right : Option (Grid 12) := box26397_5_gram2_rightRows.map Grid.ofRows
private theorem box26397_5_gram2_right_eq : splitChild? row26397Orientation.signs box26397_5_gram2_run0 0 0 4 7 (-159249262494504) true = box26397_5_gram2_right := by decide +kernel

private def box26397_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_5_gram3_run0 : Option (Grid 12) := box26397_5_gram3_run0Rows.map Grid.ofRows
private theorem box26397_5_gram3_run0_eq : (box26397_5_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_5_gram3_run0 := by decide +kernel

private theorem box26397_5_gram3_run : box26397_5_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_5_gram3_run0 :=
  box26397_5_gram3_run0_eq

def box26397_5_gram3 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_5_gram3_checked : box26397_5_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram3_run (by decide +kernel)

private theorem box26397_5_gram4_run : box26397_5_gram2_right.bind (run row26397Orientation.signs 0 0x0) = box26397_5_gram2_right :=
  run_from_zero row26397Orientation.signs 0 box26397_5_gram2_right

private def box26397_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram2_right 0 0 2 4 (-145818903172756) false).map Grid.toRows)
private def box26397_5_gram4_left : Option (Grid 12) := box26397_5_gram4_leftRows.map Grid.ofRows
private theorem box26397_5_gram4_left_eq : splitChild? row26397Orientation.signs box26397_5_gram2_right 0 0 2 4 (-145818903172756) false = box26397_5_gram4_left := by decide +kernel

private def box26397_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram2_right 0 0 2 4 (-145818903172756) true).map Grid.toRows)
private def box26397_5_gram4_right : Option (Grid 12) := box26397_5_gram4_rightRows.map Grid.ofRows
private theorem box26397_5_gram4_right_eq : splitChild? row26397Orientation.signs box26397_5_gram2_right 0 0 2 4 (-145818903172756) true = box26397_5_gram4_right := by decide +kernel

private def box26397_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_5_gram5_run0 : Option (Grid 12) := box26397_5_gram5_run0Rows.map Grid.ofRows
private theorem box26397_5_gram5_run0_eq : (box26397_5_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_5_gram5_run0 := by decide +kernel

private theorem box26397_5_gram5_run : box26397_5_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_5_gram5_run0 :=
  box26397_5_gram5_run0_eq

def box26397_5_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_5_gram5_checked : box26397_5_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram5_run (by decide +kernel)

private def box26397_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram4_right.bind (run row26397Orientation.signs 9 0x543252939132634063949674927484727642))).map Grid.toRows)
private def box26397_5_gram6_run0 : Option (Grid 12) := box26397_5_gram6_run0Rows.map Grid.ofRows
private theorem box26397_5_gram6_run0_eq : (box26397_5_gram4_right.bind (run row26397Orientation.signs 9 0x543252939132634063949674927484727642)) = box26397_5_gram6_run0 := by decide +kernel

private theorem box26397_5_gram6_run : box26397_5_gram4_right.bind (run row26397Orientation.signs 9 0x543252939132634063949674927484727642) = box26397_5_gram6_run0 :=
  box26397_5_gram6_run0_eq

private def box26397_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram6_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box26397_5_gram6_left : Option (Grid 12) := box26397_5_gram6_leftRows.map Grid.ofRows
private theorem box26397_5_gram6_left_eq : splitChild? row26397Orientation.signs box26397_5_gram6_run0 0 0 4 7 (-135871644451701) false = box26397_5_gram6_left := by decide +kernel

private def box26397_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram6_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box26397_5_gram6_right : Option (Grid 12) := box26397_5_gram6_rightRows.map Grid.ofRows
private theorem box26397_5_gram6_right_eq : splitChild? row26397Orientation.signs box26397_5_gram6_run0 0 0 4 7 (-135871644451701) true = box26397_5_gram6_right := by decide +kernel

private def box26397_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram6_left.bind (run row26397Orientation.signs 32 0x21b5b26452939273b462b261b2513290b4a873a8a497ba858475b175719485747364a7937593529392539042953275329132634073a9759432946094a78475849674927473647642))).map Grid.toRows)
private def box26397_5_gram7_run0 : Option (Grid 12) := box26397_5_gram7_run0Rows.map Grid.ofRows
private theorem box26397_5_gram7_run0_eq : (box26397_5_gram6_left.bind (run row26397Orientation.signs 32 0x21b5b26452939273b462b261b2513290b4a873a8a497ba858475b175719485747364a7937593529392539042953275329132634073a9759432946094a78475849674927473647642)) = box26397_5_gram7_run0 := by decide +kernel

private def box26397_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram7_run0.bind (run row26397Orientation.signs 4 0x21b5b26452939273))).map Grid.toRows)
private def box26397_5_gram7_run32 : Option (Grid 12) := box26397_5_gram7_run32Rows.map Grid.ofRows
private theorem box26397_5_gram7_run32_eq : (box26397_5_gram7_run0.bind (run row26397Orientation.signs 4 0x21b5b26452939273)) = box26397_5_gram7_run32 := by decide +kernel

private theorem box26397_5_gram7_run : box26397_5_gram6_left.bind (run row26397Orientation.signs 36 0x21b5b26452939273b462b261b2513290b4a873a8a497ba858475b175719485747364a7937593529392539042953275329132634073a9759432946094a78475849674927473647642) = box26397_5_gram7_run32 :=
  run_from_eq row26397Orientation.signs 32 4 0x21b5b26452939273b462b261b2513290b4a873a8a497ba858475b175719485747364a7937593529392539042953275329132634073a9759432946094a78475849674927473647642 box26397_5_gram7_run0_eq (box26397_5_gram7_run32_eq)

def box26397_5_gram7 : Tree 12 := .close 36 0x21b5b26452939273b462b261b2513290b4a873a8a497ba858475b175719485747364a7937593529392539042953275329132634073a9759432946094a78475849674927473647642
private theorem box26397_5_gram7_checked : box26397_5_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram7_run (by decide +kernel)

private def box26397_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram6_right.bind (run row26397Orientation.signs 20 0xb1657594736463405410753254327094758452935093609290428471719496749274736471647642))).map Grid.toRows)
private def box26397_5_gram8_run0 : Option (Grid 12) := box26397_5_gram8_run0Rows.map Grid.ofRows
private theorem box26397_5_gram8_run0_eq : (box26397_5_gram6_right.bind (run row26397Orientation.signs 20 0xb1657594736463405410753254327094758452935093609290428471719496749274736471647642)) = box26397_5_gram8_run0 := by decide +kernel

private theorem box26397_5_gram8_run : box26397_5_gram6_right.bind (run row26397Orientation.signs 20 0xb1657594736463405410753254327094758452935093609290428471719496749274736471647642) = box26397_5_gram8_run0 :=
  box26397_5_gram8_run0_eq

private def box26397_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram8_run0 0 0 2 4 (-126933903248142) false).map Grid.toRows)
private def box26397_5_gram8_left : Option (Grid 12) := box26397_5_gram8_leftRows.map Grid.ofRows
private theorem box26397_5_gram8_left_eq : splitChild? row26397Orientation.signs box26397_5_gram8_run0 0 0 2 4 (-126933903248142) false = box26397_5_gram8_left := by decide +kernel

private def box26397_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram8_run0 0 0 2 4 (-126933903248142) true).map Grid.toRows)
private def box26397_5_gram8_right : Option (Grid 12) := box26397_5_gram8_rightRows.map Grid.ofRows
private theorem box26397_5_gram8_right_eq : splitChild? row26397Orientation.signs box26397_5_gram8_run0 0 0 2 4 (-126933903248142) true = box26397_5_gram8_right := by decide +kernel

private def box26397_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram8_left.bind (run row26397Orientation.signs 22 0xb962b261b951b25195409140b176b17571942194967492745293764290427532543291327132924032402140))).map Grid.toRows)
private def box26397_5_gram9_run0 : Option (Grid 12) := box26397_5_gram9_run0Rows.map Grid.ofRows
private theorem box26397_5_gram9_run0_eq : (box26397_5_gram8_left.bind (run row26397Orientation.signs 22 0xb962b261b951b25195409140b176b17571942194967492745293764290427532543291327132924032402140)) = box26397_5_gram9_run0 := by decide +kernel

private theorem box26397_5_gram9_run : box26397_5_gram8_left.bind (run row26397Orientation.signs 22 0xb962b261b951b25195409140b176b17571942194967492745293764290427532543291327132924032402140) = box26397_5_gram9_run0 :=
  box26397_5_gram9_run0_eq

def box26397_5_gram9 : Tree 12 := .close 22 0xb962b261b951b25195409140b176b17571942194967492745293764290427532543291327132924032402140
private theorem box26397_5_gram9_checked : box26397_5_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram9_run (by decide +kernel)

private def box26397_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram8_right.bind (run row26397Orientation.signs 32 0x21b5b2645293b4629532b261b2513240614021403210b497b9a5b175719421945293ba73b9639253b96260429532753291327132b251716096406340b3753294967492747364607276427042))).map Grid.toRows)
private def box26397_5_gram10_run0 : Option (Grid 12) := box26397_5_gram10_run0Rows.map Grid.ofRows
private theorem box26397_5_gram10_run0_eq : (box26397_5_gram8_right.bind (run row26397Orientation.signs 32 0x21b5b2645293b4629532b261b2513240614021403210b497b9a5b175719421945293ba73b9639253b96260429532753291327132b251716096406340b3753294967492747364607276427042)) = box26397_5_gram10_run0 := by decide +kernel

private def box26397_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram10_run0.bind (run row26397Orientation.signs 6 0x21b5b2645293b4629532b261))).map Grid.toRows)
private def box26397_5_gram10_run32 : Option (Grid 12) := box26397_5_gram10_run32Rows.map Grid.ofRows
private theorem box26397_5_gram10_run32_eq : (box26397_5_gram10_run0.bind (run row26397Orientation.signs 6 0x21b5b2645293b4629532b261)) = box26397_5_gram10_run32 := by decide +kernel

private theorem box26397_5_gram10_run : box26397_5_gram8_right.bind (run row26397Orientation.signs 38 0x21b5b2645293b4629532b261b2513240614021403210b497b9a5b175719421945293ba73b9639253b96260429532753291327132b251716096406340b3753294967492747364607276427042) = box26397_5_gram10_run32 :=
  run_from_eq row26397Orientation.signs 32 6 0x21b5b2645293b4629532b261b2513240614021403210b497b9a5b175719421945293ba73b9639253b96260429532753291327132b251716096406340b3753294967492747364607276427042 box26397_5_gram10_run0_eq (box26397_5_gram10_run32_eq)

def box26397_5_gram10 : Tree 12 := .close 38 0x21b5b2645293b4629532b261b2513240614021403210b497b9a5b175719421945293ba73b9639253b96260429532753291327132b251716096406340b3753294967492747364607276427042
private theorem box26397_5_gram10_checked : box26397_5_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box26397_5_gram10_run (by decide +kernel)

def box26397_5_gram8 : Tree 12 := .split 20 0xb1657594736463405410753254327094758452935093609290428471719496749274736471647642 2 4 (-126933903248142) box26397_5_gram9 box26397_5_gram10
private theorem box26397_5_gram8_checked : box26397_5_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram8_run box26397_5_gram8_left_eq box26397_5_gram8_right_eq box26397_5_gram9_checked box26397_5_gram10_checked

def box26397_5_gram6 : Tree 12 := .split 9 0x543252939132634063949674927484727642 4 7 (-135871644451701) box26397_5_gram7 box26397_5_gram8
private theorem box26397_5_gram6_checked : box26397_5_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram6_run box26397_5_gram6_left_eq box26397_5_gram6_right_eq box26397_5_gram7_checked box26397_5_gram8_checked

def box26397_5_gram4 : Tree 12 := .split 0 0x0 2 4 (-145818903172756) box26397_5_gram5 box26397_5_gram6
private theorem box26397_5_gram4_checked : box26397_5_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram4_run box26397_5_gram4_left_eq box26397_5_gram4_right_eq box26397_5_gram5_checked box26397_5_gram6_checked

def box26397_5_gram2 : Tree 12 := .split 2 0x32402140 4 7 (-159249262494504) box26397_5_gram3 box26397_5_gram4
private theorem box26397_5_gram2_checked : box26397_5_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_5_gram2_run box26397_5_gram2_left_eq box26397_5_gram2_right_eq box26397_5_gram3_checked box26397_5_gram4_checked

private theorem box26397_5_gram11_run : box26397_5_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_5_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_5_gram1_right

private def box26397_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram1_right 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box26397_5_gram11_left : Option (Grid 12) := box26397_5_gram11_leftRows.map Grid.ofRows
private theorem box26397_5_gram11_left_eq : splitChild? row26397Orientation.signs box26397_5_gram1_right 0 0 4 7 (-159249262494504) false = box26397_5_gram11_left := by decide +kernel

private def box26397_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram1_right 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box26397_5_gram11_right : Option (Grid 12) := box26397_5_gram11_rightRows.map Grid.ofRows
private theorem box26397_5_gram11_right_eq : splitChild? row26397Orientation.signs box26397_5_gram1_right 0 0 4 7 (-159249262494504) true = box26397_5_gram11_right := by decide +kernel

private def box26397_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_5_gram12_run0 : Option (Grid 12) := box26397_5_gram12_run0Rows.map Grid.ofRows
private theorem box26397_5_gram12_run0_eq : (box26397_5_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_5_gram12_run0 := by decide +kernel

private theorem box26397_5_gram12_run : box26397_5_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_5_gram12_run0 :=
  box26397_5_gram12_run0_eq

def box26397_5_gram12 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_5_gram12_checked : box26397_5_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram12_run (by decide +kernel)

private theorem box26397_5_gram13_run : box26397_5_gram11_right.bind (run row26397Orientation.signs 0 0x0) = box26397_5_gram11_right :=
  run_from_zero row26397Orientation.signs 0 box26397_5_gram11_right

private def box26397_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram11_right 0 0 2 4 (-63516228780607) false).map Grid.toRows)
private def box26397_5_gram13_left : Option (Grid 12) := box26397_5_gram13_leftRows.map Grid.ofRows
private theorem box26397_5_gram13_left_eq : splitChild? row26397Orientation.signs box26397_5_gram11_right 0 0 2 4 (-63516228780607) false = box26397_5_gram13_left := by decide +kernel

private def box26397_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram11_right 0 0 2 4 (-63516228780607) true).map Grid.toRows)
private def box26397_5_gram13_right : Option (Grid 12) := box26397_5_gram13_rightRows.map Grid.ofRows
private theorem box26397_5_gram13_right_eq : splitChild? row26397Orientation.signs box26397_5_gram11_right 0 0 2 4 (-63516228780607) true = box26397_5_gram13_right := by decide +kernel

private theorem box26397_5_gram14_run : box26397_5_gram13_left.bind (run row26397Orientation.signs 0 0x0) = box26397_5_gram13_left :=
  run_from_zero row26397Orientation.signs 0 box26397_5_gram13_left

private def box26397_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram13_left 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box26397_5_gram14_left : Option (Grid 12) := box26397_5_gram14_leftRows.map Grid.ofRows
private theorem box26397_5_gram14_left_eq : splitChild? row26397Orientation.signs box26397_5_gram13_left 0 0 4 7 (-135871644451701) false = box26397_5_gram14_left := by decide +kernel

private def box26397_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram13_left 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box26397_5_gram14_right : Option (Grid 12) := box26397_5_gram14_rightRows.map Grid.ofRows
private theorem box26397_5_gram14_right_eq : splitChild? row26397Orientation.signs box26397_5_gram13_left 0 0 4 7 (-135871644451701) true = box26397_5_gram14_right := by decide +kernel

private def box26397_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram14_left.bind (run row26397Orientation.signs 32 0xba85ba7585a4759454a375323240321054b7b497a497b9a5ba85b975847521948574a79375939253953275329132213073643264634063105293607270423290709490423294a7847584927484727642))).map Grid.toRows)
private def box26397_5_gram15_run0 : Option (Grid 12) := box26397_5_gram15_run0Rows.map Grid.ofRows
private theorem box26397_5_gram15_run0_eq : (box26397_5_gram14_left.bind (run row26397Orientation.signs 32 0xba85ba7585a4759454a375323240321054b7b497a497b9a5ba85b975847521948574a79375939253953275329132213073643264634063105293607270423290709490423294a7847584927484727642)) = box26397_5_gram15_run0 := by decide +kernel

private def box26397_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram15_run0.bind (run row26397Orientation.signs 8 0xba85ba7585a4759454a3753232403210))).map Grid.toRows)
private def box26397_5_gram15_run32 : Option (Grid 12) := box26397_5_gram15_run32Rows.map Grid.ofRows
private theorem box26397_5_gram15_run32_eq : (box26397_5_gram15_run0.bind (run row26397Orientation.signs 8 0xba85ba7585a4759454a3753232403210)) = box26397_5_gram15_run32 := by decide +kernel

private theorem box26397_5_gram15_run : box26397_5_gram14_left.bind (run row26397Orientation.signs 40 0xba85ba7585a4759454a375323240321054b7b497a497b9a5ba85b975847521948574a79375939253953275329132213073643264634063105293607270423290709490423294a7847584927484727642) = box26397_5_gram15_run32 :=
  run_from_eq row26397Orientation.signs 32 8 0xba85ba7585a4759454a375323240321054b7b497a497b9a5ba85b975847521948574a79375939253953275329132213073643264634063105293607270423290709490423294a7847584927484727642 box26397_5_gram15_run0_eq (box26397_5_gram15_run32_eq)

def box26397_5_gram15 : Tree 12 := .close 40 0xba85ba7585a4759454a375323240321054b7b497a497b9a5ba85b975847521948574a79375939253953275329132213073643264634063105293607270423290709490423294a7847584927484727642
private theorem box26397_5_gram15_checked : box26397_5_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram15_run (by decide +kernel)

private def box26397_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram14_right.bind (run row26397Orientation.signs 32 0x759375a3a793529375327160759475847184736432645293847154613260634061407320718465936072704284716340b1657194709491647064609290426394967492747642))).map Grid.toRows)
private def box26397_5_gram16_run0 : Option (Grid 12) := box26397_5_gram16_run0Rows.map Grid.ofRows
private theorem box26397_5_gram16_run0_eq : (box26397_5_gram14_right.bind (run row26397Orientation.signs 32 0x759375a3a793529375327160759475847184736432645293847154613260634061407320718465936072704284716340b1657194709491647064609290426394967492747642)) = box26397_5_gram16_run0 := by decide +kernel

private def box26397_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram16_run0.bind (run row26397Orientation.signs 3 0x759375a3a793))).map Grid.toRows)
private def box26397_5_gram16_run32 : Option (Grid 12) := box26397_5_gram16_run32Rows.map Grid.ofRows
private theorem box26397_5_gram16_run32_eq : (box26397_5_gram16_run0.bind (run row26397Orientation.signs 3 0x759375a3a793)) = box26397_5_gram16_run32 := by decide +kernel

private theorem box26397_5_gram16_run : box26397_5_gram14_right.bind (run row26397Orientation.signs 35 0x759375a3a793529375327160759475847184736432645293847154613260634061407320718465936072704284716340b1657194709491647064609290426394967492747642) = box26397_5_gram16_run32 :=
  run_from_eq row26397Orientation.signs 32 3 0x759375a3a793529375327160759475847184736432645293847154613260634061407320718465936072704284716340b1657194709491647064609290426394967492747642 box26397_5_gram16_run0_eq (box26397_5_gram16_run32_eq)

private def box26397_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram16_run32 0 0 2 4 (-85782566052068) false).map Grid.toRows)
private def box26397_5_gram16_left : Option (Grid 12) := box26397_5_gram16_leftRows.map Grid.ofRows
private theorem box26397_5_gram16_left_eq : splitChild? row26397Orientation.signs box26397_5_gram16_run32 0 0 2 4 (-85782566052068) false = box26397_5_gram16_left := by decide +kernel

private def box26397_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram16_run32 0 0 2 4 (-85782566052068) true).map Grid.toRows)
private def box26397_5_gram16_right : Option (Grid 12) := box26397_5_gram16_rightRows.map Grid.ofRows
private theorem box26397_5_gram16_right_eq : splitChild? row26397Orientation.signs box26397_5_gram16_run32 0 0 2 4 (-85782566052068) true = box26397_5_gram16_right := by decide +kernel

private def box26397_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram16_left.bind (run row26397Orientation.signs 29 0x10b6b196b096907696b5b9a56593ba73b963b962953265b1b0616340324061403210b375b17571942194967492747364764260429132b2512140))).map Grid.toRows)
private def box26397_5_gram17_run0 : Option (Grid 12) := box26397_5_gram17_run0Rows.map Grid.ofRows
private theorem box26397_5_gram17_run0_eq : (box26397_5_gram16_left.bind (run row26397Orientation.signs 29 0x10b6b196b096907696b5b9a56593ba73b963b962953265b1b0616340324061403210b375b17571942194967492747364764260429132b2512140)) = box26397_5_gram17_run0 := by decide +kernel

private theorem box26397_5_gram17_run : box26397_5_gram16_left.bind (run row26397Orientation.signs 29 0x10b6b196b096907696b5b9a56593ba73b963b962953265b1b0616340324061403210b375b17571942194967492747364764260429132b2512140) = box26397_5_gram17_run0 :=
  box26397_5_gram17_run0_eq

def box26397_5_gram17 : Tree 12 := .close 29 0x10b6b196b096907696b5b9a56593ba73b963b962953265b1b0616340324061403210b375b17571942194967492747364764260429132b2512140
private theorem box26397_5_gram17_checked : box26397_5_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram17_run (by decide +kernel)

private def box26397_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram16_right.bind (run row26397Orientation.signs 3 0x429792533240))).map Grid.toRows)
private def box26397_5_gram18_run0 : Option (Grid 12) := box26397_5_gram18_run0Rows.map Grid.ofRows
private theorem box26397_5_gram18_run0_eq : (box26397_5_gram16_right.bind (run row26397Orientation.signs 3 0x429792533240)) = box26397_5_gram18_run0 := by decide +kernel

private theorem box26397_5_gram18_run : box26397_5_gram16_right.bind (run row26397Orientation.signs 3 0x429792533240) = box26397_5_gram18_run0 :=
  box26397_5_gram18_run0_eq

def box26397_5_gram18 : Tree 12 := .close 3 0x429792533240
private theorem box26397_5_gram18_checked : box26397_5_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box26397_5_gram18_run (by decide +kernel)

def box26397_5_gram16 : Tree 12 := .split 35 0x759375a3a793529375327160759475847184736432645293847154613260634061407320718465936072704284716340b1657194709491647064609290426394967492747642 2 4 (-85782566052068) box26397_5_gram17 box26397_5_gram18
private theorem box26397_5_gram16_checked : box26397_5_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram16_run box26397_5_gram16_left_eq box26397_5_gram16_right_eq box26397_5_gram17_checked box26397_5_gram18_checked

def box26397_5_gram14 : Tree 12 := .split 0 0x0 4 7 (-135871644451701) box26397_5_gram15 box26397_5_gram16
private theorem box26397_5_gram14_checked : box26397_5_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box26397_5_gram14_run box26397_5_gram14_left_eq box26397_5_gram14_right_eq box26397_5_gram15_checked box26397_5_gram16_checked

private def box26397_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram13_right.bind (run row26397Orientation.signs 8 0x32109062216096409042927470627642))).map Grid.toRows)
private def box26397_5_gram19_run0 : Option (Grid 12) := box26397_5_gram19_run0Rows.map Grid.ofRows
private theorem box26397_5_gram19_run0_eq : (box26397_5_gram13_right.bind (run row26397Orientation.signs 8 0x32109062216096409042927470627642)) = box26397_5_gram19_run0 := by decide +kernel

private theorem box26397_5_gram19_run : box26397_5_gram13_right.bind (run row26397Orientation.signs 8 0x32109062216096409042927470627642) = box26397_5_gram19_run0 :=
  box26397_5_gram19_run0_eq

private def box26397_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram19_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box26397_5_gram19_left : Option (Grid 12) := box26397_5_gram19_leftRows.map Grid.ofRows
private theorem box26397_5_gram19_left_eq : splitChild? row26397Orientation.signs box26397_5_gram19_run0 0 0 4 7 (-135871644451701) false = box26397_5_gram19_left := by decide +kernel

private def box26397_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram19_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box26397_5_gram19_right : Option (Grid 12) := box26397_5_gram19_rightRows.map Grid.ofRows
private theorem box26397_5_gram19_right_eq : splitChild? row26397Orientation.signs box26397_5_gram19_run0 0 0 4 7 (-135871644451701) true = box26397_5_gram19_right := by decide +kernel

private def box26397_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram19_left.bind (run row26397Orientation.signs 11 0x40727062764270427420709460949674907270627642))).map Grid.toRows)
private def box26397_5_gram20_run0 : Option (Grid 12) := box26397_5_gram20_run0Rows.map Grid.ofRows
private theorem box26397_5_gram20_run0_eq : (box26397_5_gram19_left.bind (run row26397Orientation.signs 11 0x40727062764270427420709460949674907270627642)) = box26397_5_gram20_run0 := by decide +kernel

private theorem box26397_5_gram20_run : box26397_5_gram19_left.bind (run row26397Orientation.signs 11 0x40727062764270427420709460949674907270627642) = box26397_5_gram20_run0 :=
  box26397_5_gram20_run0_eq

def box26397_5_gram20 : Tree 12 := .close 11 0x40727062764270427420709460949674907270627642
private theorem box26397_5_gram20_checked : box26397_5_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram20_run (by decide +kernel)

private def box26397_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram19_right.bind (run row26397Orientation.signs 11 0x74204210219470949062913232902160609496749274))).map Grid.toRows)
private def box26397_5_gram21_run0 : Option (Grid 12) := box26397_5_gram21_run0Rows.map Grid.ofRows
private theorem box26397_5_gram21_run0_eq : (box26397_5_gram19_right.bind (run row26397Orientation.signs 11 0x74204210219470949062913232902160609496749274)) = box26397_5_gram21_run0 := by decide +kernel

private theorem box26397_5_gram21_run : box26397_5_gram19_right.bind (run row26397Orientation.signs 11 0x74204210219470949062913232902160609496749274) = box26397_5_gram21_run0 :=
  box26397_5_gram21_run0_eq

def box26397_5_gram21 : Tree 12 := .close 11 0x74204210219470949062913232902160609496749274
private theorem box26397_5_gram21_checked : box26397_5_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box26397_5_gram21_run (by decide +kernel)

def box26397_5_gram19 : Tree 12 := .split 8 0x32109062216096409042927470627642 4 7 (-135871644451701) box26397_5_gram20 box26397_5_gram21
private theorem box26397_5_gram19_checked : box26397_5_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram19_run box26397_5_gram19_left_eq box26397_5_gram19_right_eq box26397_5_gram20_checked box26397_5_gram21_checked

def box26397_5_gram13 : Tree 12 := .split 0 0x0 2 4 (-63516228780607) box26397_5_gram14 box26397_5_gram19
private theorem box26397_5_gram13_checked : box26397_5_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram13_run box26397_5_gram13_left_eq box26397_5_gram13_right_eq box26397_5_gram14_checked box26397_5_gram19_checked

def box26397_5_gram11 : Tree 12 := .split 0 0x0 4 7 (-159249262494504) box26397_5_gram12 box26397_5_gram13
private theorem box26397_5_gram11_checked : box26397_5_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram11_run box26397_5_gram11_left_eq box26397_5_gram11_right_eq box26397_5_gram12_checked box26397_5_gram13_checked

def box26397_5_gram1 : Tree 12 := .split 1 0xa784 2 4 (-108048903323528) box26397_5_gram2 box26397_5_gram11
private theorem box26397_5_gram1_checked : box26397_5_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_5_gram1_run box26397_5_gram1_left_eq box26397_5_gram1_right_eq box26397_5_gram2_checked box26397_5_gram11_checked

private theorem box26397_5_gram22_run : box26397_5_gram0_right.bind (run row26397Orientation.signs 0 0x0) = box26397_5_gram0_right :=
  run_from_zero row26397Orientation.signs 0 box26397_5_gram0_right

private def box26397_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram0_right 0 0 2 4 (-108048903323528) false).map Grid.toRows)
private def box26397_5_gram22_left : Option (Grid 12) := box26397_5_gram22_leftRows.map Grid.ofRows
private theorem box26397_5_gram22_left_eq : splitChild? row26397Orientation.signs box26397_5_gram0_right 0 0 2 4 (-108048903323528) false = box26397_5_gram22_left := by decide +kernel

private def box26397_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram0_right 0 0 2 4 (-108048903323528) true).map Grid.toRows)
private def box26397_5_gram22_right : Option (Grid 12) := box26397_5_gram22_rightRows.map Grid.ofRows
private theorem box26397_5_gram22_right_eq : splitChild? row26397Orientation.signs box26397_5_gram0_right 0 0 2 4 (-108048903323528) true = box26397_5_gram22_right := by decide +kernel

private def box26397_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram22_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_5_gram23_run0 : Option (Grid 12) := box26397_5_gram23_run0Rows.map Grid.ofRows
private theorem box26397_5_gram23_run0_eq : (box26397_5_gram22_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_5_gram23_run0 := by decide +kernel

private theorem box26397_5_gram23_run : box26397_5_gram22_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_5_gram23_run0 :=
  box26397_5_gram23_run0_eq

private def box26397_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram23_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box26397_5_gram23_left : Option (Grid 12) := box26397_5_gram23_leftRows.map Grid.ofRows
private theorem box26397_5_gram23_left_eq : splitChild? row26397Orientation.signs box26397_5_gram23_run0 0 0 4 7 (-65738790323292) false = box26397_5_gram23_left := by decide +kernel

private def box26397_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram23_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box26397_5_gram23_right : Option (Grid 12) := box26397_5_gram23_rightRows.map Grid.ofRows
private theorem box26397_5_gram23_right_eq : splitChild? row26397Orientation.signs box26397_5_gram23_run0 0 0 4 7 (-65738790323292) true = box26397_5_gram23_right := by decide +kernel

private theorem box26397_5_gram24_run : box26397_5_gram23_left.bind (run row26397Orientation.signs 0 0x0) = box26397_5_gram23_left :=
  run_from_zero row26397Orientation.signs 0 box26397_5_gram23_left

private def box26397_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram23_left 0 0 2 4 (-145818903172756) false).map Grid.toRows)
private def box26397_5_gram24_left : Option (Grid 12) := box26397_5_gram24_leftRows.map Grid.ofRows
private theorem box26397_5_gram24_left_eq : splitChild? row26397Orientation.signs box26397_5_gram23_left 0 0 2 4 (-145818903172756) false = box26397_5_gram24_left := by decide +kernel

private def box26397_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram23_left 0 0 2 4 (-145818903172756) true).map Grid.toRows)
private def box26397_5_gram24_right : Option (Grid 12) := box26397_5_gram24_rightRows.map Grid.ofRows
private theorem box26397_5_gram24_right_eq : splitChild? row26397Orientation.signs box26397_5_gram23_left 0 0 2 4 (-145818903172756) true = box26397_5_gram24_right := by decide +kernel

private def box26397_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram24_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_5_gram25_run0 : Option (Grid 12) := box26397_5_gram25_run0Rows.map Grid.ofRows
private theorem box26397_5_gram25_run0_eq : (box26397_5_gram24_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_5_gram25_run0 := by decide +kernel

private theorem box26397_5_gram25_run : box26397_5_gram24_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_5_gram25_run0 :=
  box26397_5_gram25_run0_eq

def box26397_5_gram25 : Tree 12 := .close 1 0x4120
private theorem box26397_5_gram25_checked : box26397_5_gram25.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram25_run (by decide +kernel)

private theorem box26397_5_gram26_run : box26397_5_gram24_right.bind (run row26397Orientation.signs 0 0x0) = box26397_5_gram24_right :=
  run_from_zero row26397Orientation.signs 0 box26397_5_gram24_right

private def box26397_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram24_right 0 0 4 7 (-89116408366095) false).map Grid.toRows)
private def box26397_5_gram26_left : Option (Grid 12) := box26397_5_gram26_leftRows.map Grid.ofRows
private theorem box26397_5_gram26_left_eq : splitChild? row26397Orientation.signs box26397_5_gram24_right 0 0 4 7 (-89116408366095) false = box26397_5_gram26_left := by decide +kernel

private def box26397_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram24_right 0 0 4 7 (-89116408366095) true).map Grid.toRows)
private def box26397_5_gram26_right : Option (Grid 12) := box26397_5_gram26_rightRows.map Grid.ofRows
private theorem box26397_5_gram26_right_eq : splitChild? row26397Orientation.signs box26397_5_gram24_right 0 0 4 7 (-89116408366095) true = box26397_5_gram26_right := by decide +kernel

private def box26397_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram26_left.bind (run row26397Orientation.signs 6 0x91645293a297967492747642))).map Grid.toRows)
private def box26397_5_gram27_run0 : Option (Grid 12) := box26397_5_gram27_run0Rows.map Grid.ofRows
private theorem box26397_5_gram27_run0_eq : (box26397_5_gram26_left.bind (run row26397Orientation.signs 6 0x91645293a297967492747642)) = box26397_5_gram27_run0 := by decide +kernel

private theorem box26397_5_gram27_run : box26397_5_gram26_left.bind (run row26397Orientation.signs 6 0x91645293a297967492747642) = box26397_5_gram27_run0 :=
  box26397_5_gram27_run0_eq

private def box26397_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram27_run0 0 0 2 4 (-126933903248142) false).map Grid.toRows)
private def box26397_5_gram27_left : Option (Grid 12) := box26397_5_gram27_leftRows.map Grid.ofRows
private theorem box26397_5_gram27_left_eq : splitChild? row26397Orientation.signs box26397_5_gram27_run0 0 0 2 4 (-126933903248142) false = box26397_5_gram27_left := by decide +kernel

private def box26397_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram27_run0 0 0 2 4 (-126933903248142) true).map Grid.toRows)
private def box26397_5_gram27_right : Option (Grid 12) := box26397_5_gram27_rightRows.map Grid.ofRows
private theorem box26397_5_gram27_right_eq : splitChild? row26397Orientation.signs box26397_5_gram27_run0 0 0 2 4 (-126933903248142) true = box26397_5_gram27_right := by decide +kernel

private def box26397_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram27_left.bind (run row26397Orientation.signs 29 0xb794b964b951954091405410b476b17661b5b16590746593b47150216340b1766394719470946094967471645293764290425432913232402140))).map Grid.toRows)
private def box26397_5_gram28_run0 : Option (Grid 12) := box26397_5_gram28_run0Rows.map Grid.ofRows
private theorem box26397_5_gram28_run0_eq : (box26397_5_gram27_left.bind (run row26397Orientation.signs 29 0xb794b964b951954091405410b476b17661b5b16590746593b47150216340b1766394719470946094967471645293764290425432913232402140)) = box26397_5_gram28_run0 := by decide +kernel

private theorem box26397_5_gram28_run : box26397_5_gram27_left.bind (run row26397Orientation.signs 29 0xb794b964b951954091405410b476b17661b5b16590746593b47150216340b1766394719470946094967471645293764290425432913232402140) = box26397_5_gram28_run0 :=
  box26397_5_gram28_run0_eq

def box26397_5_gram28 : Tree 12 := .close 29 0xb794b964b951954091405410b476b17661b5b16590746593b47150216340b1766394719470946094967471645293764290425432913232402140
private theorem box26397_5_gram28_checked : box26397_5_gram28.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram28_run (by decide +kernel)

private def box26397_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram27_right.bind (run row26397Orientation.signs 32 0xb19696b5b9a5b1a5ba74b974b9646593a7329532a13265b1a490734063403240914061403210b476b175759490747364a2935293a253a0427042604295327532a43254327581b47160216340214071203210b1657194219470947364a29352936092904291326340321063942194967492747642))).map Grid.toRows)
private def box26397_5_gram29_run0 : Option (Grid 12) := box26397_5_gram29_run0Rows.map Grid.ofRows
private theorem box26397_5_gram29_run0_eq : (box26397_5_gram27_right.bind (run row26397Orientation.signs 32 0xb19696b5b9a5b1a5ba74b974b9646593a7329532a13265b1a490734063403240914061403210b476b175759490747364a2935293a253a0427042604295327532a43254327581b47160216340214071203210b1657194219470947364a29352936092904291326340321063942194967492747642)) = box26397_5_gram29_run0 := by decide +kernel

private def box26397_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram29_run0.bind (run row26397Orientation.signs 26 0xb19696b5b9a5b1a5ba74b974b9646593a7329532a13265b1a490734063403240914061403210b476b175759490747364a2935293))).map Grid.toRows)
private def box26397_5_gram29_run32 : Option (Grid 12) := box26397_5_gram29_run32Rows.map Grid.ofRows
private theorem box26397_5_gram29_run32_eq : (box26397_5_gram29_run0.bind (run row26397Orientation.signs 26 0xb19696b5b9a5b1a5ba74b974b9646593a7329532a13265b1a490734063403240914061403210b476b175759490747364a2935293)) = box26397_5_gram29_run32 := by decide +kernel

private theorem box26397_5_gram29_run : box26397_5_gram27_right.bind (run row26397Orientation.signs 58 0xb19696b5b9a5b1a5ba74b974b9646593a7329532a13265b1a490734063403240914061403210b476b175759490747364a2935293a253a0427042604295327532a43254327581b47160216340214071203210b1657194219470947364a29352936092904291326340321063942194967492747642) = box26397_5_gram29_run32 :=
  run_from_eq row26397Orientation.signs 32 26 0xb19696b5b9a5b1a5ba74b974b9646593a7329532a13265b1a490734063403240914061403210b476b175759490747364a2935293a253a0427042604295327532a43254327581b47160216340214071203210b1657194219470947364a29352936092904291326340321063942194967492747642 box26397_5_gram29_run0_eq (box26397_5_gram29_run32_eq)

def box26397_5_gram29 : Tree 12 := .close 58 0xb19696b5b9a5b1a5ba74b974b9646593a7329532a13265b1a490734063403240914061403210b476b175759490747364a2935293a253a0427042604295327532a43254327581b47160216340214071203210b1657194219470947364a29352936092904291326340321063942194967492747642
private theorem box26397_5_gram29_checked : box26397_5_gram29.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box26397_5_gram29_run (by decide +kernel)

def box26397_5_gram27 : Tree 12 := .split 6 0x91645293a297967492747642 2 4 (-126933903248142) box26397_5_gram28 box26397_5_gram29
private theorem box26397_5_gram27_checked : box26397_5_gram27.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box26397_5_gram27_run box26397_5_gram27_left_eq box26397_5_gram27_right_eq box26397_5_gram28_checked box26397_5_gram29_checked

private def box26397_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram26_right.bind (run row26397Orientation.signs 4 0x9072a29792747042))).map Grid.toRows)
private def box26397_5_gram30_run0 : Option (Grid 12) := box26397_5_gram30_run0Rows.map Grid.ofRows
private theorem box26397_5_gram30_run0_eq : (box26397_5_gram26_right.bind (run row26397Orientation.signs 4 0x9072a29792747042)) = box26397_5_gram30_run0 := by decide +kernel

private theorem box26397_5_gram30_run : box26397_5_gram26_right.bind (run row26397Orientation.signs 4 0x9072a29792747042) = box26397_5_gram30_run0 :=
  box26397_5_gram30_run0_eq

private def box26397_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram30_run0 0 0 2 4 (-126933903248142) false).map Grid.toRows)
private def box26397_5_gram30_left : Option (Grid 12) := box26397_5_gram30_leftRows.map Grid.ofRows
private theorem box26397_5_gram30_left_eq : splitChild? row26397Orientation.signs box26397_5_gram30_run0 0 0 2 4 (-126933903248142) false = box26397_5_gram30_left := by decide +kernel

private def box26397_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram30_run0 0 0 2 4 (-126933903248142) true).map Grid.toRows)
private def box26397_5_gram30_right : Option (Grid 12) := box26397_5_gram30_rightRows.map Grid.ofRows
private theorem box26397_5_gram30_right_eq : splitChild? row26397Orientation.signs box26397_5_gram30_run0 0 0 2 4 (-126933903248142) true = box26397_5_gram30_right := by decide +kernel

private def box26397_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram30_left.bind (run row26397Orientation.signs 32 0xb043b3a2a2b1b261ba51b051b176a1b561b5b1a5ba74a7b3a132b176a253a43271325021b3407130b07473646593a2935293b0436340b47663947194709460949674927476429042913232402140))).map Grid.toRows)
private def box26397_5_gram31_run0 : Option (Grid 12) := box26397_5_gram31_run0Rows.map Grid.ofRows
private theorem box26397_5_gram31_run0_eq : (box26397_5_gram30_left.bind (run row26397Orientation.signs 32 0xb043b3a2a2b1b261ba51b051b176a1b561b5b1a5ba74a7b3a132b176a253a43271325021b3407130b07473646593a2935293b0436340b47663947194709460949674927476429042913232402140)) = box26397_5_gram31_run0 := by decide +kernel

private def box26397_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram31_run0.bind (run row26397Orientation.signs 7 0xb043b3a2a2b1b261ba51b051b176))).map Grid.toRows)
private def box26397_5_gram31_run32 : Option (Grid 12) := box26397_5_gram31_run32Rows.map Grid.ofRows
private theorem box26397_5_gram31_run32_eq : (box26397_5_gram31_run0.bind (run row26397Orientation.signs 7 0xb043b3a2a2b1b261ba51b051b176)) = box26397_5_gram31_run32 := by decide +kernel

private theorem box26397_5_gram31_run : box26397_5_gram30_left.bind (run row26397Orientation.signs 39 0xb043b3a2a2b1b261ba51b051b176a1b561b5b1a5ba74a7b3a132b176a253a43271325021b3407130b07473646593a2935293b0436340b47663947194709460949674927476429042913232402140) = box26397_5_gram31_run32 :=
  run_from_eq row26397Orientation.signs 32 7 0xb043b3a2a2b1b261ba51b051b176a1b561b5b1a5ba74a7b3a132b176a253a43271325021b3407130b07473646593a2935293b0436340b47663947194709460949674927476429042913232402140 box26397_5_gram31_run0_eq (box26397_5_gram31_run32_eq)

def box26397_5_gram31 : Tree 12 := .close 39 0xb043b3a2a2b1b261ba51b051b176a1b561b5b1a5ba74a7b3a132b176a253a43271325021b3407130b07473646593a2935293b0436340b47663947194709460949674927476429042913232402140
private theorem box26397_5_gram31_checked : box26397_5_gram31.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram31_run (by decide +kernel)

private def box26397_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram30_right.bind (run row26397Orientation.signs 21 0xb964b4767594709490727581b4717130b165719470947364916465939072709663946094967492747642))).map Grid.toRows)
private def box26397_5_gram32_run0 : Option (Grid 12) := box26397_5_gram32_run0Rows.map Grid.ofRows
private theorem box26397_5_gram32_run0_eq : (box26397_5_gram30_right.bind (run row26397Orientation.signs 21 0xb964b4767594709490727581b4717130b165719470947364916465939072709663946094967492747642)) = box26397_5_gram32_run0 := by decide +kernel

private theorem box26397_5_gram32_run : box26397_5_gram30_right.bind (run row26397Orientation.signs 21 0xb964b4767594709490727581b4717130b165719470947364916465939072709663946094967492747642) = box26397_5_gram32_run0 :=
  box26397_5_gram32_run0_eq

private def box26397_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram32_run0 0 0 4 7 (-77427599344694) false).map Grid.toRows)
private def box26397_5_gram32_left : Option (Grid 12) := box26397_5_gram32_leftRows.map Grid.ofRows
private theorem box26397_5_gram32_left_eq : splitChild? row26397Orientation.signs box26397_5_gram32_run0 0 0 4 7 (-77427599344694) false = box26397_5_gram32_left := by decide +kernel

private def box26397_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram32_run0 0 0 4 7 (-77427599344694) true).map Grid.toRows)
private def box26397_5_gram32_right : Option (Grid 12) := box26397_5_gram32_rightRows.map Grid.ofRows
private theorem box26397_5_gram32_right_eq : splitChild? row26397Orientation.signs box26397_5_gram32_run0 0 0 4 7 (-77427599344694) true = box26397_5_gram32_right := by decide +kernel

private def box26397_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram32_left.bind (run row26397Orientation.signs 11 0x61b5b194b9746593b951634091409130b47696749074))).map Grid.toRows)
private def box26397_5_gram33_run0 : Option (Grid 12) := box26397_5_gram33_run0Rows.map Grid.ofRows
private theorem box26397_5_gram33_run0_eq : (box26397_5_gram32_left.bind (run row26397Orientation.signs 11 0x61b5b194b9746593b951634091409130b47696749074)) = box26397_5_gram33_run0 := by decide +kernel

private theorem box26397_5_gram33_run : box26397_5_gram32_left.bind (run row26397Orientation.signs 11 0x61b5b194b9746593b951634091409130b47696749074) = box26397_5_gram33_run0 :=
  box26397_5_gram33_run0_eq

def box26397_5_gram33 : Tree 12 := .close 11 0x61b5b194b9746593b951634091409130b47696749074
private theorem box26397_5_gram33_checked : box26397_5_gram33.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram33_run (by decide +kernel)

private def box26397_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram32_right.bind (run row26397Orientation.signs 16 0xb974b9519541b140914091307420b476b176b16570946574b0749074b0437642))).map Grid.toRows)
private def box26397_5_gram34_run0 : Option (Grid 12) := box26397_5_gram34_run0Rows.map Grid.ofRows
private theorem box26397_5_gram34_run0_eq : (box26397_5_gram32_right.bind (run row26397Orientation.signs 16 0xb974b9519541b140914091307420b476b176b16570946574b0749074b0437642)) = box26397_5_gram34_run0 := by decide +kernel

private theorem box26397_5_gram34_run : box26397_5_gram32_right.bind (run row26397Orientation.signs 16 0xb974b9519541b140914091307420b476b176b16570946574b0749074b0437642) = box26397_5_gram34_run0 :=
  box26397_5_gram34_run0_eq

def box26397_5_gram34 : Tree 12 := .close 16 0xb974b9519541b140914091307420b476b176b16570946574b0749074b0437642
private theorem box26397_5_gram34_checked : box26397_5_gram34.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box26397_5_gram34_run (by decide +kernel)

def box26397_5_gram32 : Tree 12 := .split 21 0xb964b4767594709490727581b4717130b165719470947364916465939072709663946094967492747642 4 7 (-77427599344694) box26397_5_gram33 box26397_5_gram34
private theorem box26397_5_gram32_checked : box26397_5_gram32.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram32_run box26397_5_gram32_left_eq box26397_5_gram32_right_eq box26397_5_gram33_checked box26397_5_gram34_checked

def box26397_5_gram30 : Tree 12 := .split 4 0x9072a29792747042 2 4 (-126933903248142) box26397_5_gram31 box26397_5_gram32
private theorem box26397_5_gram30_checked : box26397_5_gram30.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram30_run box26397_5_gram30_left_eq box26397_5_gram30_right_eq box26397_5_gram31_checked box26397_5_gram32_checked

def box26397_5_gram26 : Tree 12 := .split 0 0x0 4 7 (-89116408366095) box26397_5_gram27 box26397_5_gram30
private theorem box26397_5_gram26_checked : box26397_5_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram26_run box26397_5_gram26_left_eq box26397_5_gram26_right_eq box26397_5_gram27_checked box26397_5_gram30_checked

def box26397_5_gram24 : Tree 12 := .split 0 0x0 2 4 (-145818903172756) box26397_5_gram25 box26397_5_gram26
private theorem box26397_5_gram24_checked : box26397_5_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box26397_5_gram24_run box26397_5_gram24_left_eq box26397_5_gram24_right_eq box26397_5_gram25_checked box26397_5_gram26_checked

private theorem box26397_5_gram35_run : box26397_5_gram23_right.bind (run row26397Orientation.signs 0 0x0) = box26397_5_gram23_right :=
  run_from_zero row26397Orientation.signs 0 box26397_5_gram23_right

private def box26397_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram23_right 0 0 2 4 (-145818903172756) false).map Grid.toRows)
private def box26397_5_gram35_left : Option (Grid 12) := box26397_5_gram35_leftRows.map Grid.ofRows
private theorem box26397_5_gram35_left_eq : splitChild? row26397Orientation.signs box26397_5_gram23_right 0 0 2 4 (-145818903172756) false = box26397_5_gram35_left := by decide +kernel

private def box26397_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram23_right 0 0 2 4 (-145818903172756) true).map Grid.toRows)
private def box26397_5_gram35_right : Option (Grid 12) := box26397_5_gram35_rightRows.map Grid.ofRows
private theorem box26397_5_gram35_right_eq : splitChild? row26397Orientation.signs box26397_5_gram23_right 0 0 2 4 (-145818903172756) true = box26397_5_gram35_right := by decide +kernel

private def box26397_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram35_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_5_gram36_run0 : Option (Grid 12) := box26397_5_gram36_run0Rows.map Grid.ofRows
private theorem box26397_5_gram36_run0_eq : (box26397_5_gram35_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_5_gram36_run0 := by decide +kernel

private theorem box26397_5_gram36_run : box26397_5_gram35_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_5_gram36_run0 :=
  box26397_5_gram36_run0_eq

def box26397_5_gram36 : Tree 12 := .close 1 0x4120
private theorem box26397_5_gram36_checked : box26397_5_gram36.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram36_run (by decide +kernel)

private theorem box26397_5_gram37_run : box26397_5_gram35_right.bind (run row26397Orientation.signs 0 0x0) = box26397_5_gram35_right :=
  run_from_zero row26397Orientation.signs 0 box26397_5_gram35_right

private def box26397_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram35_right 0 0 4 7 (-42361172280489) false).map Grid.toRows)
private def box26397_5_gram37_left : Option (Grid 12) := box26397_5_gram37_leftRows.map Grid.ofRows
private theorem box26397_5_gram37_left_eq : splitChild? row26397Orientation.signs box26397_5_gram35_right 0 0 4 7 (-42361172280489) false = box26397_5_gram37_left := by decide +kernel

private def box26397_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram35_right 0 0 4 7 (-42361172280489) true).map Grid.toRows)
private def box26397_5_gram37_right : Option (Grid 12) := box26397_5_gram37_rightRows.map Grid.ofRows
private theorem box26397_5_gram37_right_eq : splitChild? row26397Orientation.signs box26397_5_gram35_right 0 0 4 7 (-42361172280489) true = box26397_5_gram37_right := by decide +kernel

private def box26397_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram37_left.bind (run row26397Orientation.signs 5 0x70b4b074b043b4767642))).map Grid.toRows)
private def box26397_5_gram38_run0 : Option (Grid 12) := box26397_5_gram38_run0Rows.map Grid.ofRows
private theorem box26397_5_gram38_run0_eq : (box26397_5_gram37_left.bind (run row26397Orientation.signs 5 0x70b4b074b043b4767642)) = box26397_5_gram38_run0 := by decide +kernel

private theorem box26397_5_gram38_run : box26397_5_gram37_left.bind (run row26397Orientation.signs 5 0x70b4b074b043b4767642) = box26397_5_gram38_run0 :=
  box26397_5_gram38_run0_eq

private def box26397_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram38_run0 0 0 2 4 (-126933903248142) false).map Grid.toRows)
private def box26397_5_gram38_left : Option (Grid 12) := box26397_5_gram38_leftRows.map Grid.ofRows
private theorem box26397_5_gram38_left_eq : splitChild? row26397Orientation.signs box26397_5_gram38_run0 0 0 2 4 (-126933903248142) false = box26397_5_gram38_left := by decide +kernel

private def box26397_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram38_run0 0 0 2 4 (-126933903248142) true).map Grid.toRows)
private def box26397_5_gram38_right : Option (Grid 12) := box26397_5_gram38_rightRows.map Grid.ofRows
private theorem box26397_5_gram38_right_eq : splitChild? row26397Orientation.signs box26397_5_gram38_run0 0 0 2 4 (-126933903248142) true = box26397_5_gram38_right := by decide +kernel

private def box26397_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram38_left.bind (run row26397Orientation.signs 12 0x61b56593b14063b4b074b0436340b4769674607476426042))).map Grid.toRows)
private def box26397_5_gram39_run0 : Option (Grid 12) := box26397_5_gram39_run0Rows.map Grid.ofRows
private theorem box26397_5_gram39_run0_eq : (box26397_5_gram38_left.bind (run row26397Orientation.signs 12 0x61b56593b14063b4b074b0436340b4769674607476426042)) = box26397_5_gram39_run0 := by decide +kernel

private theorem box26397_5_gram39_run : box26397_5_gram38_left.bind (run row26397Orientation.signs 12 0x61b56593b14063b4b074b0436340b4769674607476426042) = box26397_5_gram39_run0 :=
  box26397_5_gram39_run0_eq

def box26397_5_gram39 : Tree 12 := .close 12 0x61b56593b14063b4b074b0436340b4769674607476426042
private theorem box26397_5_gram39_checked : box26397_5_gram39.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram39_run (by decide +kernel)

private def box26397_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram38_right.bind (run row26397Orientation.signs 32 0xb043b395b9a5ba81a132a253526152a365b1a29761b5b165a7b3659365b1b340b140b16573b463b470b4b04365b1b395b16561b5b9a56593ba8365b1b340b140b165b974b074b9647364a2935293b143b0439072b3406340b476639460949674927460747642))).map Grid.toRows)
private def box26397_5_gram40_run0 : Option (Grid 12) := box26397_5_gram40_run0Rows.map Grid.ofRows
private theorem box26397_5_gram40_run0_eq : (box26397_5_gram38_right.bind (run row26397Orientation.signs 32 0xb043b395b9a5ba81a132a253526152a365b1a29761b5b165a7b3659365b1b340b140b16573b463b470b4b04365b1b395b16561b5b9a56593ba8365b1b340b140b165b974b074b9647364a2935293b143b0439072b3406340b476639460949674927460747642)) = box26397_5_gram40_run0 := by decide +kernel

private def box26397_5_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram40_run0.bind (run row26397Orientation.signs 19 0xb043b395b9a5ba81a132a253526152a365b1a29761b5b165a7b3659365b1b340b140b16573b4))).map Grid.toRows)
private def box26397_5_gram40_run32 : Option (Grid 12) := box26397_5_gram40_run32Rows.map Grid.ofRows
private theorem box26397_5_gram40_run32_eq : (box26397_5_gram40_run0.bind (run row26397Orientation.signs 19 0xb043b395b9a5ba81a132a253526152a365b1a29761b5b165a7b3659365b1b340b140b16573b4)) = box26397_5_gram40_run32 := by decide +kernel

private theorem box26397_5_gram40_run : box26397_5_gram38_right.bind (run row26397Orientation.signs 51 0xb043b395b9a5ba81a132a253526152a365b1a29761b5b165a7b3659365b1b340b140b16573b463b470b4b04365b1b395b16561b5b9a56593ba8365b1b340b140b165b974b074b9647364a2935293b143b0439072b3406340b476639460949674927460747642) = box26397_5_gram40_run32 :=
  run_from_eq row26397Orientation.signs 32 19 0xb043b395b9a5ba81a132a253526152a365b1a29761b5b165a7b3659365b1b340b140b16573b463b470b4b04365b1b395b16561b5b9a56593ba8365b1b340b140b165b974b074b9647364a2935293b143b0439072b3406340b476639460949674927460747642 box26397_5_gram40_run0_eq (box26397_5_gram40_run32_eq)

private def box26397_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram40_run32 0 0 4 7 (-54049981301891) false).map Grid.toRows)
private def box26397_5_gram40_left : Option (Grid 12) := box26397_5_gram40_leftRows.map Grid.ofRows
private theorem box26397_5_gram40_left_eq : splitChild? row26397Orientation.signs box26397_5_gram40_run32 0 0 4 7 (-54049981301891) false = box26397_5_gram40_left := by decide +kernel

private def box26397_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram40_run32 0 0 4 7 (-54049981301891) true).map Grid.toRows)
private def box26397_5_gram40_right : Option (Grid 12) := box26397_5_gram40_rightRows.map Grid.ofRows
private theorem box26397_5_gram40_right_eq : splitChild? row26397Orientation.signs box26397_5_gram40_run32 0 0 4 7 (-54049981301891) true = box26397_5_gram40_right := by decide +kernel

private def box26397_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram40_left.bind (run row26397Orientation.signs 20 0xb9519540b1409140913054105096b476b16560949674b0749074b953764265b150b15461b340b140))).map Grid.toRows)
private def box26397_5_gram41_run0 : Option (Grid 12) := box26397_5_gram41_run0Rows.map Grid.ofRows
private theorem box26397_5_gram41_run0_eq : (box26397_5_gram40_left.bind (run row26397Orientation.signs 20 0xb9519540b1409140913054105096b476b16560949674b0749074b953764265b150b15461b340b140)) = box26397_5_gram41_run0 := by decide +kernel

private theorem box26397_5_gram41_run : box26397_5_gram40_left.bind (run row26397Orientation.signs 20 0xb9519540b1409140913054105096b476b16560949674b0749074b953764265b150b15461b340b140) = box26397_5_gram41_run0 :=
  box26397_5_gram41_run0_eq

def box26397_5_gram41 : Tree 12 := .close 20 0xb9519540b1409140913054105096b476b16560949674b0749074b953764265b150b15461b340b140
private theorem box26397_5_gram41_checked : box26397_5_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram41_run (by decide +kernel)

private def box26397_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram40_right.bind (run row26397Orientation.signs 6 0x90b5b974b074509390727042))).map Grid.toRows)
private def box26397_5_gram42_run0 : Option (Grid 12) := box26397_5_gram42_run0Rows.map Grid.ofRows
private theorem box26397_5_gram42_run0_eq : (box26397_5_gram40_right.bind (run row26397Orientation.signs 6 0x90b5b974b074509390727042)) = box26397_5_gram42_run0 := by decide +kernel

private theorem box26397_5_gram42_run : box26397_5_gram40_right.bind (run row26397Orientation.signs 6 0x90b5b974b074509390727042) = box26397_5_gram42_run0 :=
  box26397_5_gram42_run0_eq

def box26397_5_gram42 : Tree 12 := .close 6 0x90b5b974b074509390727042
private theorem box26397_5_gram42_checked : box26397_5_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box26397_5_gram42_run (by decide +kernel)

def box26397_5_gram40 : Tree 12 := .split 51 0xb043b395b9a5ba81a132a253526152a365b1a29761b5b165a7b3659365b1b340b140b16573b463b470b4b04365b1b395b16561b5b9a56593ba8365b1b340b140b165b974b074b9647364a2935293b143b0439072b3406340b476639460949674927460747642 4 7 (-54049981301891) box26397_5_gram41 box26397_5_gram42
private theorem box26397_5_gram40_checked : box26397_5_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram38_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram40_run box26397_5_gram40_left_eq box26397_5_gram40_right_eq box26397_5_gram41_checked box26397_5_gram42_checked

def box26397_5_gram38 : Tree 12 := .split 5 0x70b4b074b043b4767642 2 4 (-126933903248142) box26397_5_gram39 box26397_5_gram40
private theorem box26397_5_gram38_checked : box26397_5_gram38.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box26397_5_gram38_run box26397_5_gram38_left_eq box26397_5_gram38_right_eq box26397_5_gram39_checked box26397_5_gram40_checked

private def box26397_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram37_right.bind (run row26397Orientation.signs 5 0xb074b043b47692747642))).map Grid.toRows)
private def box26397_5_gram43_run0 : Option (Grid 12) := box26397_5_gram43_run0Rows.map Grid.ofRows
private theorem box26397_5_gram43_run0_eq : (box26397_5_gram37_right.bind (run row26397Orientation.signs 5 0xb074b043b47692747642)) = box26397_5_gram43_run0 := by decide +kernel

private theorem box26397_5_gram43_run : box26397_5_gram37_right.bind (run row26397Orientation.signs 5 0xb074b043b47692747642) = box26397_5_gram43_run0 :=
  box26397_5_gram43_run0_eq

private def box26397_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram43_run0 0 0 2 4 (-126933903248142) false).map Grid.toRows)
private def box26397_5_gram43_left : Option (Grid 12) := box26397_5_gram43_leftRows.map Grid.ofRows
private theorem box26397_5_gram43_left_eq : splitChild? row26397Orientation.signs box26397_5_gram43_run0 0 0 2 4 (-126933903248142) false = box26397_5_gram43_left := by decide +kernel

private def box26397_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram43_run0 0 0 2 4 (-126933903248142) true).map Grid.toRows)
private def box26397_5_gram43_right : Option (Grid 12) := box26397_5_gram43_rightRows.map Grid.ofRows
private theorem box26397_5_gram43_right_eq : splitChild? row26397Orientation.signs box26397_5_gram43_run0 0 0 2 4 (-126933903248142) true = box26397_5_gram43_right := by decide +kernel

private def box26397_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram43_left.bind (run row26397Orientation.signs 25 0xb09590b4b09495b3b953b04350b1b940b340b140b3a8b9a5b165b974b0745093ba83ba53b0439072b340b476927476427042))).map Grid.toRows)
private def box26397_5_gram44_run0 : Option (Grid 12) := box26397_5_gram44_run0Rows.map Grid.ofRows
private theorem box26397_5_gram44_run0_eq : (box26397_5_gram43_left.bind (run row26397Orientation.signs 25 0xb09590b4b09495b3b953b04350b1b940b340b140b3a8b9a5b165b974b0745093ba83ba53b0439072b340b476927476427042)) = box26397_5_gram44_run0 := by decide +kernel

private theorem box26397_5_gram44_run : box26397_5_gram43_left.bind (run row26397Orientation.signs 25 0xb09590b4b09495b3b953b04350b1b940b340b140b3a8b9a5b165b974b0745093ba83ba53b0439072b340b476927476427042) = box26397_5_gram44_run0 :=
  box26397_5_gram44_run0_eq

def box26397_5_gram44 : Tree 12 := .close 25 0xb09590b4b09495b3b953b04350b1b940b340b140b3a8b9a5b165b974b0745093ba83ba53b0439072b340b476927476427042
private theorem box26397_5_gram44_checked : box26397_5_gram44.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram44_run (by decide +kernel)

private def box26397_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram43_right.bind (run row26397Orientation.signs 15 0xb953954154b0b940b34091409130b476b074b96450939072964276427042))).map Grid.toRows)
private def box26397_5_gram45_run0 : Option (Grid 12) := box26397_5_gram45_run0Rows.map Grid.ofRows
private theorem box26397_5_gram45_run0_eq : (box26397_5_gram43_right.bind (run row26397Orientation.signs 15 0xb953954154b0b940b34091409130b476b074b96450939072964276427042)) = box26397_5_gram45_run0 := by decide +kernel

private theorem box26397_5_gram45_run : box26397_5_gram43_right.bind (run row26397Orientation.signs 15 0xb953954154b0b940b34091409130b476b074b96450939072964276427042) = box26397_5_gram45_run0 :=
  box26397_5_gram45_run0_eq

def box26397_5_gram45 : Tree 12 := .close 15 0xb953954154b0b940b34091409130b476b074b96450939072964276427042
private theorem box26397_5_gram45_checked : box26397_5_gram45.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box26397_5_gram45_run (by decide +kernel)

def box26397_5_gram43 : Tree 12 := .split 5 0xb074b043b47692747642 2 4 (-126933903248142) box26397_5_gram44 box26397_5_gram45
private theorem box26397_5_gram43_checked : box26397_5_gram43.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram43_run box26397_5_gram43_left_eq box26397_5_gram43_right_eq box26397_5_gram44_checked box26397_5_gram45_checked

def box26397_5_gram37 : Tree 12 := .split 0 0x0 4 7 (-42361172280489) box26397_5_gram38 box26397_5_gram43
private theorem box26397_5_gram37_checked : box26397_5_gram37.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram37_run box26397_5_gram37_left_eq box26397_5_gram37_right_eq box26397_5_gram38_checked box26397_5_gram43_checked

def box26397_5_gram35 : Tree 12 := .split 0 0x0 2 4 (-145818903172756) box26397_5_gram36 box26397_5_gram37
private theorem box26397_5_gram35_checked : box26397_5_gram35.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram35_run box26397_5_gram35_left_eq box26397_5_gram35_right_eq box26397_5_gram36_checked box26397_5_gram37_checked

def box26397_5_gram23 : Tree 12 := .split 2 0x32402140 4 7 (-65738790323292) box26397_5_gram24 box26397_5_gram35
private theorem box26397_5_gram23_checked : box26397_5_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box26397_5_gram23_run box26397_5_gram23_left_eq box26397_5_gram23_right_eq box26397_5_gram24_checked box26397_5_gram35_checked

private theorem box26397_5_gram46_run : box26397_5_gram22_right.bind (run row26397Orientation.signs 0 0x0) = box26397_5_gram22_right :=
  run_from_zero row26397Orientation.signs 0 box26397_5_gram22_right

private def box26397_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram22_right 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box26397_5_gram46_left : Option (Grid 12) := box26397_5_gram46_leftRows.map Grid.ofRows
private theorem box26397_5_gram46_left_eq : splitChild? row26397Orientation.signs box26397_5_gram22_right 0 0 4 7 (-65738790323292) false = box26397_5_gram46_left := by decide +kernel

private def box26397_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram22_right 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box26397_5_gram46_right : Option (Grid 12) := box26397_5_gram46_rightRows.map Grid.ofRows
private theorem box26397_5_gram46_right_eq : splitChild? row26397Orientation.signs box26397_5_gram22_right 0 0 4 7 (-65738790323292) true = box26397_5_gram46_right := by decide +kernel

private theorem box26397_5_gram47_run : box26397_5_gram46_left.bind (run row26397Orientation.signs 0 0x0) = box26397_5_gram46_left :=
  run_from_zero row26397Orientation.signs 0 box26397_5_gram46_left

private def box26397_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram46_left 0 0 2 4 (-63516228780607) false).map Grid.toRows)
private def box26397_5_gram47_left : Option (Grid 12) := box26397_5_gram47_leftRows.map Grid.ofRows
private theorem box26397_5_gram47_left_eq : splitChild? row26397Orientation.signs box26397_5_gram46_left 0 0 2 4 (-63516228780607) false = box26397_5_gram47_left := by decide +kernel

private def box26397_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram46_left 0 0 2 4 (-63516228780607) true).map Grid.toRows)
private def box26397_5_gram47_right : Option (Grid 12) := box26397_5_gram47_rightRows.map Grid.ofRows
private theorem box26397_5_gram47_right_eq : splitChild? row26397Orientation.signs box26397_5_gram46_left 0 0 2 4 (-63516228780607) true = box26397_5_gram47_right := by decide +kernel

private theorem box26397_5_gram48_run : box26397_5_gram47_left.bind (run row26397Orientation.signs 0 0x0) = box26397_5_gram47_left :=
  run_from_zero row26397Orientation.signs 0 box26397_5_gram47_left

private def box26397_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram47_left 0 0 4 7 (-89116408366095) false).map Grid.toRows)
private def box26397_5_gram48_left : Option (Grid 12) := box26397_5_gram48_leftRows.map Grid.ofRows
private theorem box26397_5_gram48_left_eq : splitChild? row26397Orientation.signs box26397_5_gram47_left 0 0 4 7 (-89116408366095) false = box26397_5_gram48_left := by decide +kernel

private def box26397_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram47_left 0 0 4 7 (-89116408366095) true).map Grid.toRows)
private def box26397_5_gram48_right : Option (Grid 12) := box26397_5_gram48_rightRows.map Grid.ofRows
private theorem box26397_5_gram48_right_eq : splitChild? row26397Orientation.signs box26397_5_gram47_left 0 0 4 7 (-89116408366095) true = box26397_5_gram48_right := by decide +kernel

private def box26397_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram48_left.bind (run row26397Orientation.signs 4 0x9064967492747642))).map Grid.toRows)
private def box26397_5_gram49_run0 : Option (Grid 12) := box26397_5_gram49_run0Rows.map Grid.ofRows
private theorem box26397_5_gram49_run0_eq : (box26397_5_gram48_left.bind (run row26397Orientation.signs 4 0x9064967492747642)) = box26397_5_gram49_run0 := by decide +kernel

private theorem box26397_5_gram49_run : box26397_5_gram48_left.bind (run row26397Orientation.signs 4 0x9064967492747642) = box26397_5_gram49_run0 :=
  box26397_5_gram49_run0_eq

private def box26397_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram49_run0 0 0 2 4 (-85782566052068) false).map Grid.toRows)
private def box26397_5_gram49_left : Option (Grid 12) := box26397_5_gram49_leftRows.map Grid.ofRows
private theorem box26397_5_gram49_left_eq : splitChild? row26397Orientation.signs box26397_5_gram49_run0 0 0 2 4 (-85782566052068) false = box26397_5_gram49_left := by decide +kernel

private def box26397_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram49_run0 0 0 2 4 (-85782566052068) true).map Grid.toRows)
private def box26397_5_gram49_right : Option (Grid 12) := box26397_5_gram49_rightRows.map Grid.ofRows
private theorem box26397_5_gram49_right_eq : splitChild? row26397Orientation.signs box26397_5_gram49_run0 0 0 2 4 (-85782566052068) true = box26397_5_gram49_right := by decide +kernel

private def box26397_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram49_left.bind (run row26397Orientation.signs 32 0x40b8b49780b6b096b476b9a5b0955093ba73b9629042604295328671b4718471b271b951502196407340924032409140714021402130732071203210b16521949274b0749074916465935293607276427042742070949674706460927642904232402140))).map Grid.toRows)
private def box26397_5_gram50_run0 : Option (Grid 12) := box26397_5_gram50_run0Rows.map Grid.ofRows
private theorem box26397_5_gram50_run0_eq : (box26397_5_gram49_left.bind (run row26397Orientation.signs 32 0x40b8b49780b6b096b476b9a5b0955093ba73b9629042604295328671b4718471b271b951502196407340924032409140714021402130732071203210b16521949274b0749074916465935293607276427042742070949674706460927642904232402140)) = box26397_5_gram50_run0 := by decide +kernel

private def box26397_5_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram50_run0.bind (run row26397Orientation.signs 18 0x40b8b49780b6b096b476b9a5b0955093ba73b9629042604295328671b4718471b271b951))).map Grid.toRows)
private def box26397_5_gram50_run32 : Option (Grid 12) := box26397_5_gram50_run32Rows.map Grid.ofRows
private theorem box26397_5_gram50_run32_eq : (box26397_5_gram50_run0.bind (run row26397Orientation.signs 18 0x40b8b49780b6b096b476b9a5b0955093ba73b9629042604295328671b4718471b271b951)) = box26397_5_gram50_run32 := by decide +kernel

private theorem box26397_5_gram50_run : box26397_5_gram49_left.bind (run row26397Orientation.signs 50 0x40b8b49780b6b096b476b9a5b0955093ba73b9629042604295328671b4718471b271b951502196407340924032409140714021402130732071203210b16521949274b0749074916465935293607276427042742070949674706460927642904232402140) = box26397_5_gram50_run32 :=
  run_from_eq row26397Orientation.signs 32 18 0x40b8b49780b6b096b476b9a5b0955093ba73b9629042604295328671b4718471b271b951502196407340924032409140714021402130732071203210b16521949274b0749074916465935293607276427042742070949674706460927642904232402140 box26397_5_gram50_run0_eq (box26397_5_gram50_run32_eq)

def box26397_5_gram50 : Tree 12 := .close 50 0x40b8b49780b6b096b476b9a5b0955093ba73b9629042604295328671b4718471b271b951502196407340924032409140714021402130732071203210b16521949274b0749074916465935293607276427042742070949674706460927642904232402140
private theorem box26397_5_gram50_checked : box26397_5_gram50.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram49_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram50_run (by decide +kernel)

private def box26397_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram49_right.bind (run row26397Orientation.signs 6 0x742070947064609276429042))).map Grid.toRows)
private def box26397_5_gram51_run0 : Option (Grid 12) := box26397_5_gram51_run0Rows.map Grid.ofRows
private theorem box26397_5_gram51_run0_eq : (box26397_5_gram49_right.bind (run row26397Orientation.signs 6 0x742070947064609276429042)) = box26397_5_gram51_run0 := by decide +kernel

private theorem box26397_5_gram51_run : box26397_5_gram49_right.bind (run row26397Orientation.signs 6 0x742070947064609276429042) = box26397_5_gram51_run0 :=
  box26397_5_gram51_run0_eq

def box26397_5_gram51 : Tree 12 := .close 6 0x742070947064609276429042
private theorem box26397_5_gram51_checked : box26397_5_gram51.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram49_right = true :=
  Tree.checkToFrom_close_eq box26397_5_gram51_run (by decide +kernel)

def box26397_5_gram49 : Tree 12 := .split 4 0x9064967492747642 2 4 (-85782566052068) box26397_5_gram50 box26397_5_gram51
private theorem box26397_5_gram49_checked : box26397_5_gram49.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram48_left = true :=
  Tree.checkToFrom_split_eq box26397_5_gram49_run box26397_5_gram49_left_eq box26397_5_gram49_right_eq box26397_5_gram50_checked box26397_5_gram51_checked

private def box26397_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram48_right.bind (run row26397Orientation.signs 4 0x6094967492747642))).map Grid.toRows)
private def box26397_5_gram52_run0 : Option (Grid 12) := box26397_5_gram52_run0Rows.map Grid.ofRows
private theorem box26397_5_gram52_run0_eq : (box26397_5_gram48_right.bind (run row26397Orientation.signs 4 0x6094967492747642)) = box26397_5_gram52_run0 := by decide +kernel

private theorem box26397_5_gram52_run : box26397_5_gram48_right.bind (run row26397Orientation.signs 4 0x6094967492747642) = box26397_5_gram52_run0 :=
  box26397_5_gram52_run0_eq

private def box26397_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram52_run0 0 0 2 4 (-85782566052068) false).map Grid.toRows)
private def box26397_5_gram52_left : Option (Grid 12) := box26397_5_gram52_leftRows.map Grid.ofRows
private theorem box26397_5_gram52_left_eq : splitChild? row26397Orientation.signs box26397_5_gram52_run0 0 0 2 4 (-85782566052068) false = box26397_5_gram52_left := by decide +kernel

private def box26397_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram52_run0 0 0 2 4 (-85782566052068) true).map Grid.toRows)
private def box26397_5_gram52_right : Option (Grid 12) := box26397_5_gram52_rightRows.map Grid.ofRows
private theorem box26397_5_gram52_right_eq : splitChild? row26397Orientation.signs box26397_5_gram52_run0 0 0 2 4 (-85782566052068) true = box26397_5_gram52_right := by decide +kernel

private def box26397_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram52_left.bind (run row26397Orientation.signs 6 0x742070646092927476429042))).map Grid.toRows)
private def box26397_5_gram53_run0 : Option (Grid 12) := box26397_5_gram53_run0Rows.map Grid.ofRows
private theorem box26397_5_gram53_run0_eq : (box26397_5_gram52_left.bind (run row26397Orientation.signs 6 0x742070646092927476429042)) = box26397_5_gram53_run0 := by decide +kernel

private theorem box26397_5_gram53_run : box26397_5_gram52_left.bind (run row26397Orientation.signs 6 0x742070646092927476429042) = box26397_5_gram53_run0 :=
  box26397_5_gram53_run0_eq

def box26397_5_gram53 : Tree 12 := .close 6 0x742070646092927476429042
private theorem box26397_5_gram53_checked : box26397_5_gram53.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram52_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram53_run (by decide +kernel)

private def box26397_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram52_right.bind (run row26397Orientation.signs 4 0x9072706290427042))).map Grid.toRows)
private def box26397_5_gram54_run0 : Option (Grid 12) := box26397_5_gram54_run0Rows.map Grid.ofRows
private theorem box26397_5_gram54_run0_eq : (box26397_5_gram52_right.bind (run row26397Orientation.signs 4 0x9072706290427042)) = box26397_5_gram54_run0 := by decide +kernel

private theorem box26397_5_gram54_run : box26397_5_gram52_right.bind (run row26397Orientation.signs 4 0x9072706290427042) = box26397_5_gram54_run0 :=
  box26397_5_gram54_run0_eq

def box26397_5_gram54 : Tree 12 := .close 4 0x9072706290427042
private theorem box26397_5_gram54_checked : box26397_5_gram54.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram52_right = true :=
  Tree.checkToFrom_close_eq box26397_5_gram54_run (by decide +kernel)

def box26397_5_gram52 : Tree 12 := .split 4 0x6094967492747642 2 4 (-85782566052068) box26397_5_gram53 box26397_5_gram54
private theorem box26397_5_gram52_checked : box26397_5_gram52.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram48_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram52_run box26397_5_gram52_left_eq box26397_5_gram52_right_eq box26397_5_gram53_checked box26397_5_gram54_checked

def box26397_5_gram48 : Tree 12 := .split 0 0x0 4 7 (-89116408366095) box26397_5_gram49 box26397_5_gram52
private theorem box26397_5_gram48_checked : box26397_5_gram48.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram47_left = true :=
  Tree.checkToFrom_split_eq box26397_5_gram48_run box26397_5_gram48_left_eq box26397_5_gram48_right_eq box26397_5_gram49_checked box26397_5_gram52_checked

private def box26397_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram47_right.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_5_gram55_run0 : Option (Grid 12) := box26397_5_gram55_run0Rows.map Grid.ofRows
private theorem box26397_5_gram55_run0_eq : (box26397_5_gram47_right.bind (run row26397Orientation.signs 1 0x9274)) = box26397_5_gram55_run0 := by decide +kernel

private theorem box26397_5_gram55_run : box26397_5_gram47_right.bind (run row26397Orientation.signs 1 0x9274) = box26397_5_gram55_run0 :=
  box26397_5_gram55_run0_eq

private def box26397_5_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram55_run0 0 0 4 7 (-89116408366095) false).map Grid.toRows)
private def box26397_5_gram55_left : Option (Grid 12) := box26397_5_gram55_leftRows.map Grid.ofRows
private theorem box26397_5_gram55_left_eq : splitChild? row26397Orientation.signs box26397_5_gram55_run0 0 0 4 7 (-89116408366095) false = box26397_5_gram55_left := by decide +kernel

private def box26397_5_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram55_run0 0 0 4 7 (-89116408366095) true).map Grid.toRows)
private def box26397_5_gram55_right : Option (Grid 12) := box26397_5_gram55_rightRows.map Grid.ofRows
private theorem box26397_5_gram55_right_eq : splitChild? row26397Orientation.signs box26397_5_gram55_run0 0 0 4 7 (-89116408366095) true = box26397_5_gram55_right := by decide +kernel

private def box26397_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram55_left.bind (run row26397Orientation.signs 12 0x214021302194913232902160914090629042967492747642))).map Grid.toRows)
private def box26397_5_gram56_run0 : Option (Grid 12) := box26397_5_gram56_run0Rows.map Grid.ofRows
private theorem box26397_5_gram56_run0_eq : (box26397_5_gram55_left.bind (run row26397Orientation.signs 12 0x214021302194913232902160914090629042967492747642)) = box26397_5_gram56_run0 := by decide +kernel

private theorem box26397_5_gram56_run : box26397_5_gram55_left.bind (run row26397Orientation.signs 12 0x214021302194913232902160914090629042967492747642) = box26397_5_gram56_run0 :=
  box26397_5_gram56_run0_eq

def box26397_5_gram56 : Tree 12 := .close 12 0x214021302194913232902160914090629042967492747642
private theorem box26397_5_gram56_checked : box26397_5_gram56.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram55_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram56_run (by decide +kernel)

private def box26397_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram55_right.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_5_gram57_run0 : Option (Grid 12) := box26397_5_gram57_run0Rows.map Grid.ofRows
private theorem box26397_5_gram57_run0_eq : (box26397_5_gram55_right.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_5_gram57_run0 := by decide +kernel

private theorem box26397_5_gram57_run : box26397_5_gram55_right.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_5_gram57_run0 :=
  box26397_5_gram57_run0_eq

def box26397_5_gram57 : Tree 12 := .close 3 0x907490727042
private theorem box26397_5_gram57_checked : box26397_5_gram57.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram55_right = true :=
  Tree.checkToFrom_close_eq box26397_5_gram57_run (by decide +kernel)

def box26397_5_gram55 : Tree 12 := .split 1 0x9274 4 7 (-89116408366095) box26397_5_gram56 box26397_5_gram57
private theorem box26397_5_gram55_checked : box26397_5_gram55.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram47_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram55_run box26397_5_gram55_left_eq box26397_5_gram55_right_eq box26397_5_gram56_checked box26397_5_gram57_checked

def box26397_5_gram47 : Tree 12 := .split 0 0x0 2 4 (-63516228780607) box26397_5_gram48 box26397_5_gram55
private theorem box26397_5_gram47_checked : box26397_5_gram47.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram46_left = true :=
  Tree.checkToFrom_split_eq box26397_5_gram47_run box26397_5_gram47_left_eq box26397_5_gram47_right_eq box26397_5_gram48_checked box26397_5_gram55_checked

private theorem box26397_5_gram58_run : box26397_5_gram46_right.bind (run row26397Orientation.signs 0 0x0) = box26397_5_gram46_right :=
  run_from_zero row26397Orientation.signs 0 box26397_5_gram46_right

private def box26397_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram46_right 0 0 2 4 (-63516228780607) false).map Grid.toRows)
private def box26397_5_gram58_left : Option (Grid 12) := box26397_5_gram58_leftRows.map Grid.ofRows
private theorem box26397_5_gram58_left_eq : splitChild? row26397Orientation.signs box26397_5_gram46_right 0 0 2 4 (-63516228780607) false = box26397_5_gram58_left := by decide +kernel

private def box26397_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram46_right 0 0 2 4 (-63516228780607) true).map Grid.toRows)
private def box26397_5_gram58_right : Option (Grid 12) := box26397_5_gram58_rightRows.map Grid.ofRows
private theorem box26397_5_gram58_right_eq : splitChild? row26397Orientation.signs box26397_5_gram46_right 0 0 2 4 (-63516228780607) true = box26397_5_gram58_right := by decide +kernel

private theorem box26397_5_gram59_run : box26397_5_gram58_left.bind (run row26397Orientation.signs 0 0x0) = box26397_5_gram58_left :=
  run_from_zero row26397Orientation.signs 0 box26397_5_gram58_left

private def box26397_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram58_left 0 0 4 7 (-42361172280489) false).map Grid.toRows)
private def box26397_5_gram59_left : Option (Grid 12) := box26397_5_gram59_leftRows.map Grid.ofRows
private theorem box26397_5_gram59_left_eq : splitChild? row26397Orientation.signs box26397_5_gram58_left 0 0 4 7 (-42361172280489) false = box26397_5_gram59_left := by decide +kernel

private def box26397_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram58_left 0 0 4 7 (-42361172280489) true).map Grid.toRows)
private def box26397_5_gram59_right : Option (Grid 12) := box26397_5_gram59_rightRows.map Grid.ofRows
private theorem box26397_5_gram59_right_eq : splitChild? row26397Orientation.signs box26397_5_gram58_left 0 0 4 7 (-42361172280489) true = box26397_5_gram59_right := by decide +kernel

private def box26397_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram59_left.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_5_gram60_run0 : Option (Grid 12) := box26397_5_gram60_run0Rows.map Grid.ofRows
private theorem box26397_5_gram60_run0_eq : (box26397_5_gram59_left.bind (run row26397Orientation.signs 1 0x9274)) = box26397_5_gram60_run0 := by decide +kernel

private theorem box26397_5_gram60_run : box26397_5_gram59_left.bind (run row26397Orientation.signs 1 0x9274) = box26397_5_gram60_run0 :=
  box26397_5_gram60_run0_eq

private def box26397_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram60_run0 0 0 2 4 (-85782566052068) false).map Grid.toRows)
private def box26397_5_gram60_left : Option (Grid 12) := box26397_5_gram60_leftRows.map Grid.ofRows
private theorem box26397_5_gram60_left_eq : splitChild? row26397Orientation.signs box26397_5_gram60_run0 0 0 2 4 (-85782566052068) false = box26397_5_gram60_left := by decide +kernel

private def box26397_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_5_gram60_run0 0 0 2 4 (-85782566052068) true).map Grid.toRows)
private def box26397_5_gram60_right : Option (Grid 12) := box26397_5_gram60_rightRows.map Grid.ofRows
private theorem box26397_5_gram60_right_eq : splitChild? row26397Orientation.signs box26397_5_gram60_run0 0 0 2 4 (-85782566052068) true = box26397_5_gram60_right := by decide +kernel

private def box26397_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram60_left.bind (run row26397Orientation.signs 3 0x709490727042))).map Grid.toRows)
private def box26397_5_gram61_run0 : Option (Grid 12) := box26397_5_gram61_run0Rows.map Grid.ofRows
private theorem box26397_5_gram61_run0_eq : (box26397_5_gram60_left.bind (run row26397Orientation.signs 3 0x709490727042)) = box26397_5_gram61_run0 := by decide +kernel

private theorem box26397_5_gram61_run : box26397_5_gram60_left.bind (run row26397Orientation.signs 3 0x709490727042) = box26397_5_gram61_run0 :=
  box26397_5_gram61_run0_eq

def box26397_5_gram61 : Tree 12 := .close 3 0x709490727042
private theorem box26397_5_gram61_checked : box26397_5_gram61.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram60_left = true :=
  Tree.checkToFrom_close_eq box26397_5_gram61_run (by decide +kernel)

private def box26397_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram60_right.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_5_gram62_run0 : Option (Grid 12) := box26397_5_gram62_run0Rows.map Grid.ofRows
private theorem box26397_5_gram62_run0_eq : (box26397_5_gram60_right.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_5_gram62_run0 := by decide +kernel

private theorem box26397_5_gram62_run : box26397_5_gram60_right.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_5_gram62_run0 :=
  box26397_5_gram62_run0_eq

def box26397_5_gram62 : Tree 12 := .close 3 0x907490727042
private theorem box26397_5_gram62_checked : box26397_5_gram62.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram60_right = true :=
  Tree.checkToFrom_close_eq box26397_5_gram62_run (by decide +kernel)

def box26397_5_gram60 : Tree 12 := .split 1 0x9274 2 4 (-85782566052068) box26397_5_gram61 box26397_5_gram62
private theorem box26397_5_gram60_checked : box26397_5_gram60.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box26397_5_gram60_run box26397_5_gram60_left_eq box26397_5_gram60_right_eq box26397_5_gram61_checked box26397_5_gram62_checked

private def box26397_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram59_right.bind (run row26397Orientation.signs 32 0xa176a6b5a1b561b56594b174a7b3a6b396b3b9a3ba83ba5365b154717531b340634075a971b8b187a784b974b174b0748471734171b8b476b176b7817621714071202160607476427042))).map Grid.toRows)
private def box26397_5_gram63_run0 : Option (Grid 12) := box26397_5_gram63_run0Rows.map Grid.ofRows
private theorem box26397_5_gram63_run0_eq : (box26397_5_gram59_right.bind (run row26397Orientation.signs 32 0xa176a6b5a1b561b56594b174a7b3a6b396b3b9a3ba83ba5365b154717531b340634075a971b8b187a784b974b174b0748471734171b8b476b176b7817621714071202160607476427042)) = box26397_5_gram63_run0 := by decide +kernel

private def box26397_5_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram63_run0.bind (run row26397Orientation.signs 5 0xa176a6b5a1b561b56594))).map Grid.toRows)
private def box26397_5_gram63_run32 : Option (Grid 12) := box26397_5_gram63_run32Rows.map Grid.ofRows
private theorem box26397_5_gram63_run32_eq : (box26397_5_gram63_run0.bind (run row26397Orientation.signs 5 0xa176a6b5a1b561b56594)) = box26397_5_gram63_run32 := by decide +kernel

private theorem box26397_5_gram63_run : box26397_5_gram59_right.bind (run row26397Orientation.signs 37 0xa176a6b5a1b561b56594b174a7b3a6b396b3b9a3ba83ba5365b154717531b340634075a971b8b187a784b974b174b0748471734171b8b476b176b7817621714071202160607476427042) = box26397_5_gram63_run32 :=
  run_from_eq row26397Orientation.signs 32 5 0xa176a6b5a1b561b56594b174a7b3a6b396b3b9a3ba83ba5365b154717531b340634075a971b8b187a784b974b174b0748471734171b8b476b176b7817621714071202160607476427042 box26397_5_gram63_run0_eq (box26397_5_gram63_run32_eq)

def box26397_5_gram63 : Tree 12 := .close 37 0xa176a6b5a1b561b56594b174a7b3a6b396b3b9a3ba83ba5365b154717531b340634075a971b8b187a784b974b174b0748471734171b8b476b176b7817621714071202160607476427042
private theorem box26397_5_gram63_checked : box26397_5_gram63.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram59_right = true :=
  Tree.checkToFrom_close_eq box26397_5_gram63_run (by decide +kernel)

def box26397_5_gram59 : Tree 12 := .split 0 0x0 4 7 (-42361172280489) box26397_5_gram60 box26397_5_gram63
private theorem box26397_5_gram59_checked : box26397_5_gram59.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram58_left = true :=
  Tree.checkToFrom_split_eq box26397_5_gram59_run box26397_5_gram59_left_eq box26397_5_gram59_right_eq box26397_5_gram60_checked box26397_5_gram63_checked

private def box26397_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_5_gram58_right.bind (run row26397Orientation.signs 9 0x324042303210217432707140713073207042))).map Grid.toRows)
private def box26397_5_gram64_run0 : Option (Grid 12) := box26397_5_gram64_run0Rows.map Grid.ofRows
private theorem box26397_5_gram64_run0_eq : (box26397_5_gram58_right.bind (run row26397Orientation.signs 9 0x324042303210217432707140713073207042)) = box26397_5_gram64_run0 := by decide +kernel

private theorem box26397_5_gram64_run : box26397_5_gram58_right.bind (run row26397Orientation.signs 9 0x324042303210217432707140713073207042) = box26397_5_gram64_run0 :=
  box26397_5_gram64_run0_eq

def box26397_5_gram64 : Tree 12 := .close 9 0x324042303210217432707140713073207042
private theorem box26397_5_gram64_checked : box26397_5_gram64.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram58_right = true :=
  Tree.checkToFrom_close_eq box26397_5_gram64_run (by decide +kernel)

def box26397_5_gram58 : Tree 12 := .split 0 0x0 2 4 (-63516228780607) box26397_5_gram59 box26397_5_gram64
private theorem box26397_5_gram58_checked : box26397_5_gram58.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram46_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram58_run box26397_5_gram58_left_eq box26397_5_gram58_right_eq box26397_5_gram59_checked box26397_5_gram64_checked

def box26397_5_gram46 : Tree 12 := .split 0 0x0 4 7 (-65738790323292) box26397_5_gram47 box26397_5_gram58
private theorem box26397_5_gram46_checked : box26397_5_gram46.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram46_run box26397_5_gram46_left_eq box26397_5_gram46_right_eq box26397_5_gram47_checked box26397_5_gram58_checked

def box26397_5_gram22 : Tree 12 := .split 0 0x0 2 4 (-108048903323528) box26397_5_gram23 box26397_5_gram46
private theorem box26397_5_gram22_checked : box26397_5_gram22.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box26397_5_gram22_run box26397_5_gram22_left_eq box26397_5_gram22_right_eq box26397_5_gram23_checked box26397_5_gram46_checked

def box26397_5_gram0 : Tree 12 := .split 7 0x321095a3a04390435261b0616031 4 7 (-112494026408898) box26397_5_gram1 box26397_5_gram22
private theorem box26397_5_gram0_checked : box26397_5_gram0.checkToFrom row26397Orientation.signs (fun _ => false) box26397_5_start = true :=
  Tree.checkToFrom_split_eq box26397_5_gram0_run box26397_5_gram0_left_eq box26397_5_gram0_right_eq box26397_5_gram1_checked box26397_5_gram22_checked

def box26397_5 : CoherenceTree 12 := .box box26397_5_gram0

theorem box26397_5_checked : box26397_5.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26397Pattern) (s := row26397Orientation.signs) (cuts := row26397Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box26397_5_gram0)
    box26397_5_start_eq box26397_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
