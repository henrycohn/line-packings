module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box10.Bounds

/-! # Gram checks for row 30327 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30327_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram0_left.bind (run row30327Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30327_10_gram1_run0 : Option (Grid 12) := box30327_10_gram1_run0Rows.map Grid.ofRows
private theorem box30327_10_gram1_run0_eq : (box30327_10_gram0_left.bind (run row30327Orientation.signs 2 0x31202150)) = box30327_10_gram1_run0 := by decide +kernel

private theorem box30327_10_gram1_run : box30327_10_gram0_left.bind (run row30327Orientation.signs 2 0x31202150) = box30327_10_gram1_run0 :=
  box30327_10_gram1_run0_eq

private def box30327_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram1_run0 0 0 0 8 (116128698489512) false).map Grid.toRows)
private def box30327_10_gram1_left : Option (Grid 12) := box30327_10_gram1_leftRows.map Grid.ofRows
private theorem box30327_10_gram1_left_eq : splitChild? row30327Orientation.signs box30327_10_gram1_run0 0 0 0 8 (116128698489512) false = box30327_10_gram1_left := by decide +kernel

private def box30327_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram1_run0 0 0 0 8 (116128698489512) true).map Grid.toRows)
private def box30327_10_gram1_right : Option (Grid 12) := box30327_10_gram1_rightRows.map Grid.ofRows
private theorem box30327_10_gram1_right_eq : splitChild? row30327Orientation.signs box30327_10_gram1_run0 0 0 0 8 (116128698489512) true = box30327_10_gram1_right := by decide +kernel

private def box30327_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram1_left.bind (run row30327Orientation.signs 22 0x81308120312032a8a3b58053215053208210321080535082215053208210321081baa1855082318081208210))).map Grid.toRows)
private def box30327_10_gram2_run0 : Option (Grid 12) := box30327_10_gram2_run0Rows.map Grid.ofRows
private theorem box30327_10_gram2_run0_eq : (box30327_10_gram1_left.bind (run row30327Orientation.signs 22 0x81308120312032a8a3b58053215053208210321080535082215053208210321081baa1855082318081208210)) = box30327_10_gram2_run0 := by decide +kernel

private theorem box30327_10_gram2_run : box30327_10_gram1_left.bind (run row30327Orientation.signs 22 0x81308120312032a8a3b58053215053208210321080535082215053208210321081baa1855082318081208210) = box30327_10_gram2_run0 :=
  box30327_10_gram2_run0_eq

def box30327_10_gram2 : Tree 12 := .close 22 0x81308120312032a8a3b58053215053208210321080535082215053208210321081baa1855082318081208210
private theorem box30327_10_gram2_checked : box30327_10_gram2.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box30327_10_gram2_run (by decide +kernel)

private theorem box30327_10_gram3_run : box30327_10_gram1_right.bind (run row30327Orientation.signs 0 0x0) = box30327_10_gram1_right :=
  run_from_zero row30327Orientation.signs 0 box30327_10_gram1_right

private def box30327_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram1_right 0 0 0 5 (70267208676881) false).map Grid.toRows)
private def box30327_10_gram3_left : Option (Grid 12) := box30327_10_gram3_leftRows.map Grid.ofRows
private theorem box30327_10_gram3_left_eq : splitChild? row30327Orientation.signs box30327_10_gram1_right 0 0 0 5 (70267208676881) false = box30327_10_gram3_left := by decide +kernel

private def box30327_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram1_right 0 0 0 5 (70267208676881) true).map Grid.toRows)
private def box30327_10_gram3_right : Option (Grid 12) := box30327_10_gram3_rightRows.map Grid.ofRows
private theorem box30327_10_gram3_right_eq : splitChild? row30327Orientation.signs box30327_10_gram1_right 0 0 0 5 (70267208676881) true = box30327_10_gram3_right := by decide +kernel

private def box30327_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram3_left.bind (run row30327Orientation.signs 7 0x8530532032108053502121505310))).map Grid.toRows)
private def box30327_10_gram4_run0 : Option (Grid 12) := box30327_10_gram4_run0Rows.map Grid.ofRows
private theorem box30327_10_gram4_run0_eq : (box30327_10_gram3_left.bind (run row30327Orientation.signs 7 0x8530532032108053502121505310)) = box30327_10_gram4_run0 := by decide +kernel

private theorem box30327_10_gram4_run : box30327_10_gram3_left.bind (run row30327Orientation.signs 7 0x8530532032108053502121505310) = box30327_10_gram4_run0 :=
  box30327_10_gram4_run0_eq

def box30327_10_gram4 : Tree 12 := .close 7 0x8530532032108053502121505310
private theorem box30327_10_gram4_checked : box30327_10_gram4.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box30327_10_gram4_run (by decide +kernel)

private def box30327_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram3_right.bind (run row30327Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30327_10_gram5_run0 : Option (Grid 12) := box30327_10_gram5_run0Rows.map Grid.ofRows
private theorem box30327_10_gram5_run0_eq : (box30327_10_gram3_right.bind (run row30327Orientation.signs 2 0x32102150)) = box30327_10_gram5_run0 := by decide +kernel

private theorem box30327_10_gram5_run : box30327_10_gram3_right.bind (run row30327Orientation.signs 2 0x32102150) = box30327_10_gram5_run0 :=
  box30327_10_gram5_run0_eq

private def box30327_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram5_run0 0 0 0 8 (161990188302143) false).map Grid.toRows)
private def box30327_10_gram5_left : Option (Grid 12) := box30327_10_gram5_leftRows.map Grid.ofRows
private theorem box30327_10_gram5_left_eq : splitChild? row30327Orientation.signs box30327_10_gram5_run0 0 0 0 8 (161990188302143) false = box30327_10_gram5_left := by decide +kernel

private def box30327_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram5_run0 0 0 0 8 (161990188302143) true).map Grid.toRows)
private def box30327_10_gram5_right : Option (Grid 12) := box30327_10_gram5_rightRows.map Grid.ofRows
private theorem box30327_10_gram5_right_eq : splitChild? row30327Orientation.signs box30327_10_gram5_run0 0 0 0 8 (161990188302143) true = box30327_10_gram5_right := by decide +kernel

private def box30327_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram5_left.bind (run row30327Orientation.signs 9 0x305232515380318081505083805353103180))).map Grid.toRows)
private def box30327_10_gram6_run0 : Option (Grid 12) := box30327_10_gram6_run0Rows.map Grid.ofRows
private theorem box30327_10_gram6_run0_eq : (box30327_10_gram5_left.bind (run row30327Orientation.signs 9 0x305232515380318081505083805353103180)) = box30327_10_gram6_run0 := by decide +kernel

private theorem box30327_10_gram6_run : box30327_10_gram5_left.bind (run row30327Orientation.signs 9 0x305232515380318081505083805353103180) = box30327_10_gram6_run0 :=
  box30327_10_gram6_run0_eq

def box30327_10_gram6 : Tree 12 := .close 9 0x305232515380318081505083805353103180
private theorem box30327_10_gram6_checked : box30327_10_gram6.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box30327_10_gram6_run (by decide +kernel)

private def box30327_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram5_right.bind (run row30327Orientation.signs 2 0x31808130))).map Grid.toRows)
private def box30327_10_gram7_run0 : Option (Grid 12) := box30327_10_gram7_run0Rows.map Grid.ofRows
private theorem box30327_10_gram7_run0_eq : (box30327_10_gram5_right.bind (run row30327Orientation.signs 2 0x31808130)) = box30327_10_gram7_run0 := by decide +kernel

private theorem box30327_10_gram7_run : box30327_10_gram5_right.bind (run row30327Orientation.signs 2 0x31808130) = box30327_10_gram7_run0 :=
  box30327_10_gram7_run0_eq

private def box30327_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram7_run0 0 0 0 5 (93197953583196) false).map Grid.toRows)
private def box30327_10_gram7_left : Option (Grid 12) := box30327_10_gram7_leftRows.map Grid.ofRows
private theorem box30327_10_gram7_left_eq : splitChild? row30327Orientation.signs box30327_10_gram7_run0 0 0 0 5 (93197953583196) false = box30327_10_gram7_left := by decide +kernel

private def box30327_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram7_run0 0 0 0 5 (93197953583196) true).map Grid.toRows)
private def box30327_10_gram7_right : Option (Grid 12) := box30327_10_gram7_rightRows.map Grid.ofRows
private theorem box30327_10_gram7_right_eq : splitChild? row30327Orientation.signs box30327_10_gram7_run0 0 0 0 5 (93197953583196) true = box30327_10_gram7_right := by decide +kernel

private def box30327_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram7_left.bind (run row30327Orientation.signs 16 0x5032325153803180813080535310318081508130805353203210312032102150))).map Grid.toRows)
private def box30327_10_gram8_run0 : Option (Grid 12) := box30327_10_gram8_run0Rows.map Grid.ofRows
private theorem box30327_10_gram8_run0_eq : (box30327_10_gram7_left.bind (run row30327Orientation.signs 16 0x5032325153803180813080535310318081508130805353203210312032102150)) = box30327_10_gram8_run0 := by decide +kernel

private theorem box30327_10_gram8_run : box30327_10_gram7_left.bind (run row30327Orientation.signs 16 0x5032325153803180813080535310318081508130805353203210312032102150) = box30327_10_gram8_run0 :=
  box30327_10_gram8_run0_eq

def box30327_10_gram8 : Tree 12 := .close 16 0x5032325153803180813080535310318081508130805353203210312032102150
private theorem box30327_10_gram8_checked : box30327_10_gram8.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box30327_10_gram8_run (by decide +kernel)

private def box30327_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150))).map Grid.toRows)
private def box30327_10_gram9_run0 : Option (Grid 12) := box30327_10_gram9_run0Rows.map Grid.ofRows
private theorem box30327_10_gram9_run0_eq : (box30327_10_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150)) = box30327_10_gram9_run0 := by decide +kernel

private theorem box30327_10_gram9_run : box30327_10_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150) = box30327_10_gram9_run0 :=
  box30327_10_gram9_run0_eq

private def box30327_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram9_run0 0 0 0 8 (184920933208458) false).map Grid.toRows)
private def box30327_10_gram9_left : Option (Grid 12) := box30327_10_gram9_leftRows.map Grid.ofRows
private theorem box30327_10_gram9_left_eq : splitChild? row30327Orientation.signs box30327_10_gram9_run0 0 0 0 8 (184920933208458) false = box30327_10_gram9_left := by decide +kernel

private def box30327_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram9_run0 0 0 0 8 (184920933208458) true).map Grid.toRows)
private def box30327_10_gram9_right : Option (Grid 12) := box30327_10_gram9_rightRows.map Grid.ofRows
private theorem box30327_10_gram9_right_eq : splitChild? row30327Orientation.signs box30327_10_gram9_run0 0 0 0 8 (184920933208458) true = box30327_10_gram9_right := by decide +kernel

private def box30327_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram9_left.bind (run row30327Orientation.signs 4 0x3251538031808150))).map Grid.toRows)
private def box30327_10_gram10_run0 : Option (Grid 12) := box30327_10_gram10_run0Rows.map Grid.ofRows
private theorem box30327_10_gram10_run0_eq : (box30327_10_gram9_left.bind (run row30327Orientation.signs 4 0x3251538031808150)) = box30327_10_gram10_run0 := by decide +kernel

private theorem box30327_10_gram10_run : box30327_10_gram9_left.bind (run row30327Orientation.signs 4 0x3251538031808150) = box30327_10_gram10_run0 :=
  box30327_10_gram10_run0_eq

def box30327_10_gram10 : Tree 12 := .close 4 0x3251538031808150
private theorem box30327_10_gram10_checked : box30327_10_gram10.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box30327_10_gram10_run (by decide +kernel)

private def box30327_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram9_right.bind (run row30327Orientation.signs 7 0x8350538053203251318081508130))).map Grid.toRows)
private def box30327_10_gram11_run0 : Option (Grid 12) := box30327_10_gram11_run0Rows.map Grid.ofRows
private theorem box30327_10_gram11_run0_eq : (box30327_10_gram9_right.bind (run row30327Orientation.signs 7 0x8350538053203251318081508130)) = box30327_10_gram11_run0 := by decide +kernel

private theorem box30327_10_gram11_run : box30327_10_gram9_right.bind (run row30327Orientation.signs 7 0x8350538053203251318081508130) = box30327_10_gram11_run0 :=
  box30327_10_gram11_run0_eq

def box30327_10_gram11 : Tree 12 := .close 7 0x8350538053203251318081508130
private theorem box30327_10_gram11_checked : box30327_10_gram11.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box30327_10_gram11_run (by decide +kernel)

def box30327_10_gram9 : Tree 12 := .split 3 0x532032102150 0 8 (184920933208458) box30327_10_gram10 box30327_10_gram11
private theorem box30327_10_gram9_checked : box30327_10_gram9.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box30327_10_gram9_run box30327_10_gram9_left_eq box30327_10_gram9_right_eq box30327_10_gram10_checked box30327_10_gram11_checked

def box30327_10_gram7 : Tree 12 := .split 2 0x31808130 0 5 (93197953583196) box30327_10_gram8 box30327_10_gram9
private theorem box30327_10_gram7_checked : box30327_10_gram7.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box30327_10_gram7_run box30327_10_gram7_left_eq box30327_10_gram7_right_eq box30327_10_gram8_checked box30327_10_gram9_checked

def box30327_10_gram5 : Tree 12 := .split 2 0x32102150 0 8 (161990188302143) box30327_10_gram6 box30327_10_gram7
private theorem box30327_10_gram5_checked : box30327_10_gram5.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box30327_10_gram5_run box30327_10_gram5_left_eq box30327_10_gram5_right_eq box30327_10_gram6_checked box30327_10_gram7_checked

def box30327_10_gram3 : Tree 12 := .split 0 0x0 0 5 (70267208676881) box30327_10_gram4 box30327_10_gram5
private theorem box30327_10_gram3_checked : box30327_10_gram3.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30327_10_gram3_run box30327_10_gram3_left_eq box30327_10_gram3_right_eq box30327_10_gram4_checked box30327_10_gram5_checked

def box30327_10_gram1 : Tree 12 := .split 2 0x31202150 0 8 (116128698489512) box30327_10_gram2 box30327_10_gram3
theorem box30327_10_gram1_checked : box30327_10_gram1.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30327_10_gram1_run box30327_10_gram1_left_eq box30327_10_gram1_right_eq box30327_10_gram2_checked box30327_10_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
