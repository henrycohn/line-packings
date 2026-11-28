module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11136 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11136_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11136Pattern row11136Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11136_7_start : Option (Grid 12) := box11136_7_startRows.map Grid.ofRows
private theorem box11136_7_start_eq : (some (angleStart row11136Pattern row11136Cuts (207482242207841, 207851678114774))) = box11136_7_start := by decide +kernel

private def box11136_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_7_start.bind (run row11136Orientation.signs 2 0x86b993a8))).map Grid.toRows)
private def box11136_7_gram0_run0 : Option (Grid 12) := box11136_7_gram0_run0Rows.map Grid.ofRows
private theorem box11136_7_gram0_run0_eq : (box11136_7_start.bind (run row11136Orientation.signs 2 0x86b993a8)) = box11136_7_gram0_run0 := by decide +kernel

private theorem box11136_7_gram0_run : box11136_7_start.bind (run row11136Orientation.signs 2 0x86b993a8) = box11136_7_gram0_run0 :=
  box11136_7_gram0_run0_eq

private def box11136_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_7_gram0_run0 0 0 4 7 (-132739565532408) false).map Grid.toRows)
private def box11136_7_gram0_left : Option (Grid 12) := box11136_7_gram0_leftRows.map Grid.ofRows
private theorem box11136_7_gram0_left_eq : splitChild? row11136Orientation.signs box11136_7_gram0_run0 0 0 4 7 (-132739565532408) false = box11136_7_gram0_left := by decide +kernel

private def box11136_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_7_gram0_run0 0 0 4 7 (-132739565532408) true).map Grid.toRows)
private def box11136_7_gram0_right : Option (Grid 12) := box11136_7_gram0_rightRows.map Grid.ofRows
private theorem box11136_7_gram0_right_eq : splitChild? row11136Orientation.signs box11136_7_gram0_run0 0 0 4 7 (-132739565532408) true = box11136_7_gram0_right := by decide +kernel

private theorem box11136_7_gram1_run : box11136_7_gram0_left.bind (run row11136Orientation.signs 0 0x0) = box11136_7_gram0_left :=
  run_from_zero row11136Orientation.signs 0 box11136_7_gram0_left

private def box11136_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_7_gram0_left 0 0 4 7 (-170295621823591) false).map Grid.toRows)
private def box11136_7_gram1_left : Option (Grid 12) := box11136_7_gram1_leftRows.map Grid.ofRows
private theorem box11136_7_gram1_left_eq : splitChild? row11136Orientation.signs box11136_7_gram0_left 0 0 4 7 (-170295621823591) false = box11136_7_gram1_left := by decide +kernel

private def box11136_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_7_gram0_left 0 0 4 7 (-170295621823591) true).map Grid.toRows)
private def box11136_7_gram1_right : Option (Grid 12) := box11136_7_gram1_rightRows.map Grid.ofRows
private theorem box11136_7_gram1_right_eq : splitChild? row11136Orientation.signs box11136_7_gram0_left 0 0 4 7 (-170295621823591) true = box11136_7_gram1_right := by decide +kernel

private def box11136_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_7_gram1_left.bind (run row11136Orientation.signs 8 0xb198b9a7b17491749743914381434371))).map Grid.toRows)
private def box11136_7_gram2_run0 : Option (Grid 12) := box11136_7_gram2_run0Rows.map Grid.ofRows
private theorem box11136_7_gram2_run0_eq : (box11136_7_gram1_left.bind (run row11136Orientation.signs 8 0xb198b9a7b17491749743914381434371)) = box11136_7_gram2_run0 := by decide +kernel

private theorem box11136_7_gram2_run : box11136_7_gram1_left.bind (run row11136Orientation.signs 8 0xb198b9a7b17491749743914381434371) = box11136_7_gram2_run0 :=
  box11136_7_gram2_run0_eq

def box11136_7_gram2 : Tree 12 := .close 8 0xb198b9a7b17491749743914381434371
private theorem box11136_7_gram2_checked : box11136_7_gram2.checkToFrom row11136Orientation.signs (fun _ => false) box11136_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box11136_7_gram2_run (by decide +kernel)

private def box11136_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_7_gram1_right.bind (run row11136Orientation.signs 5 0x32108193214091749764))).map Grid.toRows)
private def box11136_7_gram3_run0 : Option (Grid 12) := box11136_7_gram3_run0Rows.map Grid.ofRows
private theorem box11136_7_gram3_run0_eq : (box11136_7_gram1_right.bind (run row11136Orientation.signs 5 0x32108193214091749764)) = box11136_7_gram3_run0 := by decide +kernel

private theorem box11136_7_gram3_run : box11136_7_gram1_right.bind (run row11136Orientation.signs 5 0x32108193214091749764) = box11136_7_gram3_run0 :=
  box11136_7_gram3_run0_eq

private def box11136_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_7_gram3_run0 0 0 4 7 (-151517593678000) false).map Grid.toRows)
private def box11136_7_gram3_left : Option (Grid 12) := box11136_7_gram3_leftRows.map Grid.ofRows
private theorem box11136_7_gram3_left_eq : splitChild? row11136Orientation.signs box11136_7_gram3_run0 0 0 4 7 (-151517593678000) false = box11136_7_gram3_left := by decide +kernel

private def box11136_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_7_gram3_run0 0 0 4 7 (-151517593678000) true).map Grid.toRows)
private def box11136_7_gram3_right : Option (Grid 12) := box11136_7_gram3_rightRows.map Grid.ofRows
private theorem box11136_7_gram3_right_eq : splitChild? row11136Orientation.signs box11136_7_gram3_run0 0 0 4 7 (-151517593678000) true = box11136_7_gram3_right := by decide +kernel

private def box11136_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_7_gram3_left.bind (run row11136Orientation.signs 22 0x321021b6b186b174b2543254536286a963a9b198b9a7b6a765a754a753a7a397439763a4a974a67491749764))).map Grid.toRows)
private def box11136_7_gram4_run0 : Option (Grid 12) := box11136_7_gram4_run0Rows.map Grid.ofRows
private theorem box11136_7_gram4_run0_eq : (box11136_7_gram3_left.bind (run row11136Orientation.signs 22 0x321021b6b186b174b2543254536286a963a9b198b9a7b6a765a754a753a7a397439763a4a974a67491749764)) = box11136_7_gram4_run0 := by decide +kernel

private theorem box11136_7_gram4_run : box11136_7_gram3_left.bind (run row11136Orientation.signs 22 0x321021b6b186b174b2543254536286a963a9b198b9a7b6a765a754a753a7a397439763a4a974a67491749764) = box11136_7_gram4_run0 :=
  box11136_7_gram4_run0_eq

def box11136_7_gram4 : Tree 12 := .close 22 0x321021b6b186b174b2543254536286a963a9b198b9a7b6a765a754a753a7a397439763a4a974a67491749764
private theorem box11136_7_gram4_checked : box11136_7_gram4.checkToFrom row11136Orientation.signs (fun _ => false) box11136_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box11136_7_gram4_run (by decide +kernel)

private def box11136_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_7_gram3_right.bind (run row11136Orientation.signs 23 0x321032a882b621b6b186b254a2548193b18386a993a8b698b398b9a754a7b397a397a974a674b1749174b9649764))).map Grid.toRows)
private def box11136_7_gram5_run0 : Option (Grid 12) := box11136_7_gram5_run0Rows.map Grid.ofRows
private theorem box11136_7_gram5_run0_eq : (box11136_7_gram3_right.bind (run row11136Orientation.signs 23 0x321032a882b621b6b186b254a2548193b18386a993a8b698b398b9a754a7b397a397a974a674b1749174b9649764)) = box11136_7_gram5_run0 := by decide +kernel

private theorem box11136_7_gram5_run : box11136_7_gram3_right.bind (run row11136Orientation.signs 23 0x321032a882b621b6b186b254a2548193b18386a993a8b698b398b9a754a7b397a397a974a674b1749174b9649764) = box11136_7_gram5_run0 :=
  box11136_7_gram5_run0_eq

def box11136_7_gram5 : Tree 12 := .close 23 0x321032a882b621b6b186b254a2548193b18386a993a8b698b398b9a754a7b397a397a974a674b1749174b9649764
private theorem box11136_7_gram5_checked : box11136_7_gram5.checkToFrom row11136Orientation.signs (fun _ => false) box11136_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box11136_7_gram5_run (by decide +kernel)

def box11136_7_gram3 : Tree 12 := .split 5 0x32108193214091749764 4 7 (-151517593678000) box11136_7_gram4 box11136_7_gram5
private theorem box11136_7_gram3_checked : box11136_7_gram3.checkToFrom row11136Orientation.signs (fun _ => false) box11136_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11136_7_gram3_run box11136_7_gram3_left_eq box11136_7_gram3_right_eq box11136_7_gram4_checked box11136_7_gram5_checked

def box11136_7_gram1 : Tree 12 := .split 0 0x0 4 7 (-170295621823591) box11136_7_gram2 box11136_7_gram3
private theorem box11136_7_gram1_checked : box11136_7_gram1.checkToFrom row11136Orientation.signs (fun _ => false) box11136_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11136_7_gram1_run box11136_7_gram1_left_eq box11136_7_gram1_right_eq box11136_7_gram2_checked box11136_7_gram3_checked

private def box11136_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_7_gram0_right.bind (run row11136Orientation.signs 21 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a67465a7))).map Grid.toRows)
private def box11136_7_gram6_run0 : Option (Grid 12) := box11136_7_gram6_run0Rows.map Grid.ofRows
private theorem box11136_7_gram6_run0_eq : (box11136_7_gram0_right.bind (run row11136Orientation.signs 21 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a67465a7)) = box11136_7_gram6_run0 := by decide +kernel

private theorem box11136_7_gram6_run : box11136_7_gram0_right.bind (run row11136Orientation.signs 21 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a67465a7) = box11136_7_gram6_run0 :=
  box11136_7_gram6_run0_eq

private def box11136_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_7_gram6_run0 0 0 4 7 (-102414793821930) false).map Grid.toRows)
private def box11136_7_gram6_left : Option (Grid 12) := box11136_7_gram6_leftRows.map Grid.ofRows
private theorem box11136_7_gram6_left_eq : splitChild? row11136Orientation.signs box11136_7_gram6_run0 0 0 4 7 (-102414793821930) false = box11136_7_gram6_left := by decide +kernel

private def box11136_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_7_gram6_run0 0 0 4 7 (-102414793821930) true).map Grid.toRows)
private def box11136_7_gram6_right : Option (Grid 12) := box11136_7_gram6_rightRows.map Grid.ofRows
private theorem box11136_7_gram6_right_eq : splitChild? row11136Orientation.signs box11136_7_gram6_run0 0 0 4 7 (-102414793821930) true = box11136_7_gram6_right := by decide +kernel

private def box11136_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_7_gram6_left.bind (run row11136Orientation.signs 9 0xb476b698b964b698b964b698b9a7b4a79764))).map Grid.toRows)
private def box11136_7_gram7_run0 : Option (Grid 12) := box11136_7_gram7_run0Rows.map Grid.ofRows
private theorem box11136_7_gram7_run0_eq : (box11136_7_gram6_left.bind (run row11136Orientation.signs 9 0xb476b698b964b698b964b698b9a7b4a79764)) = box11136_7_gram7_run0 := by decide +kernel

private theorem box11136_7_gram7_run : box11136_7_gram6_left.bind (run row11136Orientation.signs 9 0xb476b698b964b698b964b698b9a7b4a79764) = box11136_7_gram7_run0 :=
  box11136_7_gram7_run0_eq

def box11136_7_gram7 : Tree 12 := .close 9 0xb476b698b964b698b964b698b9a7b4a79764
private theorem box11136_7_gram7_checked : box11136_7_gram7.checkToFrom row11136Orientation.signs (fun _ => false) box11136_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box11136_7_gram7_run (by decide +kernel)

private def box11136_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_7_gram6_right.bind (run row11136Orientation.signs 15 0x312032a993a8a3972196a27661a4a194a6749274a1749174a96497647264))).map Grid.toRows)
private def box11136_7_gram8_run0 : Option (Grid 12) := box11136_7_gram8_run0Rows.map Grid.ofRows
private theorem box11136_7_gram8_run0_eq : (box11136_7_gram6_right.bind (run row11136Orientation.signs 15 0x312032a993a8a3972196a27661a4a194a6749274a1749174a96497647264)) = box11136_7_gram8_run0 := by decide +kernel

private theorem box11136_7_gram8_run : box11136_7_gram6_right.bind (run row11136Orientation.signs 15 0x312032a993a8a3972196a27661a4a194a6749274a1749174a96497647264) = box11136_7_gram8_run0 :=
  box11136_7_gram8_run0_eq

def box11136_7_gram8 : Tree 12 := .close 15 0x312032a993a8a3972196a27661a4a194a6749274a1749174a96497647264
private theorem box11136_7_gram8_checked : box11136_7_gram8.checkToFrom row11136Orientation.signs (fun _ => false) box11136_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box11136_7_gram8_run (by decide +kernel)

def box11136_7_gram6 : Tree 12 := .split 21 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a67465a7 4 7 (-102414793821930) box11136_7_gram7 box11136_7_gram8
private theorem box11136_7_gram6_checked : box11136_7_gram6.checkToFrom row11136Orientation.signs (fun _ => false) box11136_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11136_7_gram6_run box11136_7_gram6_left_eq box11136_7_gram6_right_eq box11136_7_gram7_checked box11136_7_gram8_checked

def box11136_7_gram0 : Tree 12 := .split 2 0x86b993a8 4 7 (-132739565532408) box11136_7_gram1 box11136_7_gram6
private theorem box11136_7_gram0_checked : box11136_7_gram0.checkToFrom row11136Orientation.signs (fun _ => false) box11136_7_start = true :=
  Tree.checkToFrom_split_eq box11136_7_gram0_run box11136_7_gram0_left_eq box11136_7_gram0_right_eq box11136_7_gram1_checked box11136_7_gram6_checked

def box11136_7 : CoherenceTree 12 := .box box11136_7_gram0

theorem box11136_7_checked : box11136_7.withAngles row11136Pattern row11136Orientation.signs row11136Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11136Pattern) (s := row11136Orientation.signs) (cuts := row11136Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11136_7_gram0)
    box11136_7_start_eq box11136_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
