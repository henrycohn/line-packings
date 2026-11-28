module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8410 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8410_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8410Pattern row8410Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box8410_4_start : Option (Grid 12) := box8410_4_startRows.map Grid.ofRows
private theorem box8410_4_start_eq : (some (angleStart row8410Pattern row8410Cuts (205265626766245, 205635062673177))) = box8410_4_start := by decide +kernel

private def box8410_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_4_start.bind (run row8410Orientation.signs 19 0x403121303210b475a2657143437121303210a4b965a8a475a865b19495747143658221303210))).map Grid.toRows)
private def box8410_4_gram0_run0 : Option (Grid 12) := box8410_4_gram0_run0Rows.map Grid.ofRows
private theorem box8410_4_gram0_run0_eq : (box8410_4_start.bind (run row8410Orientation.signs 19 0x403121303210b475a2657143437121303210a4b965a8a475a865b19495747143658221303210)) = box8410_4_gram0_run0 := by decide +kernel

private theorem box8410_4_gram0_run : box8410_4_start.bind (run row8410Orientation.signs 19 0x403121303210b475a2657143437121303210a4b965a8a475a865b19495747143658221303210) = box8410_4_gram0_run0 :=
  box8410_4_gram0_run0_eq

private def box8410_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_4_gram0_run0 0 0 1 11 (66206439190649) false).map Grid.toRows)
private def box8410_4_gram0_left : Option (Grid 12) := box8410_4_gram0_leftRows.map Grid.ofRows
private theorem box8410_4_gram0_left_eq : splitChild? row8410Orientation.signs box8410_4_gram0_run0 0 0 1 11 (66206439190649) false = box8410_4_gram0_left := by decide +kernel

private def box8410_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_4_gram0_run0 0 0 1 11 (66206439190649) true).map Grid.toRows)
private def box8410_4_gram0_right : Option (Grid 12) := box8410_4_gram0_rightRows.map Grid.ofRows
private theorem box8410_4_gram0_right_eq : splitChild? row8410Orientation.signs box8410_4_gram0_run0 0 0 1 11 (66206439190649) true = box8410_4_gram0_right := by decide +kernel

private theorem box8410_4_gram1_run : box8410_4_gram0_left.bind (run row8410Orientation.signs 0 0x0) = box8410_4_gram0_left :=
  run_from_zero row8410Orientation.signs 0 box8410_4_gram0_left

private def box8410_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_4_gram0_left 0 0 1 11 (-3507872550615) false).map Grid.toRows)
private def box8410_4_gram1_left : Option (Grid 12) := box8410_4_gram1_leftRows.map Grid.ofRows
private theorem box8410_4_gram1_left_eq : splitChild? row8410Orientation.signs box8410_4_gram0_left 0 0 1 11 (-3507872550615) false = box8410_4_gram1_left := by decide +kernel

private def box8410_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_4_gram0_left 0 0 1 11 (-3507872550615) true).map Grid.toRows)
private def box8410_4_gram1_right : Option (Grid 12) := box8410_4_gram1_rightRows.map Grid.ofRows
private theorem box8410_4_gram1_right_eq : splitChild? row8410Orientation.signs box8410_4_gram0_left 0 0 1 11 (-3507872550615) true = box8410_4_gram1_right := by decide +kernel

private def box8410_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_4_gram1_left.bind (run row8410Orientation.signs 7 0x7154754171b951b991b4b574b491))).map Grid.toRows)
private def box8410_4_gram2_run0 : Option (Grid 12) := box8410_4_gram2_run0Rows.map Grid.ofRows
private theorem box8410_4_gram2_run0_eq : (box8410_4_gram1_left.bind (run row8410Orientation.signs 7 0x7154754171b951b991b4b574b491)) = box8410_4_gram2_run0 := by decide +kernel

private theorem box8410_4_gram2_run : box8410_4_gram1_left.bind (run row8410Orientation.signs 7 0x7154754171b951b991b4b574b491) = box8410_4_gram2_run0 :=
  box8410_4_gram2_run0_eq

def box8410_4_gram2 : Tree 12 := .close 7 0x7154754171b951b991b4b574b491
private theorem box8410_4_gram2_checked : box8410_4_gram2.checkToFrom row8410Orientation.signs (fun _ => false) box8410_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box8410_4_gram2_run (by decide +kernel)

private def box8410_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_4_gram1_right.bind (run row8410Orientation.signs 4 0xa491a1b9a1b7b491))).map Grid.toRows)
private def box8410_4_gram3_run0 : Option (Grid 12) := box8410_4_gram3_run0Rows.map Grid.ofRows
private theorem box8410_4_gram3_run0_eq : (box8410_4_gram1_right.bind (run row8410Orientation.signs 4 0xa491a1b9a1b7b491)) = box8410_4_gram3_run0 := by decide +kernel

private theorem box8410_4_gram3_run : box8410_4_gram1_right.bind (run row8410Orientation.signs 4 0xa491a1b9a1b7b491) = box8410_4_gram3_run0 :=
  box8410_4_gram3_run0_eq

private def box8410_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_4_gram3_run0 0 0 4 11 (71033680386472) false).map Grid.toRows)
private def box8410_4_gram3_left : Option (Grid 12) := box8410_4_gram3_leftRows.map Grid.ofRows
private theorem box8410_4_gram3_left_eq : splitChild? row8410Orientation.signs box8410_4_gram3_run0 0 0 4 11 (71033680386472) false = box8410_4_gram3_left := by decide +kernel

private def box8410_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_4_gram3_run0 0 0 4 11 (71033680386472) true).map Grid.toRows)
private def box8410_4_gram3_right : Option (Grid 12) := box8410_4_gram3_rightRows.map Grid.ofRows
private theorem box8410_4_gram3_right_eq : splitChild? row8410Orientation.signs box8410_4_gram3_run0 0 0 4 11 (71033680386472) true = box8410_4_gram3_right := by decide +kernel

private def box8410_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_4_gram3_left.bind (run row8410Orientation.signs 13 0xb1a7a1547154714343a1437174a971a951a9a154a4b951b9b574))).map Grid.toRows)
private def box8410_4_gram4_run0 : Option (Grid 12) := box8410_4_gram4_run0Rows.map Grid.ofRows
private theorem box8410_4_gram4_run0_eq : (box8410_4_gram3_left.bind (run row8410Orientation.signs 13 0xb1a7a1547154714343a1437174a971a951a9a154a4b951b9b574)) = box8410_4_gram4_run0 := by decide +kernel

private theorem box8410_4_gram4_run : box8410_4_gram3_left.bind (run row8410Orientation.signs 13 0xb1a7a1547154714343a1437174a971a951a9a154a4b951b9b574) = box8410_4_gram4_run0 :=
  box8410_4_gram4_run0_eq

def box8410_4_gram4 : Tree 12 := .close 13 0xb1a7a1547154714343a1437174a971a951a9a154a4b951b9b574
private theorem box8410_4_gram4_checked : box8410_4_gram4.checkToFrom row8410Orientation.signs (fun _ => false) box8410_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box8410_4_gram4_run (by decide +kernel)

private def box8410_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_4_gram3_right.bind (run row8410Orientation.signs 9 0x41a551a4a154a4b951a9518787b495b481b4))).map Grid.toRows)
private def box8410_4_gram5_run0 : Option (Grid 12) := box8410_4_gram5_run0Rows.map Grid.ofRows
private theorem box8410_4_gram5_run0_eq : (box8410_4_gram3_right.bind (run row8410Orientation.signs 9 0x41a551a4a154a4b951a9518787b495b481b4)) = box8410_4_gram5_run0 := by decide +kernel

private theorem box8410_4_gram5_run : box8410_4_gram3_right.bind (run row8410Orientation.signs 9 0x41a551a4a154a4b951a9518787b495b481b4) = box8410_4_gram5_run0 :=
  box8410_4_gram5_run0_eq

def box8410_4_gram5 : Tree 12 := .close 9 0x41a551a4a154a4b951a9518787b495b481b4
private theorem box8410_4_gram5_checked : box8410_4_gram5.checkToFrom row8410Orientation.signs (fun _ => false) box8410_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box8410_4_gram5_run (by decide +kernel)

def box8410_4_gram3 : Tree 12 := .split 4 0xa491a1b9a1b7b491 4 11 (71033680386472) box8410_4_gram4 box8410_4_gram5
private theorem box8410_4_gram3_checked : box8410_4_gram3.checkToFrom row8410Orientation.signs (fun _ => false) box8410_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box8410_4_gram3_run box8410_4_gram3_left_eq box8410_4_gram3_right_eq box8410_4_gram4_checked box8410_4_gram5_checked

def box8410_4_gram1 : Tree 12 := .split 0 0x0 1 11 (-3507872550615) box8410_4_gram2 box8410_4_gram3
private theorem box8410_4_gram1_checked : box8410_4_gram1.checkToFrom row8410Orientation.signs (fun _ => false) box8410_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box8410_4_gram1_run box8410_4_gram1_left_eq box8410_4_gram1_right_eq box8410_4_gram2_checked box8410_4_gram3_checked

private theorem box8410_4_gram6_run : box8410_4_gram0_right.bind (run row8410Orientation.signs 0 0x0) = box8410_4_gram0_right :=
  run_from_zero row8410Orientation.signs 0 box8410_4_gram0_right

private def box8410_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_4_gram0_right 0 0 1 11 (135920750931913) false).map Grid.toRows)
private def box8410_4_gram6_left : Option (Grid 12) := box8410_4_gram6_leftRows.map Grid.ofRows
private theorem box8410_4_gram6_left_eq : splitChild? row8410Orientation.signs box8410_4_gram0_right 0 0 1 11 (135920750931913) false = box8410_4_gram6_left := by decide +kernel

private def box8410_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_4_gram0_right 0 0 1 11 (135920750931913) true).map Grid.toRows)
private def box8410_4_gram6_right : Option (Grid 12) := box8410_4_gram6_rightRows.map Grid.ofRows
private theorem box8410_4_gram6_right_eq : splitChild? row8410Orientation.signs box8410_4_gram0_right 0 0 1 11 (135920750931913) true = box8410_4_gram6_right := by decide +kernel

private def box8410_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_4_gram6_left.bind (run row8410Orientation.signs 17 0x712072bab2a67154a2437241703132405140214071304320421040755074703171b9))).map Grid.toRows)
private def box8410_4_gram7_run0 : Option (Grid 12) := box8410_4_gram7_run0Rows.map Grid.ofRows
private theorem box8410_4_gram7_run0_eq : (box8410_4_gram6_left.bind (run row8410Orientation.signs 17 0x712072bab2a67154a2437241703132405140214071304320421040755074703171b9)) = box8410_4_gram7_run0 := by decide +kernel

private theorem box8410_4_gram7_run : box8410_4_gram6_left.bind (run row8410Orientation.signs 17 0x712072bab2a67154a2437241703132405140214071304320421040755074703171b9) = box8410_4_gram7_run0 :=
  box8410_4_gram7_run0_eq

def box8410_4_gram7 : Tree 12 := .close 17 0x712072bab2a67154a2437241703132405140214071304320421040755074703171b9
private theorem box8410_4_gram7_checked : box8410_4_gram7.checkToFrom row8410Orientation.signs (fun _ => false) box8410_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box8410_4_gram7_run (by decide +kernel)

private def box8410_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_4_gram6_right.bind (run row8410Orientation.signs 2 0x93bab341))).map Grid.toRows)
private def box8410_4_gram8_run0 : Option (Grid 12) := box8410_4_gram8_run0Rows.map Grid.ofRows
private theorem box8410_4_gram8_run0_eq : (box8410_4_gram6_right.bind (run row8410Orientation.signs 2 0x93bab341)) = box8410_4_gram8_run0 := by decide +kernel

private theorem box8410_4_gram8_run : box8410_4_gram6_right.bind (run row8410Orientation.signs 2 0x93bab341) = box8410_4_gram8_run0 :=
  box8410_4_gram8_run0_eq

private def box8410_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_4_gram8_run0 0 0 4 11 (80116617206260) false).map Grid.toRows)
private def box8410_4_gram8_left : Option (Grid 12) := box8410_4_gram8_leftRows.map Grid.ofRows
private theorem box8410_4_gram8_left_eq : splitChild? row8410Orientation.signs box8410_4_gram8_run0 0 0 4 11 (80116617206260) false = box8410_4_gram8_left := by decide +kernel

private def box8410_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_4_gram8_run0 0 0 4 11 (80116617206260) true).map Grid.toRows)
private def box8410_4_gram8_right : Option (Grid 12) := box8410_4_gram8_rightRows.map Grid.ofRows
private theorem box8410_4_gram8_right_eq : splitChild? row8410Orientation.signs box8410_4_gram8_run0 0 0 4 11 (80116617206260) true = box8410_4_gram8_right := by decide +kernel

private def box8410_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_4_gram8_left.bind (run row8410Orientation.signs 9 0xb174b1937143b341b43143a9a4b793b7b341))).map Grid.toRows)
private def box8410_4_gram9_run0 : Option (Grid 12) := box8410_4_gram9_run0Rows.map Grid.ofRows
private theorem box8410_4_gram9_run0_eq : (box8410_4_gram8_left.bind (run row8410Orientation.signs 9 0xb174b1937143b341b43143a9a4b793b7b341)) = box8410_4_gram9_run0 := by decide +kernel

private theorem box8410_4_gram9_run : box8410_4_gram8_left.bind (run row8410Orientation.signs 9 0xb174b1937143b341b43143a9a4b793b7b341) = box8410_4_gram9_run0 :=
  box8410_4_gram9_run0_eq

def box8410_4_gram9 : Tree 12 := .close 9 0xb174b1937143b341b43143a9a4b793b7b341
private theorem box8410_4_gram9_checked : box8410_4_gram9.checkToFrom row8410Orientation.signs (fun _ => false) box8410_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box8410_4_gram9_run (by decide +kernel)

private def box8410_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_4_gram8_right.bind (run row8410Orientation.signs 22 0x20414231403143214021324021304320427532a443a2724132412130729676a432a4437142a964a542a5a4b9))).map Grid.toRows)
private def box8410_4_gram10_run0 : Option (Grid 12) := box8410_4_gram10_run0Rows.map Grid.ofRows
private theorem box8410_4_gram10_run0_eq : (box8410_4_gram8_right.bind (run row8410Orientation.signs 22 0x20414231403143214021324021304320427532a443a2724132412130729676a432a4437142a964a542a5a4b9)) = box8410_4_gram10_run0 := by decide +kernel

private theorem box8410_4_gram10_run : box8410_4_gram8_right.bind (run row8410Orientation.signs 22 0x20414231403143214021324021304320427532a443a2724132412130729676a432a4437142a964a542a5a4b9) = box8410_4_gram10_run0 :=
  box8410_4_gram10_run0_eq

def box8410_4_gram10 : Tree 12 := .close 22 0x20414231403143214021324021304320427532a443a2724132412130729676a432a4437142a964a542a5a4b9
private theorem box8410_4_gram10_checked : box8410_4_gram10.checkToFrom row8410Orientation.signs (fun _ => false) box8410_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box8410_4_gram10_run (by decide +kernel)

def box8410_4_gram8 : Tree 12 := .split 2 0x93bab341 4 11 (80116617206260) box8410_4_gram9 box8410_4_gram10
private theorem box8410_4_gram8_checked : box8410_4_gram8.checkToFrom row8410Orientation.signs (fun _ => false) box8410_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box8410_4_gram8_run box8410_4_gram8_left_eq box8410_4_gram8_right_eq box8410_4_gram9_checked box8410_4_gram10_checked

def box8410_4_gram6 : Tree 12 := .split 0 0x0 1 11 (135920750931913) box8410_4_gram7 box8410_4_gram8
private theorem box8410_4_gram6_checked : box8410_4_gram6.checkToFrom row8410Orientation.signs (fun _ => false) box8410_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box8410_4_gram6_run box8410_4_gram6_left_eq box8410_4_gram6_right_eq box8410_4_gram7_checked box8410_4_gram8_checked

def box8410_4_gram0 : Tree 12 := .split 19 0x403121303210b475a2657143437121303210a4b965a8a475a865b19495747143658221303210 1 11 (66206439190649) box8410_4_gram1 box8410_4_gram6
private theorem box8410_4_gram0_checked : box8410_4_gram0.checkToFrom row8410Orientation.signs (fun _ => false) box8410_4_start = true :=
  Tree.checkToFrom_split_eq box8410_4_gram0_run box8410_4_gram0_left_eq box8410_4_gram0_right_eq box8410_4_gram1_checked box8410_4_gram6_checked

def box8410_4 : CoherenceTree 12 := .box box8410_4_gram0

theorem box8410_4_checked : box8410_4.withAngles row8410Pattern row8410Orientation.signs row8410Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8410Pattern) (s := row8410Orientation.signs) (cuts := row8410Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box8410_4_gram0)
    box8410_4_start_eq box8410_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
