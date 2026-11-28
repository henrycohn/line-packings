module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12717 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12717_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12717Pattern row12717Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12717_0_start : Option (Grid 12) := box12717_0_startRows.map Grid.ofRows
private theorem box12717_0_start_eq : (some (angleStart row12717Pattern row12717Cuts (203787883138514, 204157319045446))) = box12717_0_start := by decide +kernel

private def box12717_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_0_start.bind (run row12717Orientation.signs 6 0x321061a7439572a121303210))).map Grid.toRows)
private def box12717_0_gram0_run0 : Option (Grid 12) := box12717_0_gram0_run0Rows.map Grid.ofRows
private theorem box12717_0_gram0_run0_eq : (box12717_0_start.bind (run row12717Orientation.signs 6 0x321061a7439572a121303210)) = box12717_0_gram0_run0 := by decide +kernel

private theorem box12717_0_gram0_run : box12717_0_start.bind (run row12717Orientation.signs 6 0x321061a7439572a121303210) = box12717_0_gram0_run0 :=
  box12717_0_gram0_run0_eq

private def box12717_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_0_gram0_run0 0 0 3 10 (-111320701832466) false).map Grid.toRows)
private def box12717_0_gram0_left : Option (Grid 12) := box12717_0_gram0_leftRows.map Grid.ofRows
private theorem box12717_0_gram0_left_eq : splitChild? row12717Orientation.signs box12717_0_gram0_run0 0 0 3 10 (-111320701832466) false = box12717_0_gram0_left := by decide +kernel

private def box12717_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_0_gram0_run0 0 0 3 10 (-111320701832466) true).map Grid.toRows)
private def box12717_0_gram0_right : Option (Grid 12) := box12717_0_gram0_rightRows.map Grid.ofRows
private theorem box12717_0_gram0_right_eq : splitChild? row12717Orientation.signs box12717_0_gram0_run0 0 0 3 10 (-111320701832466) true = box12717_0_gram0_right := by decide +kernel

private theorem box12717_0_gram1_run : box12717_0_gram0_left.bind (run row12717Orientation.signs 0 0x0) = box12717_0_gram0_left :=
  run_from_zero row12717Orientation.signs 0 box12717_0_gram0_left

private def box12717_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_0_gram0_left 0 0 3 4 (64776849695258) false).map Grid.toRows)
private def box12717_0_gram1_left : Option (Grid 12) := box12717_0_gram1_leftRows.map Grid.ofRows
private theorem box12717_0_gram1_left_eq : splitChild? row12717Orientation.signs box12717_0_gram0_left 0 0 3 4 (64776849695258) false = box12717_0_gram1_left := by decide +kernel

private def box12717_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_0_gram0_left 0 0 3 4 (64776849695258) true).map Grid.toRows)
private def box12717_0_gram1_right : Option (Grid 12) := box12717_0_gram1_rightRows.map Grid.ofRows
private theorem box12717_0_gram1_right_eq : splitChild? row12717Orientation.signs box12717_0_gram0_left 0 0 3 4 (64776849695258) true = box12717_0_gram1_right := by decide +kernel

private def box12717_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_0_gram1_left.bind (run row12717Orientation.signs 6 0x908490419843914381434031))).map Grid.toRows)
private def box12717_0_gram2_run0 : Option (Grid 12) := box12717_0_gram2_run0Rows.map Grid.ofRows
private theorem box12717_0_gram2_run0_eq : (box12717_0_gram1_left.bind (run row12717Orientation.signs 6 0x908490419843914381434031)) = box12717_0_gram2_run0 := by decide +kernel

private theorem box12717_0_gram2_run : box12717_0_gram1_left.bind (run row12717Orientation.signs 6 0x908490419843914381434031) = box12717_0_gram2_run0 :=
  box12717_0_gram2_run0_eq

private def box12717_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_0_gram2_run0 0 0 3 10 (-157739010438956) false).map Grid.toRows)
private def box12717_0_gram2_left : Option (Grid 12) := box12717_0_gram2_leftRows.map Grid.ofRows
private theorem box12717_0_gram2_left_eq : splitChild? row12717Orientation.signs box12717_0_gram2_run0 0 0 3 10 (-157739010438956) false = box12717_0_gram2_left := by decide +kernel

private def box12717_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_0_gram2_run0 0 0 3 10 (-157739010438956) true).map Grid.toRows)
private def box12717_0_gram2_right : Option (Grid 12) := box12717_0_gram2_rightRows.map Grid.ofRows
private theorem box12717_0_gram2_right_eq : splitChild? row12717Orientation.signs box12717_0_gram2_run0 0 0 3 10 (-157739010438956) true = box12717_0_gram2_right := by decide +kernel

private def box12717_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_0_gram2_left.bind (run row12717Orientation.signs 31 0x327663949643643063203210649721a6749575a460a296a1647161a061207495a954a073954360a2708121a0748371838173a073708187a3a943a843a043))).map Grid.toRows)
private def box12717_0_gram3_run0 : Option (Grid 12) := box12717_0_gram3_run0Rows.map Grid.ofRows
private theorem box12717_0_gram3_run0_eq : (box12717_0_gram2_left.bind (run row12717Orientation.signs 31 0x327663949643643063203210649721a6749575a460a296a1647161a061207495a954a073954360a2708121a0748371838173a073708187a3a943a843a043)) = box12717_0_gram3_run0 := by decide +kernel

private theorem box12717_0_gram3_run : box12717_0_gram2_left.bind (run row12717Orientation.signs 31 0x327663949643643063203210649721a6749575a460a296a1647161a061207495a954a073954360a2708121a0748371838173a073708187a3a943a843a043) = box12717_0_gram3_run0 :=
  box12717_0_gram3_run0_eq

def box12717_0_gram3 : Tree 12 := .close 31 0x327663949643643063203210649721a6749575a460a296a1647161a061207495a954a073954360a2708121a0748371838173a073708187a3a943a843a043
private theorem box12717_0_gram3_checked : box12717_0_gram3.checkToFrom row12717Orientation.signs (fun _ => false) box12717_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box12717_0_gram3_run (by decide +kernel)

private def box12717_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_0_gram2_right.bind (run row12717Orientation.signs 3 0xa073708187a3))).map Grid.toRows)
private def box12717_0_gram4_run0 : Option (Grid 12) := box12717_0_gram4_run0Rows.map Grid.ofRows
private theorem box12717_0_gram4_run0_eq : (box12717_0_gram2_right.bind (run row12717Orientation.signs 3 0xa073708187a3)) = box12717_0_gram4_run0 := by decide +kernel

private theorem box12717_0_gram4_run : box12717_0_gram2_right.bind (run row12717Orientation.signs 3 0xa073708187a3) = box12717_0_gram4_run0 :=
  box12717_0_gram4_run0_eq

private def box12717_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_0_gram4_run0 0 0 3 4 (39193363884584) false).map Grid.toRows)
private def box12717_0_gram4_left : Option (Grid 12) := box12717_0_gram4_leftRows.map Grid.ofRows
private theorem box12717_0_gram4_left_eq : splitChild? row12717Orientation.signs box12717_0_gram4_run0 0 0 3 4 (39193363884584) false = box12717_0_gram4_left := by decide +kernel

private def box12717_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_0_gram4_run0 0 0 3 4 (39193363884584) true).map Grid.toRows)
private def box12717_0_gram4_right : Option (Grid 12) := box12717_0_gram4_rightRows.map Grid.ofRows
private theorem box12717_0_gram4_right_eq : splitChild? row12717Orientation.signs box12717_0_gram4_run0 0 0 3 4 (39193363884584) true = box12717_0_gram4_right := by decide +kernel

private def box12717_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_0_gram4_left.bind (run row12717Orientation.signs 15 0x63a26320321021a660a221a06120a054a07321a0508470939043a0414031))).map Grid.toRows)
private def box12717_0_gram5_run0 : Option (Grid 12) := box12717_0_gram5_run0Rows.map Grid.ofRows
private theorem box12717_0_gram5_run0_eq : (box12717_0_gram4_left.bind (run row12717Orientation.signs 15 0x63a26320321021a660a221a06120a054a07321a0508470939043a0414031)) = box12717_0_gram5_run0 := by decide +kernel

private theorem box12717_0_gram5_run : box12717_0_gram4_left.bind (run row12717Orientation.signs 15 0x63a26320321021a660a221a06120a054a07321a0508470939043a0414031) = box12717_0_gram5_run0 :=
  box12717_0_gram5_run0_eq

def box12717_0_gram5 : Tree 12 := .close 15 0x63a26320321021a660a221a06120a054a07321a0508470939043a0414031
private theorem box12717_0_gram5_checked : box12717_0_gram5.checkToFrom row12717Orientation.signs (fun _ => false) box12717_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box12717_0_gram5_run (by decide +kernel)

private def box12717_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_0_gram4_right.bind (run row12717Orientation.signs 5 0xa197a954a94395439143))).map Grid.toRows)
private def box12717_0_gram6_run0 : Option (Grid 12) := box12717_0_gram6_run0Rows.map Grid.ofRows
private theorem box12717_0_gram6_run0_eq : (box12717_0_gram4_right.bind (run row12717Orientation.signs 5 0xa197a954a94395439143)) = box12717_0_gram6_run0 := by decide +kernel

private theorem box12717_0_gram6_run : box12717_0_gram4_right.bind (run row12717Orientation.signs 5 0xa197a954a94395439143) = box12717_0_gram6_run0 :=
  box12717_0_gram6_run0_eq

def box12717_0_gram6 : Tree 12 := .close 5 0xa197a954a94395439143
private theorem box12717_0_gram6_checked : box12717_0_gram6.checkToFrom row12717Orientation.signs (fun _ => false) box12717_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box12717_0_gram6_run (by decide +kernel)

def box12717_0_gram4 : Tree 12 := .split 3 0xa073708187a3 3 4 (39193363884584) box12717_0_gram5 box12717_0_gram6
private theorem box12717_0_gram4_checked : box12717_0_gram4.checkToFrom row12717Orientation.signs (fun _ => false) box12717_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box12717_0_gram4_run box12717_0_gram4_left_eq box12717_0_gram4_right_eq box12717_0_gram5_checked box12717_0_gram6_checked

def box12717_0_gram2 : Tree 12 := .split 6 0x908490419843914381434031 3 10 (-157739010438956) box12717_0_gram3 box12717_0_gram4
private theorem box12717_0_gram2_checked : box12717_0_gram2.checkToFrom row12717Orientation.signs (fun _ => false) box12717_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box12717_0_gram2_run box12717_0_gram2_left_eq box12717_0_gram2_right_eq box12717_0_gram3_checked box12717_0_gram4_checked

private def box12717_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_0_gram1_right.bind (run row12717Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12717_0_gram7_run0 : Option (Grid 12) := box12717_0_gram7_run0Rows.map Grid.ofRows
private theorem box12717_0_gram7_run0_eq : (box12717_0_gram1_right.bind (run row12717Orientation.signs 2 0x43204031)) = box12717_0_gram7_run0 := by decide +kernel

private theorem box12717_0_gram7_run : box12717_0_gram1_right.bind (run row12717Orientation.signs 2 0x43204031) = box12717_0_gram7_run0 :=
  box12717_0_gram7_run0_eq

def box12717_0_gram7 : Tree 12 := .close 2 0x43204031
private theorem box12717_0_gram7_checked : box12717_0_gram7.checkToFrom row12717Orientation.signs (fun _ => false) box12717_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box12717_0_gram7_run (by decide +kernel)

def box12717_0_gram1 : Tree 12 := .split 0 0x0 3 4 (64776849695258) box12717_0_gram2 box12717_0_gram7
private theorem box12717_0_gram1_checked : box12717_0_gram1.checkToFrom row12717Orientation.signs (fun _ => false) box12717_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12717_0_gram1_run box12717_0_gram1_left_eq box12717_0_gram1_right_eq box12717_0_gram2_checked box12717_0_gram7_checked

private def box12717_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_0_gram0_right.bind (run row12717Orientation.signs 4 0x3120327663a263a7))).map Grid.toRows)
private def box12717_0_gram8_run0 : Option (Grid 12) := box12717_0_gram8_run0Rows.map Grid.ofRows
private theorem box12717_0_gram8_run0_eq : (box12717_0_gram0_right.bind (run row12717Orientation.signs 4 0x3120327663a263a7)) = box12717_0_gram8_run0 := by decide +kernel

private theorem box12717_0_gram8_run : box12717_0_gram0_right.bind (run row12717Orientation.signs 4 0x3120327663a263a7) = box12717_0_gram8_run0 :=
  box12717_0_gram8_run0_eq

def box12717_0_gram8 : Tree 12 := .close 4 0x3120327663a263a7
private theorem box12717_0_gram8_checked : box12717_0_gram8.checkToFrom row12717Orientation.signs (fun _ => false) box12717_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box12717_0_gram8_run (by decide +kernel)

def box12717_0_gram0 : Tree 12 := .split 6 0x321061a7439572a121303210 3 10 (-111320701832466) box12717_0_gram1 box12717_0_gram8
private theorem box12717_0_gram0_checked : box12717_0_gram0.checkToFrom row12717Orientation.signs (fun _ => false) box12717_0_start = true :=
  Tree.checkToFrom_split_eq box12717_0_gram0_run box12717_0_gram0_left_eq box12717_0_gram0_right_eq box12717_0_gram1_checked box12717_0_gram8_checked

def box12717_0 : CoherenceTree 12 := .box box12717_0_gram0

theorem box12717_0_checked : box12717_0.withAngles row12717Pattern row12717Orientation.signs row12717Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12717Pattern) (s := row12717Orientation.signs) (cuts := row12717Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12717_0_gram0)
    box12717_0_start_eq box12717_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
