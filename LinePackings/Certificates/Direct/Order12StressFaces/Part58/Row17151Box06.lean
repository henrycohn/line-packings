module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17151 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17151_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17151Pattern row17151Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box17151_6_start : Option (Grid 12) := box17151_6_startRows.map Grid.ofRows
private theorem box17151_6_start_eq : (some (angleStart row17151Pattern row17151Cuts (207112806300908, 207482242207841))) = box17151_6_start := by decide +kernel

private def box17151_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_6_start.bind (run row17151Orientation.signs 18 0x321074a6428676a484b243b24021214074a6428684b2846276424021214082b6a096b286))).map Grid.toRows)
private def box17151_6_gram0_run0 : Option (Grid 12) := box17151_6_gram0_run0Rows.map Grid.ofRows
private theorem box17151_6_gram0_run0_eq : (box17151_6_start.bind (run row17151Orientation.signs 18 0x321074a6428676a484b243b24021214074a6428684b2846276424021214082b6a096b286)) = box17151_6_gram0_run0 := by decide +kernel

private theorem box17151_6_gram0_run : box17151_6_start.bind (run row17151Orientation.signs 18 0x321074a6428676a484b243b24021214074a6428684b2846276424021214082b6a096b286) = box17151_6_gram0_run0 :=
  box17151_6_gram0_run0_eq

private def box17151_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_6_gram0_run0 0 0 2 9 (-116916916192058) false).map Grid.toRows)
private def box17151_6_gram0_left : Option (Grid 12) := box17151_6_gram0_leftRows.map Grid.ofRows
private theorem box17151_6_gram0_left_eq : splitChild? row17151Orientation.signs box17151_6_gram0_run0 0 0 2 9 (-116916916192058) false = box17151_6_gram0_left := by decide +kernel

private def box17151_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_6_gram0_run0 0 0 2 9 (-116916916192058) true).map Grid.toRows)
private def box17151_6_gram0_right : Option (Grid 12) := box17151_6_gram0_rightRows.map Grid.ofRows
private theorem box17151_6_gram0_right_eq : splitChild? row17151Orientation.signs box17151_6_gram0_run0 0 0 2 9 (-116916916192058) true = box17151_6_gram0_right := by decide +kernel

private def box17151_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_6_gram0_left.bind (run row17151Orientation.signs 27 0x30a1a031a130a310a387a064735454b34031a8212140431040a6a094a34140314310a097a072407274a9a29794b674a676a47092b982))).map Grid.toRows)
private def box17151_6_gram1_run0 : Option (Grid 12) := box17151_6_gram1_run0Rows.map Grid.ofRows
private theorem box17151_6_gram1_run0_eq : (box17151_6_gram0_left.bind (run row17151Orientation.signs 27 0x30a1a031a130a310a387a064735454b34031a8212140431040a6a094a34140314310a097a072407274a9a29794b674a676a47092b982)) = box17151_6_gram1_run0 := by decide +kernel

private theorem box17151_6_gram1_run : box17151_6_gram0_left.bind (run row17151Orientation.signs 27 0x30a1a031a130a310a387a064735454b34031a8212140431040a6a094a34140314310a097a072407274a9a29794b674a676a47092b982) = box17151_6_gram1_run0 :=
  box17151_6_gram1_run0_eq

def box17151_6_gram1 : Tree 12 := .close 27 0x30a1a031a130a310a387a064735454b34031a8212140431040a6a094a34140314310a097a072407274a9a29794b674a676a47092b982
private theorem box17151_6_gram1_checked : box17151_6_gram1.checkToFrom row17151Orientation.signs (fun _ => false) box17151_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box17151_6_gram1_run (by decide +kernel)

private def box17151_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_6_gram0_right.bind (run row17151Orientation.signs 7 0x74a9946274a6a29676a492549452))).map Grid.toRows)
private def box17151_6_gram2_run0 : Option (Grid 12) := box17151_6_gram2_run0Rows.map Grid.ofRows
private theorem box17151_6_gram2_run0_eq : (box17151_6_gram0_right.bind (run row17151Orientation.signs 7 0x74a9946274a6a29676a492549452)) = box17151_6_gram2_run0 := by decide +kernel

private theorem box17151_6_gram2_run : box17151_6_gram0_right.bind (run row17151Orientation.signs 7 0x74a9946274a6a29676a492549452) = box17151_6_gram2_run0 :=
  box17151_6_gram2_run0_eq

private def box17151_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_6_gram2_run0 0 0 2 3 (84153768503822) false).map Grid.toRows)
private def box17151_6_gram2_left : Option (Grid 12) := box17151_6_gram2_leftRows.map Grid.ofRows
private theorem box17151_6_gram2_left_eq : splitChild? row17151Orientation.signs box17151_6_gram2_run0 0 0 2 3 (84153768503822) false = box17151_6_gram2_left := by decide +kernel

private def box17151_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_6_gram2_run0 0 0 2 3 (84153768503822) true).map Grid.toRows)
private def box17151_6_gram2_right : Option (Grid 12) := box17151_6_gram2_rightRows.map Grid.ofRows
private theorem box17151_6_gram2_right_eq : splitChild? row17151Orientation.signs box17151_6_gram2_run0 0 0 2 3 (84153768503822) true = box17151_6_gram2_right := by decide +kernel

private def box17151_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_6_gram2_left.bind (run row17151Orientation.signs 22 0x942090a7a097a064a072407240317420431070a9a094a0724072a0414031431074a970949462403192834382))).map Grid.toRows)
private def box17151_6_gram3_run0 : Option (Grid 12) := box17151_6_gram3_run0Rows.map Grid.ofRows
private theorem box17151_6_gram3_run0_eq : (box17151_6_gram2_left.bind (run row17151Orientation.signs 22 0x942090a7a097a064a072407240317420431070a9a094a0724072a0414031431074a970949462403192834382)) = box17151_6_gram3_run0 := by decide +kernel

private theorem box17151_6_gram3_run : box17151_6_gram2_left.bind (run row17151Orientation.signs 22 0x942090a7a097a064a072407240317420431070a9a094a0724072a0414031431074a970949462403192834382) = box17151_6_gram3_run0 :=
  box17151_6_gram3_run0_eq

def box17151_6_gram3 : Tree 12 := .close 22 0x942090a7a097a064a072407240317420431070a9a094a0724072a0414031431074a970949462403192834382
private theorem box17151_6_gram3_checked : box17151_6_gram3.checkToFrom row17151Orientation.signs (fun _ => false) box17151_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box17151_6_gram3_run (by decide +kernel)

private def box17151_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_6_gram2_right.bind (run row17151Orientation.signs 7 0x3120218482648462824184212130))).map Grid.toRows)
private def box17151_6_gram4_run0 : Option (Grid 12) := box17151_6_gram4_run0Rows.map Grid.ofRows
private theorem box17151_6_gram4_run0_eq : (box17151_6_gram2_right.bind (run row17151Orientation.signs 7 0x3120218482648462824184212130)) = box17151_6_gram4_run0 := by decide +kernel

private theorem box17151_6_gram4_run : box17151_6_gram2_right.bind (run row17151Orientation.signs 7 0x3120218482648462824184212130) = box17151_6_gram4_run0 :=
  box17151_6_gram4_run0_eq

def box17151_6_gram4 : Tree 12 := .close 7 0x3120218482648462824184212130
private theorem box17151_6_gram4_checked : box17151_6_gram4.checkToFrom row17151Orientation.signs (fun _ => false) box17151_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box17151_6_gram4_run (by decide +kernel)

def box17151_6_gram2 : Tree 12 := .split 7 0x74a9946274a6a29676a492549452 2 3 (84153768503822) box17151_6_gram3 box17151_6_gram4
private theorem box17151_6_gram2_checked : box17151_6_gram2.checkToFrom row17151Orientation.signs (fun _ => false) box17151_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box17151_6_gram2_run box17151_6_gram2_left_eq box17151_6_gram2_right_eq box17151_6_gram3_checked box17151_6_gram4_checked

def box17151_6_gram0 : Tree 12 := .split 18 0x321074a6428676a484b243b24021214074a6428684b2846276424021214082b6a096b286 2 9 (-116916916192058) box17151_6_gram1 box17151_6_gram2
private theorem box17151_6_gram0_checked : box17151_6_gram0.checkToFrom row17151Orientation.signs (fun _ => false) box17151_6_start = true :=
  Tree.checkToFrom_split_eq box17151_6_gram0_run box17151_6_gram0_left_eq box17151_6_gram0_right_eq box17151_6_gram1_checked box17151_6_gram2_checked

def box17151_6 : CoherenceTree 12 := .box box17151_6_gram0

theorem box17151_6_checked : box17151_6.withAngles row17151Pattern row17151Orientation.signs row17151Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17151Pattern) (s := row17151Orientation.signs) (cuts := row17151Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box17151_6_gram0)
    box17151_6_start_eq box17151_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
