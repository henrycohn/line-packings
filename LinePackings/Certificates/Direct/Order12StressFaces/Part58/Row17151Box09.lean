module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17151 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17151_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17151Pattern row17151Cuts (208221114021707, 209698857649439)))).map Grid.toRows)
private def box17151_9_start : Option (Grid 12) := box17151_9_startRows.map Grid.ofRows
private theorem box17151_9_start_eq : (some (angleStart row17151Pattern row17151Cuts (208221114021707, 209698857649439))) = box17151_9_start := by decide +kernel

private def box17151_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_9_start.bind (run row17151Orientation.signs 13 0x8462764282b6428684b2428686b284b2b682708282b6b2864286))).map Grid.toRows)
private def box17151_9_gram0_run0 : Option (Grid 12) := box17151_9_gram0_run0Rows.map Grid.ofRows
private theorem box17151_9_gram0_run0_eq : (box17151_9_start.bind (run row17151Orientation.signs 13 0x8462764282b6428684b2428686b284b2b682708282b6b2864286)) = box17151_9_gram0_run0 := by decide +kernel

private theorem box17151_9_gram0_run : box17151_9_start.bind (run row17151Orientation.signs 13 0x8462764282b6428684b2428686b284b2b682708282b6b2864286) = box17151_9_gram0_run0 :=
  box17151_9_gram0_run0_eq

private def box17151_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_9_gram0_run0 0 0 2 9 (-123549961880608) false).map Grid.toRows)
private def box17151_9_gram0_left : Option (Grid 12) := box17151_9_gram0_leftRows.map Grid.ofRows
private theorem box17151_9_gram0_left_eq : splitChild? row17151Orientation.signs box17151_9_gram0_run0 0 0 2 9 (-123549961880608) false = box17151_9_gram0_left := by decide +kernel

private def box17151_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_9_gram0_run0 0 0 2 9 (-123549961880608) true).map Grid.toRows)
private def box17151_9_gram0_right : Option (Grid 12) := box17151_9_gram0_rightRows.map Grid.ofRows
private theorem box17151_9_gram0_right_eq : splitChild? row17151Orientation.signs box17151_9_gram0_run0 0 0 2 9 (-123549961880608) true = box17151_9_gram0_right := by decide +kernel

private def box17151_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_9_gram0_left.bind (run row17151Orientation.signs 11 0x40a6a0944021a097a0723298a29794b680927092b982))).map Grid.toRows)
private def box17151_9_gram1_run0 : Option (Grid 12) := box17151_9_gram1_run0Rows.map Grid.ofRows
private theorem box17151_9_gram1_run0_eq : (box17151_9_gram0_left.bind (run row17151Orientation.signs 11 0x40a6a0944021a097a0723298a29794b680927092b982)) = box17151_9_gram1_run0 := by decide +kernel

private theorem box17151_9_gram1_run : box17151_9_gram0_left.bind (run row17151Orientation.signs 11 0x40a6a0944021a097a0723298a29794b680927092b982) = box17151_9_gram1_run0 :=
  box17151_9_gram1_run0_eq

private def box17151_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_9_gram1_run0 0 0 2 3 (66582825032696) false).map Grid.toRows)
private def box17151_9_gram1_left : Option (Grid 12) := box17151_9_gram1_leftRows.map Grid.ofRows
private theorem box17151_9_gram1_left_eq : splitChild? row17151Orientation.signs box17151_9_gram1_run0 0 0 2 3 (66582825032696) false = box17151_9_gram1_left := by decide +kernel

private def box17151_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_9_gram1_run0 0 0 2 3 (66582825032696) true).map Grid.toRows)
private def box17151_9_gram1_right : Option (Grid 12) := box17151_9_gram1_rightRows.map Grid.ofRows
private theorem box17151_9_gram1_right_eq : splitChild? row17151Orientation.signs box17151_9_gram1_run0 0 0 2 3 (66582825032696) true = box17151_9_gram1_right := by decide +kernel

private def box17151_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_9_gram1_left.bind (run row17151Orientation.signs 2 0x30414382))).map Grid.toRows)
private def box17151_9_gram2_run0 : Option (Grid 12) := box17151_9_gram2_run0Rows.map Grid.ofRows
private theorem box17151_9_gram2_run0_eq : (box17151_9_gram1_left.bind (run row17151Orientation.signs 2 0x30414382)) = box17151_9_gram2_run0 := by decide +kernel

private theorem box17151_9_gram2_run : box17151_9_gram1_left.bind (run row17151Orientation.signs 2 0x30414382) = box17151_9_gram2_run0 :=
  box17151_9_gram2_run0_eq

def box17151_9_gram2 : Tree 12 := .close 2 0x30414382
private theorem box17151_9_gram2_checked : box17151_9_gram2.checkToFrom row17151Orientation.signs (fun _ => false) box17151_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box17151_9_gram2_run (by decide +kernel)

private def box17151_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_9_gram1_right.bind (run row17151Orientation.signs 13 0x1083804381424321402121303298428682934382803284212130))).map Grid.toRows)
private def box17151_9_gram3_run0 : Option (Grid 12) := box17151_9_gram3_run0Rows.map Grid.ofRows
private theorem box17151_9_gram3_run0_eq : (box17151_9_gram1_right.bind (run row17151Orientation.signs 13 0x1083804381424321402121303298428682934382803284212130)) = box17151_9_gram3_run0 := by decide +kernel

private theorem box17151_9_gram3_run : box17151_9_gram1_right.bind (run row17151Orientation.signs 13 0x1083804381424321402121303298428682934382803284212130) = box17151_9_gram3_run0 :=
  box17151_9_gram3_run0_eq

def box17151_9_gram3 : Tree 12 := .close 13 0x1083804381424321402121303298428682934382803284212130
private theorem box17151_9_gram3_checked : box17151_9_gram3.checkToFrom row17151Orientation.signs (fun _ => false) box17151_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box17151_9_gram3_run (by decide +kernel)

def box17151_9_gram1 : Tree 12 := .split 11 0x40a6a0944021a097a0723298a29794b680927092b982 2 3 (66582825032696) box17151_9_gram2 box17151_9_gram3
private theorem box17151_9_gram1_checked : box17151_9_gram1.checkToFrom row17151Orientation.signs (fun _ => false) box17151_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box17151_9_gram1_run box17151_9_gram1_left_eq box17151_9_gram1_right_eq box17151_9_gram2_checked box17151_9_gram3_checked

private def box17151_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_9_gram0_right.bind (run row17151Orientation.signs 31 0x70a940a6a094a0724021214070a940a6a094a0724021214070a940a6a07270a9a09440212140a082a072946274a6a26476b8b795a2949254b96294629452))).map Grid.toRows)
private def box17151_9_gram4_run0 : Option (Grid 12) := box17151_9_gram4_run0Rows.map Grid.ofRows
private theorem box17151_9_gram4_run0_eq : (box17151_9_gram0_right.bind (run row17151Orientation.signs 31 0x70a940a6a094a0724021214070a940a6a094a0724021214070a940a6a07270a9a09440212140a082a072946274a6a26476b8b795a2949254b96294629452)) = box17151_9_gram4_run0 := by decide +kernel

private theorem box17151_9_gram4_run : box17151_9_gram0_right.bind (run row17151Orientation.signs 31 0x70a940a6a094a0724021214070a940a6a094a0724021214070a940a6a07270a9a09440212140a082a072946274a6a26476b8b795a2949254b96294629452) = box17151_9_gram4_run0 :=
  box17151_9_gram4_run0_eq

private def box17151_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_9_gram4_run0 0 0 2 3 (85578146251879) false).map Grid.toRows)
private def box17151_9_gram4_left : Option (Grid 12) := box17151_9_gram4_leftRows.map Grid.ofRows
private theorem box17151_9_gram4_left_eq : splitChild? row17151Orientation.signs box17151_9_gram4_run0 0 0 2 3 (85578146251879) false = box17151_9_gram4_left := by decide +kernel

private def box17151_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_9_gram4_run0 0 0 2 3 (85578146251879) true).map Grid.toRows)
private def box17151_9_gram4_right : Option (Grid 12) := box17151_9_gram4_rightRows.map Grid.ofRows
private theorem box17151_9_gram4_right_eq : splitChild? row17151Orientation.signs box17151_9_gram4_run0 0 0 2 3 (85578146251879) true = box17151_9_gram4_right := by decide +kernel

private def box17151_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_9_gram4_left.bind (run row17151Orientation.signs 21 0xa640a09740a6a064a07270424031431070a940a6a064a0724031431070a940a6a0944382a07240212140))).map Grid.toRows)
private def box17151_9_gram5_run0 : Option (Grid 12) := box17151_9_gram5_run0Rows.map Grid.ofRows
private theorem box17151_9_gram5_run0_eq : (box17151_9_gram4_left.bind (run row17151Orientation.signs 21 0xa640a09740a6a064a07270424031431070a940a6a064a0724031431070a940a6a0944382a07240212140)) = box17151_9_gram5_run0 := by decide +kernel

private theorem box17151_9_gram5_run : box17151_9_gram4_left.bind (run row17151Orientation.signs 21 0xa640a09740a6a064a07270424031431070a940a6a064a0724031431070a940a6a0944382a07240212140) = box17151_9_gram5_run0 :=
  box17151_9_gram5_run0_eq

def box17151_9_gram5 : Tree 12 := .close 21 0xa640a09740a6a064a07270424031431070a940a6a064a0724031431070a940a6a0944382a07240212140
private theorem box17151_9_gram5_checked : box17151_9_gram5.checkToFrom row17151Orientation.signs (fun _ => false) box17151_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box17151_9_gram5_run (by decide +kernel)

private def box17151_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_9_gram4_right.bind (run row17151Orientation.signs 17 0xa47676a4748384627642734274328421432121303210428682648421213043103210))).map Grid.toRows)
private def box17151_9_gram6_run0 : Option (Grid 12) := box17151_9_gram6_run0Rows.map Grid.ofRows
private theorem box17151_9_gram6_run0_eq : (box17151_9_gram4_right.bind (run row17151Orientation.signs 17 0xa47676a4748384627642734274328421432121303210428682648421213043103210)) = box17151_9_gram6_run0 := by decide +kernel

private theorem box17151_9_gram6_run : box17151_9_gram4_right.bind (run row17151Orientation.signs 17 0xa47676a4748384627642734274328421432121303210428682648421213043103210) = box17151_9_gram6_run0 :=
  box17151_9_gram6_run0_eq

def box17151_9_gram6 : Tree 12 := .close 17 0xa47676a4748384627642734274328421432121303210428682648421213043103210
private theorem box17151_9_gram6_checked : box17151_9_gram6.checkToFrom row17151Orientation.signs (fun _ => false) box17151_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box17151_9_gram6_run (by decide +kernel)

def box17151_9_gram4 : Tree 12 := .split 31 0x70a940a6a094a0724021214070a940a6a094a0724021214070a940a6a07270a9a09440212140a082a072946274a6a26476b8b795a2949254b96294629452 2 3 (85578146251879) box17151_9_gram5 box17151_9_gram6
private theorem box17151_9_gram4_checked : box17151_9_gram4.checkToFrom row17151Orientation.signs (fun _ => false) box17151_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box17151_9_gram4_run box17151_9_gram4_left_eq box17151_9_gram4_right_eq box17151_9_gram5_checked box17151_9_gram6_checked

def box17151_9_gram0 : Tree 12 := .split 13 0x8462764282b6428684b2428686b284b2b682708282b6b2864286 2 9 (-123549961880608) box17151_9_gram1 box17151_9_gram4
private theorem box17151_9_gram0_checked : box17151_9_gram0.checkToFrom row17151Orientation.signs (fun _ => false) box17151_9_start = true :=
  Tree.checkToFrom_split_eq box17151_9_gram0_run box17151_9_gram0_left_eq box17151_9_gram0_right_eq box17151_9_gram1_checked box17151_9_gram4_checked

def box17151_9 : CoherenceTree 12 := .box box17151_9_gram0

theorem box17151_9_checked : box17151_9.withAngles row17151Pattern row17151Orientation.signs row17151Cuts
    (fun _ _ => false) (208221114021707, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17151Pattern) (s := row17151Orientation.signs) (cuts := row17151Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 209698857649439)) (t := box17151_9_gram0)
    box17151_9_start_eq box17151_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
