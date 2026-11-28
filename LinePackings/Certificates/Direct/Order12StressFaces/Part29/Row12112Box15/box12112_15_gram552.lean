module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_15_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram418_right.bind (run row12112Orientation.signs 17 0x92718231321072832130321061302130321042536582813251326032823172302130))).map Grid.toRows)
private def box12112_15_gram552_run0 : Option (Grid 12) := box12112_15_gram552_run0Rows.map Grid.ofRows
private theorem box12112_15_gram552_run0_eq : (box12112_15_gram418_right.bind (run row12112Orientation.signs 17 0x92718231321072832130321061302130321042536582813251326032823172302130)) = box12112_15_gram552_run0 := by decide +kernel

private theorem box12112_15_gram552_run : box12112_15_gram418_right.bind (run row12112Orientation.signs 17 0x92718231321072832130321061302130321042536582813251326032823172302130) = box12112_15_gram552_run0 :=
  box12112_15_gram552_run0_eq

private def box12112_15_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram552_run0 0 0 3 6 (63323387106319) false).map Grid.toRows)
private def box12112_15_gram552_left : Option (Grid 12) := box12112_15_gram552_leftRows.map Grid.ofRows
private theorem box12112_15_gram552_left_eq : splitChild? row12112Orientation.signs box12112_15_gram552_run0 0 0 3 6 (63323387106319) false = box12112_15_gram552_left := by decide +kernel

private def box12112_15_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram552_run0 0 0 3 6 (63323387106319) true).map Grid.toRows)
private def box12112_15_gram552_right : Option (Grid 12) := box12112_15_gram552_rightRows.map Grid.ofRows
private theorem box12112_15_gram552_right_eq : splitChild? row12112Orientation.signs box12112_15_gram552_run0 0 0 3 6 (63323387106319) true = box12112_15_gram552_right := by decide +kernel

private def box12112_15_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram552_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_15_gram553_run0 : Option (Grid 12) := box12112_15_gram553_run0Rows.map Grid.ofRows
private theorem box12112_15_gram553_run0_eq : (box12112_15_gram552_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_15_gram553_run0 := by decide +kernel

private theorem box12112_15_gram553_run : box12112_15_gram552_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_15_gram553_run0 :=
  box12112_15_gram553_run0_eq

private def box12112_15_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram553_run0 0 0 3 6 (39420056558376) false).map Grid.toRows)
private def box12112_15_gram553_left : Option (Grid 12) := box12112_15_gram553_leftRows.map Grid.ofRows
private theorem box12112_15_gram553_left_eq : splitChild? row12112Orientation.signs box12112_15_gram553_run0 0 0 3 6 (39420056558376) false = box12112_15_gram553_left := by decide +kernel

private def box12112_15_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram553_run0 0 0 3 6 (39420056558376) true).map Grid.toRows)
private def box12112_15_gram553_right : Option (Grid 12) := box12112_15_gram553_rightRows.map Grid.ofRows
private theorem box12112_15_gram553_right_eq : splitChild? row12112Orientation.signs box12112_15_gram553_run0 0 0 3 6 (39420056558376) true = box12112_15_gram553_right := by decide +kernel

private theorem box12112_15_gram554_run : box12112_15_gram553_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram553_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram553_left

private def box12112_15_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram553_left 0 0 2 8 (-133323438334055) false).map Grid.toRows)
private def box12112_15_gram554_left : Option (Grid 12) := box12112_15_gram554_leftRows.map Grid.ofRows
private theorem box12112_15_gram554_left_eq : splitChild? row12112Orientation.signs box12112_15_gram553_left 0 0 2 8 (-133323438334055) false = box12112_15_gram554_left := by decide +kernel

private def box12112_15_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram553_left 0 0 2 8 (-133323438334055) true).map Grid.toRows)
private def box12112_15_gram554_right : Option (Grid 12) := box12112_15_gram554_rightRows.map Grid.ofRows
private theorem box12112_15_gram554_right_eq : splitChild? row12112Orientation.signs box12112_15_gram553_left 0 0 2 8 (-133323438334055) true = box12112_15_gram554_right := by decide +kernel

private def box12112_15_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram554_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_15_gram555_run0 : Option (Grid 12) := box12112_15_gram555_run0Rows.map Grid.ofRows
private theorem box12112_15_gram555_run0_eq : (box12112_15_gram554_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_15_gram555_run0 := by decide +kernel

private theorem box12112_15_gram555_run : box12112_15_gram554_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_15_gram555_run0 :=
  box12112_15_gram555_run0_eq

def box12112_15_gram555 : Tree 12 := .close 1 0x8032
private theorem box12112_15_gram555_checked : box12112_15_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram554_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram555_run (by decide +kernel)

private theorem box12112_15_gram556_run : box12112_15_gram554_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram554_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram554_right

private def box12112_15_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram554_right 0 0 2 3 (90307699342357) false).map Grid.toRows)
private def box12112_15_gram556_left : Option (Grid 12) := box12112_15_gram556_leftRows.map Grid.ofRows
private theorem box12112_15_gram556_left_eq : splitChild? row12112Orientation.signs box12112_15_gram554_right 0 0 2 3 (90307699342357) false = box12112_15_gram556_left := by decide +kernel

private def box12112_15_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram554_right 0 0 2 3 (90307699342357) true).map Grid.toRows)
private def box12112_15_gram556_right : Option (Grid 12) := box12112_15_gram556_rightRows.map Grid.ofRows
private theorem box12112_15_gram556_right_eq : splitChild? row12112Orientation.signs box12112_15_gram554_right 0 0 2 3 (90307699342357) true = box12112_15_gram556_right := by decide +kernel

private def box12112_15_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram556_left.bind (run row12112Orientation.signs 15 0x619464304031432143919362927142107283918393628132613260322130))).map Grid.toRows)
private def box12112_15_gram557_run0 : Option (Grid 12) := box12112_15_gram557_run0Rows.map Grid.ofRows
private theorem box12112_15_gram557_run0_eq : (box12112_15_gram556_left.bind (run row12112Orientation.signs 15 0x619464304031432143919362927142107283918393628132613260322130)) = box12112_15_gram557_run0 := by decide +kernel

private theorem box12112_15_gram557_run : box12112_15_gram556_left.bind (run row12112Orientation.signs 15 0x619464304031432143919362927142107283918393628132613260322130) = box12112_15_gram557_run0 :=
  box12112_15_gram557_run0_eq

def box12112_15_gram557 : Tree 12 := .close 15 0x619464304031432143919362927142107283918393628132613260322130
private theorem box12112_15_gram557_checked : box12112_15_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram556_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram557_run (by decide +kernel)

private def box12112_15_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram556_right.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_15_gram558_run0 : Option (Grid 12) := box12112_15_gram558_run0Rows.map Grid.ofRows
private theorem box12112_15_gram558_run0_eq : (box12112_15_gram556_right.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_15_gram558_run0 := by decide +kernel

private theorem box12112_15_gram558_run : box12112_15_gram556_right.bind (run row12112Orientation.signs 2 0x82968632) = box12112_15_gram558_run0 :=
  box12112_15_gram558_run0_eq

def box12112_15_gram558 : Tree 12 := .close 2 0x82968632
private theorem box12112_15_gram558_checked : box12112_15_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram556_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram558_run (by decide +kernel)

def box12112_15_gram556 : Tree 12 := .split 0 0x0 2 3 (90307699342357) box12112_15_gram557 box12112_15_gram558
private theorem box12112_15_gram556_checked : box12112_15_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram554_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram556_run box12112_15_gram556_left_eq box12112_15_gram556_right_eq box12112_15_gram557_checked box12112_15_gram558_checked

def box12112_15_gram554 : Tree 12 := .split 0 0x0 2 8 (-133323438334055) box12112_15_gram555 box12112_15_gram556
private theorem box12112_15_gram554_checked : box12112_15_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram553_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram554_run box12112_15_gram554_left_eq box12112_15_gram554_right_eq box12112_15_gram555_checked box12112_15_gram556_checked

private theorem box12112_15_gram559_run : box12112_15_gram553_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram553_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram553_right

private def box12112_15_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram553_right 0 0 2 8 (-133323438334055) false).map Grid.toRows)
private def box12112_15_gram559_left : Option (Grid 12) := box12112_15_gram559_leftRows.map Grid.ofRows
private theorem box12112_15_gram559_left_eq : splitChild? row12112Orientation.signs box12112_15_gram553_right 0 0 2 8 (-133323438334055) false = box12112_15_gram559_left := by decide +kernel

private def box12112_15_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram553_right 0 0 2 8 (-133323438334055) true).map Grid.toRows)
private def box12112_15_gram559_right : Option (Grid 12) := box12112_15_gram559_rightRows.map Grid.ofRows
private theorem box12112_15_gram559_right_eq : splitChild? row12112Orientation.signs box12112_15_gram553_right 0 0 2 8 (-133323438334055) true = box12112_15_gram559_right := by decide +kernel

private def box12112_15_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram559_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_15_gram560_run0 : Option (Grid 12) := box12112_15_gram560_run0Rows.map Grid.ofRows
private theorem box12112_15_gram560_run0_eq : (box12112_15_gram559_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_15_gram560_run0 := by decide +kernel

private theorem box12112_15_gram560_run : box12112_15_gram559_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_15_gram560_run0 :=
  box12112_15_gram560_run0_eq

def box12112_15_gram560 : Tree 12 := .close 1 0x8032
private theorem box12112_15_gram560_checked : box12112_15_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram559_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram560_run (by decide +kernel)

private def box12112_15_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram559_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_15_gram561_run0 : Option (Grid 12) := box12112_15_gram561_run0Rows.map Grid.ofRows
private theorem box12112_15_gram561_run0_eq : (box12112_15_gram559_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_15_gram561_run0 := by decide +kernel

private theorem box12112_15_gram561_run : box12112_15_gram559_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_15_gram561_run0 :=
  box12112_15_gram561_run0_eq

private def box12112_15_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram561_run0 0 0 2 3 (90307699342357) false).map Grid.toRows)
private def box12112_15_gram561_left : Option (Grid 12) := box12112_15_gram561_leftRows.map Grid.ofRows
private theorem box12112_15_gram561_left_eq : splitChild? row12112Orientation.signs box12112_15_gram561_run0 0 0 2 3 (90307699342357) false = box12112_15_gram561_left := by decide +kernel

private def box12112_15_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram561_run0 0 0 2 3 (90307699342357) true).map Grid.toRows)
private def box12112_15_gram561_right : Option (Grid 12) := box12112_15_gram561_rightRows.map Grid.ofRows
private theorem box12112_15_gram561_right_eq : splitChild? row12112Orientation.signs box12112_15_gram561_run0 0 0 2 3 (90307699342357) true = box12112_15_gram561_right := by decide +kernel

private def box12112_15_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram561_left.bind (run row12112Orientation.signs 14 0x30616194643040314321439142109183936281326132603292712130))).map Grid.toRows)
private def box12112_15_gram562_run0 : Option (Grid 12) := box12112_15_gram562_run0Rows.map Grid.ofRows
private theorem box12112_15_gram562_run0_eq : (box12112_15_gram561_left.bind (run row12112Orientation.signs 14 0x30616194643040314321439142109183936281326132603292712130)) = box12112_15_gram562_run0 := by decide +kernel

private theorem box12112_15_gram562_run : box12112_15_gram561_left.bind (run row12112Orientation.signs 14 0x30616194643040314321439142109183936281326132603292712130) = box12112_15_gram562_run0 :=
  box12112_15_gram562_run0_eq

def box12112_15_gram562 : Tree 12 := .close 14 0x30616194643040314321439142109183936281326132603292712130
private theorem box12112_15_gram562_checked : box12112_15_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram561_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram562_run (by decide +kernel)

private def box12112_15_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram561_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_15_gram563_run0 : Option (Grid 12) := box12112_15_gram563_run0Rows.map Grid.ofRows
private theorem box12112_15_gram563_run0_eq : (box12112_15_gram561_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_15_gram563_run0 := by decide +kernel

private theorem box12112_15_gram563_run : box12112_15_gram561_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_15_gram563_run0 :=
  box12112_15_gram563_run0_eq

def box12112_15_gram563 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_15_gram563_checked : box12112_15_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram561_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram563_run (by decide +kernel)

def box12112_15_gram561 : Tree 12 := .split 2 0x91727285 2 3 (90307699342357) box12112_15_gram562 box12112_15_gram563
private theorem box12112_15_gram561_checked : box12112_15_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram559_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram561_run box12112_15_gram561_left_eq box12112_15_gram561_right_eq box12112_15_gram562_checked box12112_15_gram563_checked

def box12112_15_gram559 : Tree 12 := .split 0 0x0 2 8 (-133323438334055) box12112_15_gram560 box12112_15_gram561
private theorem box12112_15_gram559_checked : box12112_15_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram553_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram559_run box12112_15_gram559_left_eq box12112_15_gram559_right_eq box12112_15_gram560_checked box12112_15_gram561_checked

def box12112_15_gram553 : Tree 12 := .split 6 0x752151325120506365326032 3 6 (39420056558376) box12112_15_gram554 box12112_15_gram559
private theorem box12112_15_gram553_checked : box12112_15_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram552_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram553_run box12112_15_gram553_left_eq box12112_15_gram553_right_eq box12112_15_gram554_checked box12112_15_gram559_checked

private theorem box12112_15_gram564_run : box12112_15_gram552_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram552_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram552_right

private def box12112_15_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram552_right 0 0 3 6 (87226717654262) false).map Grid.toRows)
private def box12112_15_gram564_left : Option (Grid 12) := box12112_15_gram564_leftRows.map Grid.ofRows
private theorem box12112_15_gram564_left_eq : splitChild? row12112Orientation.signs box12112_15_gram552_right 0 0 3 6 (87226717654262) false = box12112_15_gram564_left := by decide +kernel

private def box12112_15_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram552_right 0 0 3 6 (87226717654262) true).map Grid.toRows)
private def box12112_15_gram564_right : Option (Grid 12) := box12112_15_gram564_rightRows.map Grid.ofRows
private theorem box12112_15_gram564_right_eq : splitChild? row12112Orientation.signs box12112_15_gram552_right 0 0 3 6 (87226717654262) true = box12112_15_gram564_right := by decide +kernel

private def box12112_15_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram564_left.bind (run row12112Orientation.signs 8 0x75217285513275215120506365326032))).map Grid.toRows)
private def box12112_15_gram565_run0 : Option (Grid 12) := box12112_15_gram565_run0Rows.map Grid.ofRows
private theorem box12112_15_gram565_run0_eq : (box12112_15_gram564_left.bind (run row12112Orientation.signs 8 0x75217285513275215120506365326032)) = box12112_15_gram565_run0 := by decide +kernel

private theorem box12112_15_gram565_run : box12112_15_gram564_left.bind (run row12112Orientation.signs 8 0x75217285513275215120506365326032) = box12112_15_gram565_run0 :=
  box12112_15_gram565_run0_eq

private def box12112_15_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram565_run0 0 0 2 8 (-133323438334055) false).map Grid.toRows)
private def box12112_15_gram565_left : Option (Grid 12) := box12112_15_gram565_leftRows.map Grid.ofRows
private theorem box12112_15_gram565_left_eq : splitChild? row12112Orientation.signs box12112_15_gram565_run0 0 0 2 8 (-133323438334055) false = box12112_15_gram565_left := by decide +kernel

private def box12112_15_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram565_run0 0 0 2 8 (-133323438334055) true).map Grid.toRows)
private def box12112_15_gram565_right : Option (Grid 12) := box12112_15_gram565_rightRows.map Grid.ofRows
private theorem box12112_15_gram565_right_eq : splitChild? row12112Orientation.signs box12112_15_gram565_run0 0 0 2 8 (-133323438334055) true = box12112_15_gram565_right := by decide +kernel

private def box12112_15_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram565_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_15_gram566_run0 : Option (Grid 12) := box12112_15_gram566_run0Rows.map Grid.ofRows
private theorem box12112_15_gram566_run0_eq : (box12112_15_gram565_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_15_gram566_run0 := by decide +kernel

private theorem box12112_15_gram566_run : box12112_15_gram565_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_15_gram566_run0 :=
  box12112_15_gram566_run0_eq

def box12112_15_gram566 : Tree 12 := .close 1 0x8032
private theorem box12112_15_gram566_checked : box12112_15_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram565_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram566_run (by decide +kernel)

private def box12112_15_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram565_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b372b2637285))).map Grid.toRows)
private def box12112_15_gram567_run0 : Option (Grid 12) := box12112_15_gram567_run0Rows.map Grid.ofRows
private theorem box12112_15_gram567_run0_eq : (box12112_15_gram565_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b372b2637285)) = box12112_15_gram567_run0 := by decide +kernel

private theorem box12112_15_gram567_run : box12112_15_gram565_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b372b2637285) = box12112_15_gram567_run0 :=
  box12112_15_gram567_run0_eq

private def box12112_15_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram567_run0 0 0 2 3 (90307699342357) false).map Grid.toRows)
private def box12112_15_gram567_left : Option (Grid 12) := box12112_15_gram567_leftRows.map Grid.ofRows
private theorem box12112_15_gram567_left_eq : splitChild? row12112Orientation.signs box12112_15_gram567_run0 0 0 2 3 (90307699342357) false = box12112_15_gram567_left := by decide +kernel

private def box12112_15_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram567_run0 0 0 2 3 (90307699342357) true).map Grid.toRows)
private def box12112_15_gram567_right : Option (Grid 12) := box12112_15_gram567_rightRows.map Grid.ofRows
private theorem box12112_15_gram567_right_eq : splitChild? row12112Orientation.signs box12112_15_gram567_run0 0 0 2 3 (90307699342357) true = box12112_15_gram567_right := by decide +kernel

private def box12112_15_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram567_left.bind (run row12112Orientation.signs 32 0xb27472b342b3b2634263645374b2b372b342b432425174214321423074ba54ba4296b563b263b372b432743140314321643042304210b263b3724031a7214321b263b3724391a2514210a1947283b263b3729362916265326132513260322130))).map Grid.toRows)
private def box12112_15_gram568_run0 : Option (Grid 12) := box12112_15_gram568_run0Rows.map Grid.ofRows
private theorem box12112_15_gram568_run0_eq : (box12112_15_gram567_left.bind (run row12112Orientation.signs 32 0xb27472b342b3b2634263645374b2b372b342b432425174214321423074ba54ba4296b563b263b372b432743140314321643042304210b263b3724031a7214321b263b3724391a2514210a1947283b263b3729362916265326132513260322130)) = box12112_15_gram568_run0 := by decide +kernel

private def box12112_15_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram568_run0.bind (run row12112Orientation.signs 16 0xb27472b342b3b2634263645374b2b372b342b432425174214321423074ba54ba))).map Grid.toRows)
private def box12112_15_gram568_run32 : Option (Grid 12) := box12112_15_gram568_run32Rows.map Grid.ofRows
private theorem box12112_15_gram568_run32_eq : (box12112_15_gram568_run0.bind (run row12112Orientation.signs 16 0xb27472b342b3b2634263645374b2b372b342b432425174214321423074ba54ba)) = box12112_15_gram568_run32 := by decide +kernel

private theorem box12112_15_gram568_run : box12112_15_gram567_left.bind (run row12112Orientation.signs 48 0xb27472b342b3b2634263645374b2b372b342b432425174214321423074ba54ba4296b563b263b372b432743140314321643042304210b263b3724031a7214321b263b3724391a2514210a1947283b263b3729362916265326132513260322130) = box12112_15_gram568_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb27472b342b3b2634263645374b2b372b342b432425174214321423074ba54ba4296b563b263b372b432743140314321643042304210b263b3724031a7214321b263b3724391a2514210a1947283b263b3729362916265326132513260322130 box12112_15_gram568_run0_eq (box12112_15_gram568_run32_eq)

def box12112_15_gram568 : Tree 12 := .close 48 0xb27472b342b3b2634263645374b2b372b342b432425174214321423074ba54ba4296b563b263b372b432743140314321643042304210b263b3724031a7214321b263b3724391a2514210a1947283b263b3729362916265326132513260322130
private theorem box12112_15_gram568_checked : box12112_15_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram567_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram568_run (by decide +kernel)

private def box12112_15_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram567_right.bind (run row12112Orientation.signs 32 0x83108196809690869183938293628632813261326032927190718031703186902130321092867183869291729062863281326032927190718031703170212130321092867283918371839362863281322130))).map Grid.toRows)
private def box12112_15_gram569_run0 : Option (Grid 12) := box12112_15_gram569_run0Rows.map Grid.ofRows
private theorem box12112_15_gram569_run0_eq : (box12112_15_gram567_right.bind (run row12112Orientation.signs 32 0x83108196809690869183938293628632813261326032927190718031703186902130321092867183869291729062863281326032927190718031703170212130321092867283918371839362863281322130)) = box12112_15_gram569_run0 := by decide +kernel

private def box12112_15_gram569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram569_run0.bind (run row12112Orientation.signs 9 0x831081968096908691839382936286328132))).map Grid.toRows)
private def box12112_15_gram569_run32 : Option (Grid 12) := box12112_15_gram569_run32Rows.map Grid.ofRows
private theorem box12112_15_gram569_run32_eq : (box12112_15_gram569_run0.bind (run row12112Orientation.signs 9 0x831081968096908691839382936286328132)) = box12112_15_gram569_run32 := by decide +kernel

private theorem box12112_15_gram569_run : box12112_15_gram567_right.bind (run row12112Orientation.signs 41 0x83108196809690869183938293628632813261326032927190718031703186902130321092867183869291729062863281326032927190718031703170212130321092867283918371839362863281322130) = box12112_15_gram569_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x83108196809690869183938293628632813261326032927190718031703186902130321092867183869291729062863281326032927190718031703170212130321092867283918371839362863281322130 box12112_15_gram569_run0_eq (box12112_15_gram569_run32_eq)

def box12112_15_gram569 : Tree 12 := .close 41 0x83108196809690869183938293628632813261326032927190718031703186902130321092867183869291729062863281326032927190718031703170212130321092867283918371839362863281322130
private theorem box12112_15_gram569_checked : box12112_15_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram567_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram569_run (by decide +kernel)

def box12112_15_gram567 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372b263b372b2637285 2 3 (90307699342357) box12112_15_gram568 box12112_15_gram569
private theorem box12112_15_gram567_checked : box12112_15_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram565_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram567_run box12112_15_gram567_left_eq box12112_15_gram567_right_eq box12112_15_gram568_checked box12112_15_gram569_checked

def box12112_15_gram565 : Tree 12 := .split 8 0x75217285513275215120506365326032 2 8 (-133323438334055) box12112_15_gram566 box12112_15_gram567
private theorem box12112_15_gram565_checked : box12112_15_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram564_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram565_run box12112_15_gram565_left_eq box12112_15_gram565_right_eq box12112_15_gram566_checked box12112_15_gram567_checked

private def box12112_15_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram564_right.bind (run row12112Orientation.signs 15 0x40317521b1207285b0635132439175215120506393629162653261326032))).map Grid.toRows)
private def box12112_15_gram570_run0 : Option (Grid 12) := box12112_15_gram570_run0Rows.map Grid.ofRows
private theorem box12112_15_gram570_run0_eq : (box12112_15_gram564_right.bind (run row12112Orientation.signs 15 0x40317521b1207285b0635132439175215120506393629162653261326032)) = box12112_15_gram570_run0 := by decide +kernel

private theorem box12112_15_gram570_run : box12112_15_gram564_right.bind (run row12112Orientation.signs 15 0x40317521b1207285b0635132439175215120506393629162653261326032) = box12112_15_gram570_run0 :=
  box12112_15_gram570_run0_eq

private def box12112_15_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram570_run0 0 0 2 8 (-133323438334055) false).map Grid.toRows)
private def box12112_15_gram570_left : Option (Grid 12) := box12112_15_gram570_leftRows.map Grid.ofRows
private theorem box12112_15_gram570_left_eq : splitChild? row12112Orientation.signs box12112_15_gram570_run0 0 0 2 8 (-133323438334055) false = box12112_15_gram570_left := by decide +kernel

private def box12112_15_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram570_run0 0 0 2 8 (-133323438334055) true).map Grid.toRows)
private def box12112_15_gram570_right : Option (Grid 12) := box12112_15_gram570_rightRows.map Grid.ofRows
private theorem box12112_15_gram570_right_eq : splitChild? row12112Orientation.signs box12112_15_gram570_run0 0 0 2 8 (-133323438334055) true = box12112_15_gram570_right := by decide +kernel

private def box12112_15_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram570_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_15_gram571_run0 : Option (Grid 12) := box12112_15_gram571_run0Rows.map Grid.ofRows
private theorem box12112_15_gram571_run0_eq : (box12112_15_gram570_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_15_gram571_run0 := by decide +kernel

private theorem box12112_15_gram571_run : box12112_15_gram570_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_15_gram571_run0 :=
  box12112_15_gram571_run0_eq

def box12112_15_gram571 : Tree 12 := .close 1 0x8032
private theorem box12112_15_gram571_checked : box12112_15_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram570_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram571_run (by decide +kernel)

private def box12112_15_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram570_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863))).map Grid.toRows)
private def box12112_15_gram572_run0 : Option (Grid 12) := box12112_15_gram572_run0Rows.map Grid.ofRows
private theorem box12112_15_gram572_run0_eq : (box12112_15_gram570_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863)) = box12112_15_gram572_run0 := by decide +kernel

private theorem box12112_15_gram572_run : box12112_15_gram570_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863) = box12112_15_gram572_run0 :=
  box12112_15_gram572_run0_eq

private def box12112_15_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram572_run0 0 0 2 3 (90307699342357) false).map Grid.toRows)
private def box12112_15_gram572_left : Option (Grid 12) := box12112_15_gram572_leftRows.map Grid.ofRows
private theorem box12112_15_gram572_left_eq : splitChild? row12112Orientation.signs box12112_15_gram572_run0 0 0 2 3 (90307699342357) false = box12112_15_gram572_left := by decide +kernel

private def box12112_15_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram572_run0 0 0 2 3 (90307699342357) true).map Grid.toRows)
private def box12112_15_gram572_right : Option (Grid 12) := box12112_15_gram572_rightRows.map Grid.ofRows
private theorem box12112_15_gram572_right_eq : splitChild? row12112Orientation.signs box12112_15_gram572_run0 0 0 2 3 (90307699342357) true = box12112_15_gram572_right := by decide +kernel

private def box12112_15_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram572_left.bind (run row12112Orientation.signs 32 0xb241b42142304296b263b372b172b432b13264514321421054bab563b263b372b362b43240314321b263b372439142107283b263b372b362936291626532613251322130))).map Grid.toRows)
private def box12112_15_gram573_run0 : Option (Grid 12) := box12112_15_gram573_run0Rows.map Grid.ofRows
private theorem box12112_15_gram573_run0_eq : (box12112_15_gram572_left.bind (run row12112Orientation.signs 32 0xb241b42142304296b263b372b172b432b13264514321421054bab563b263b372b362b43240314321b263b372439142107283b263b372b362936291626532613251322130)) = box12112_15_gram573_run0 := by decide +kernel

private def box12112_15_gram573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram573_run0.bind (run row12112Orientation.signs 2 0xb241b421))).map Grid.toRows)
private def box12112_15_gram573_run32 : Option (Grid 12) := box12112_15_gram573_run32Rows.map Grid.ofRows
private theorem box12112_15_gram573_run32_eq : (box12112_15_gram573_run0.bind (run row12112Orientation.signs 2 0xb241b421)) = box12112_15_gram573_run32 := by decide +kernel

private theorem box12112_15_gram573_run : box12112_15_gram572_left.bind (run row12112Orientation.signs 34 0xb241b42142304296b263b372b172b432b13264514321421054bab563b263b372b362b43240314321b263b372439142107283b263b372b362936291626532613251322130) = box12112_15_gram573_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb241b42142304296b263b372b172b432b13264514321421054bab563b263b372b362b43240314321b263b372439142107283b263b372b362936291626532613251322130 box12112_15_gram573_run0_eq (box12112_15_gram573_run32_eq)

def box12112_15_gram573 : Tree 12 := .close 34 0xb241b42142304296b263b372b172b432b13264514321421054bab563b263b372b362b43240314321b263b372439142107283b263b372b362936291626532613251322130
private theorem box12112_15_gram573_checked : box12112_15_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram572_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram573_run (by decide +kernel)

private def box12112_15_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram572_right.bind (run row12112Orientation.signs 32 0x2183817371b2b14242b14251b241b4214230213032105182b172b4328132513242514031432121304210321072837183b2635182b3728132513243818431213032107283b2634253b3825382b37281322130))).map Grid.toRows)
private def box12112_15_gram574_run0 : Option (Grid 12) := box12112_15_gram574_run0Rows.map Grid.ofRows
private theorem box12112_15_gram574_run0_eq : (box12112_15_gram572_right.bind (run row12112Orientation.signs 32 0x2183817371b2b14242b14251b241b4214230213032105182b172b4328132513242514031432121304210321072837183b2635182b3728132513243818431213032107283b2634253b3825382b37281322130)) = box12112_15_gram574_run0 := by decide +kernel

private def box12112_15_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram574_run0.bind (run row12112Orientation.signs 9 0x2183817371b2b14242b14251b241b4214230))).map Grid.toRows)
private def box12112_15_gram574_run32 : Option (Grid 12) := box12112_15_gram574_run32Rows.map Grid.ofRows
private theorem box12112_15_gram574_run32_eq : (box12112_15_gram574_run0.bind (run row12112Orientation.signs 9 0x2183817371b2b14242b14251b241b4214230)) = box12112_15_gram574_run32 := by decide +kernel

private theorem box12112_15_gram574_run : box12112_15_gram572_right.bind (run row12112Orientation.signs 41 0x2183817371b2b14242b14251b241b4214230213032105182b172b4328132513242514031432121304210321072837183b2635182b3728132513243818431213032107283b2634253b3825382b37281322130) = box12112_15_gram574_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x2183817371b2b14242b14251b241b4214230213032105182b172b4328132513242514031432121304210321072837183b2635182b3728132513243818431213032107283b2634253b3825382b37281322130 box12112_15_gram574_run0_eq (box12112_15_gram574_run32_eq)

def box12112_15_gram574 : Tree 12 := .close 41 0x2183817371b2b14242b14251b241b4214230213032105182b172b4328132513242514031432121304210321072837183b2635182b3728132513243818431213032107283b2634253b3825382b37281322130
private theorem box12112_15_gram574_checked : box12112_15_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram572_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram574_run (by decide +kernel)

def box12112_15_gram572 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863 2 3 (90307699342357) box12112_15_gram573 box12112_15_gram574
private theorem box12112_15_gram572_checked : box12112_15_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram570_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram572_run box12112_15_gram572_left_eq box12112_15_gram572_right_eq box12112_15_gram573_checked box12112_15_gram574_checked

def box12112_15_gram570 : Tree 12 := .split 15 0x40317521b1207285b0635132439175215120506393629162653261326032 2 8 (-133323438334055) box12112_15_gram571 box12112_15_gram572
private theorem box12112_15_gram570_checked : box12112_15_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram564_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram570_run box12112_15_gram570_left_eq box12112_15_gram570_right_eq box12112_15_gram571_checked box12112_15_gram572_checked

def box12112_15_gram564 : Tree 12 := .split 0 0x0 3 6 (87226717654262) box12112_15_gram565 box12112_15_gram570
private theorem box12112_15_gram564_checked : box12112_15_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram552_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram564_run box12112_15_gram564_left_eq box12112_15_gram564_right_eq box12112_15_gram565_checked box12112_15_gram570_checked

def box12112_15_gram552 : Tree 12 := .split 17 0x92718231321072832130321061302130321042536582813251326032823172302130 3 6 (63323387106319) box12112_15_gram553 box12112_15_gram564
theorem box12112_15_gram552_checked : box12112_15_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram418_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram552_run box12112_15_gram552_left_eq box12112_15_gram552_right_eq box12112_15_gram553_checked box12112_15_gram564_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
