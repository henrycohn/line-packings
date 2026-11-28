module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_5_gram468_run : box12112_5_gram452_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram452_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram452_right

private def box12112_5_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram452_right 0 0 2 3 (82819793119444) false).map Grid.toRows)
private def box12112_5_gram468_left : Option (Grid 12) := box12112_5_gram468_leftRows.map Grid.ofRows
private theorem box12112_5_gram468_left_eq : splitChild? row12112Orientation.signs box12112_5_gram452_right 0 0 2 3 (82819793119444) false = box12112_5_gram468_left := by decide +kernel

private def box12112_5_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram452_right 0 0 2 3 (82819793119444) true).map Grid.toRows)
private def box12112_5_gram468_right : Option (Grid 12) := box12112_5_gram468_rightRows.map Grid.ofRows
private theorem box12112_5_gram468_right_eq : splitChild? row12112Orientation.signs box12112_5_gram452_right 0 0 2 3 (82819793119444) true = box12112_5_gram468_right := by decide +kernel

private def box12112_5_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram468_left.bind (run row12112Orientation.signs 3 0xb387b873b362))).map Grid.toRows)
private def box12112_5_gram469_run0 : Option (Grid 12) := box12112_5_gram469_run0Rows.map Grid.ofRows
private theorem box12112_5_gram469_run0_eq : (box12112_5_gram468_left.bind (run row12112Orientation.signs 3 0xb387b873b362)) = box12112_5_gram469_run0 := by decide +kernel

private theorem box12112_5_gram469_run : box12112_5_gram468_left.bind (run row12112Orientation.signs 3 0xb387b873b362) = box12112_5_gram469_run0 :=
  box12112_5_gram469_run0_eq

private def box12112_5_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram469_run0 0 0 3 6 (156536074337516) false).map Grid.toRows)
private def box12112_5_gram469_left : Option (Grid 12) := box12112_5_gram469_leftRows.map Grid.ofRows
private theorem box12112_5_gram469_left_eq : splitChild? row12112Orientation.signs box12112_5_gram469_run0 0 0 3 6 (156536074337516) false = box12112_5_gram469_left := by decide +kernel

private def box12112_5_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram469_run0 0 0 3 6 (156536074337516) true).map Grid.toRows)
private def box12112_5_gram469_right : Option (Grid 12) := box12112_5_gram469_rightRows.map Grid.ofRows
private theorem box12112_5_gram469_right_eq : splitChild? row12112Orientation.signs box12112_5_gram469_run0 0 0 3 6 (156536074337516) true = box12112_5_gram469_right := by decide +kernel

private def box12112_5_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram469_left.bind (run row12112Orientation.signs 32 0xb873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b8738673b2636130))).map Grid.toRows)
private def box12112_5_gram470_run0 : Option (Grid 12) := box12112_5_gram470_run0Rows.map Grid.ofRows
private theorem box12112_5_gram470_run0_eq : (box12112_5_gram469_left.bind (run row12112Orientation.signs 32 0xb873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b8738673b2636130)) = box12112_5_gram470_run0 := by decide +kernel

private def box12112_5_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram470_run0.bind (run row12112Orientation.signs 17 0xb873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263))).map Grid.toRows)
private def box12112_5_gram470_run32 : Option (Grid 12) := box12112_5_gram470_run32Rows.map Grid.ofRows
private theorem box12112_5_gram470_run32_eq : (box12112_5_gram470_run0.bind (run row12112Orientation.signs 17 0xb873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263)) = box12112_5_gram470_run32 := by decide +kernel

private theorem box12112_5_gram470_run : box12112_5_gram469_left.bind (run row12112Orientation.signs 49 0xb873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b8738673b2636130) = box12112_5_gram470_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b8738673b2636130 box12112_5_gram470_run0_eq (box12112_5_gram470_run32_eq)

private def box12112_5_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram470_run32 0 0 2 8 (-71224583226140) false).map Grid.toRows)
private def box12112_5_gram470_left : Option (Grid 12) := box12112_5_gram470_leftRows.map Grid.ofRows
private theorem box12112_5_gram470_left_eq : splitChild? row12112Orientation.signs box12112_5_gram470_run32 0 0 2 8 (-71224583226140) false = box12112_5_gram470_left := by decide +kernel

private def box12112_5_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram470_run32 0 0 2 8 (-71224583226140) true).map Grid.toRows)
private def box12112_5_gram470_right : Option (Grid 12) := box12112_5_gram470_rightRows.map Grid.ofRows
private theorem box12112_5_gram470_right_eq : splitChild? row12112Orientation.signs box12112_5_gram470_run32 0 0 2 8 (-71224583226140) true = box12112_5_gram470_right := by decide +kernel

private def box12112_5_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram470_left.bind (run row12112Orientation.signs 14 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b362))).map Grid.toRows)
private def box12112_5_gram471_run0 : Option (Grid 12) := box12112_5_gram471_run0Rows.map Grid.ofRows
private theorem box12112_5_gram471_run0_eq : (box12112_5_gram470_left.bind (run row12112Orientation.signs 14 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b362)) = box12112_5_gram471_run0 := by decide +kernel

private theorem box12112_5_gram471_run : box12112_5_gram470_left.bind (run row12112Orientation.signs 14 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b362) = box12112_5_gram471_run0 :=
  box12112_5_gram471_run0_eq

private def box12112_5_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram471_run0 0 0 2 3 (57486697003380) false).map Grid.toRows)
private def box12112_5_gram471_left : Option (Grid 12) := box12112_5_gram471_leftRows.map Grid.ofRows
private theorem box12112_5_gram471_left_eq : splitChild? row12112Orientation.signs box12112_5_gram471_run0 0 0 2 3 (57486697003380) false = box12112_5_gram471_left := by decide +kernel

private def box12112_5_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram471_run0 0 0 2 3 (57486697003380) true).map Grid.toRows)
private def box12112_5_gram471_right : Option (Grid 12) := box12112_5_gram471_rightRows.map Grid.ofRows
private theorem box12112_5_gram471_right_eq : splitChild? row12112Orientation.signs box12112_5_gram471_run0 0 0 2 3 (57486697003380) true = box12112_5_gram471_right := by decide +kernel

private def box12112_5_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram471_left.bind (run row12112Orientation.signs 4 0xb873b382b362b832))).map Grid.toRows)
private def box12112_5_gram472_run0 : Option (Grid 12) := box12112_5_gram472_run0Rows.map Grid.ofRows
private theorem box12112_5_gram472_run0_eq : (box12112_5_gram471_left.bind (run row12112Orientation.signs 4 0xb873b382b362b832)) = box12112_5_gram472_run0 := by decide +kernel

private theorem box12112_5_gram472_run : box12112_5_gram471_left.bind (run row12112Orientation.signs 4 0xb873b382b362b832) = box12112_5_gram472_run0 :=
  box12112_5_gram472_run0_eq

def box12112_5_gram472 : Tree 12 := .close 4 0xb873b382b362b832
private theorem box12112_5_gram472_checked : box12112_5_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram471_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram472_run (by decide +kernel)

private def box12112_5_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram471_right.bind (run row12112Orientation.signs 9 0x318281328231813081628062613260322130))).map Grid.toRows)
private def box12112_5_gram473_run0 : Option (Grid 12) := box12112_5_gram473_run0Rows.map Grid.ofRows
private theorem box12112_5_gram473_run0_eq : (box12112_5_gram471_right.bind (run row12112Orientation.signs 9 0x318281328231813081628062613260322130)) = box12112_5_gram473_run0 := by decide +kernel

private theorem box12112_5_gram473_run : box12112_5_gram471_right.bind (run row12112Orientation.signs 9 0x318281328231813081628062613260322130) = box12112_5_gram473_run0 :=
  box12112_5_gram473_run0_eq

def box12112_5_gram473 : Tree 12 := .close 9 0x318281328231813081628062613260322130
private theorem box12112_5_gram473_checked : box12112_5_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram471_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram473_run (by decide +kernel)

def box12112_5_gram471 : Tree 12 := .split 14 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b362 2 3 (57486697003380) box12112_5_gram472 box12112_5_gram473
private theorem box12112_5_gram471_checked : box12112_5_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram470_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram471_run box12112_5_gram471_left_eq box12112_5_gram471_right_eq box12112_5_gram472_checked box12112_5_gram473_checked

private def box12112_5_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram470_right.bind (run row12112Orientation.signs 3 0xb382b362b832))).map Grid.toRows)
private def box12112_5_gram474_run0 : Option (Grid 12) := box12112_5_gram474_run0Rows.map Grid.ofRows
private theorem box12112_5_gram474_run0_eq : (box12112_5_gram470_right.bind (run row12112Orientation.signs 3 0xb382b362b832)) = box12112_5_gram474_run0 := by decide +kernel

private theorem box12112_5_gram474_run : box12112_5_gram470_right.bind (run row12112Orientation.signs 3 0xb382b362b832) = box12112_5_gram474_run0 :=
  box12112_5_gram474_run0_eq

def box12112_5_gram474 : Tree 12 := .close 3 0xb382b362b832
private theorem box12112_5_gram474_checked : box12112_5_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram470_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram474_run (by decide +kernel)

def box12112_5_gram470 : Tree 12 := .split 49 0xb873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b8738673b2636130 2 8 (-71224583226140) box12112_5_gram471 box12112_5_gram474
private theorem box12112_5_gram470_checked : box12112_5_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram469_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram470_run box12112_5_gram470_left_eq box12112_5_gram470_right_eq box12112_5_gram471_checked box12112_5_gram474_checked

private def box12112_5_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram469_right.bind (run row12112Orientation.signs 8 0x2183816261326130213032b660838673))).map Grid.toRows)
private def box12112_5_gram475_run0 : Option (Grid 12) := box12112_5_gram475_run0Rows.map Grid.ofRows
private theorem box12112_5_gram475_run0_eq : (box12112_5_gram469_right.bind (run row12112Orientation.signs 8 0x2183816261326130213032b660838673)) = box12112_5_gram475_run0 := by decide +kernel

private theorem box12112_5_gram475_run : box12112_5_gram469_right.bind (run row12112Orientation.signs 8 0x2183816261326130213032b660838673) = box12112_5_gram475_run0 :=
  box12112_5_gram475_run0_eq

def box12112_5_gram475 : Tree 12 := .close 8 0x2183816261326130213032b660838673
private theorem box12112_5_gram475_checked : box12112_5_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram469_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram475_run (by decide +kernel)

def box12112_5_gram469 : Tree 12 := .split 3 0xb387b873b362 3 6 (156536074337516) box12112_5_gram470 box12112_5_gram475
private theorem box12112_5_gram469_checked : box12112_5_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram468_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram469_run box12112_5_gram469_left_eq box12112_5_gram469_right_eq box12112_5_gram470_checked box12112_5_gram475_checked

private def box12112_5_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram468_right.bind (run row12112Orientation.signs 32 0xb387a194b873b173b26351826082936291625132603292718231723163217280b387518671837083b87365826182b3628162b062806261326032b387b276b87386739172b36276217280213032105198b387b2767083b873958270329271823172317621b38772837183b873b36281628062823121303210b387b29686738162613260329271823176212130321072837183b8738673b3629162816292718231762121303210728371838673916281626132927182317621213032107283867381627632613282312130321086738162763261322130612032107283867321303210425372302130))).map Grid.toRows)
private def box12112_5_gram476_run0 : Option (Grid 12) := box12112_5_gram476_run0Rows.map Grid.ofRows
private theorem box12112_5_gram476_run0_eq : (box12112_5_gram468_right.bind (run row12112Orientation.signs 32 0xb387a194b873b173b26351826082936291625132603292718231723163217280b387518671837083b87365826182b3628162b062806261326032b387b276b87386739172b36276217280213032105198b387b2767083b873958270329271823172317621b38772837183b873b36281628062823121303210b387b29686738162613260329271823176212130321072837183b8738673b3629162816292718231762121303210728371838673916281626132927182317621213032107283867381627632613282312130321086738162763261322130612032107283867321303210425372302130)) = box12112_5_gram476_run0 := by decide +kernel

private def box12112_5_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram476_run0.bind (run row12112Orientation.signs 32 0xb387a194b873b173b26351826082936291625132603292718231723163217280b387518671837083b87365826182b3628162b062806261326032b387b276b87386739172b36276217280213032105198b387b2767083b873958270329271823172317621b38772837183b873b36281628062823121303210b387b29686738162613260329271823176212130321072837183b8738673b36291628162927182317621213032107283))).map Grid.toRows)
private def box12112_5_gram476_run32 : Option (Grid 12) := box12112_5_gram476_run32Rows.map Grid.ofRows
private theorem box12112_5_gram476_run32_eq : (box12112_5_gram476_run0.bind (run row12112Orientation.signs 32 0xb387a194b873b173b26351826082936291625132603292718231723163217280b387518671837083b87365826182b3628162b062806261326032b387b276b87386739172b36276217280213032105198b387b2767083b873958270329271823172317621b38772837183b873b36281628062823121303210b387b29686738162613260329271823176212130321072837183b8738673b36291628162927182317621213032107283)) = box12112_5_gram476_run32 := by decide +kernel

private def box12112_5_gram476_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram476_run32.bind (run row12112Orientation.signs 32 0xb387a194b873b173b26351826082936291625132603292718231723163217280b387518671837083b87365826182b3628162b062806261326032b387b276b87386739172b36276217280213032105198b387b2767083b873958270329271823172317621b3877283))).map Grid.toRows)
private def box12112_5_gram476_run64 : Option (Grid 12) := box12112_5_gram476_run64Rows.map Grid.ofRows
private theorem box12112_5_gram476_run64_eq : (box12112_5_gram476_run32.bind (run row12112Orientation.signs 32 0xb387a194b873b173b26351826082936291625132603292718231723163217280b387518671837083b87365826182b3628162b062806261326032b387b276b87386739172b36276217280213032105198b387b2767083b873958270329271823172317621b3877283)) = box12112_5_gram476_run64 := by decide +kernel

private def box12112_5_gram476_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram476_run64.bind (run row12112Orientation.signs 20 0xb387a194b873b173b26351826082936291625132603292718231723163217280b387518671837083))).map Grid.toRows)
private def box12112_5_gram476_run96 : Option (Grid 12) := box12112_5_gram476_run96Rows.map Grid.ofRows
private theorem box12112_5_gram476_run96_eq : (box12112_5_gram476_run64.bind (run row12112Orientation.signs 20 0xb387a194b873b173b26351826082936291625132603292718231723163217280b387518671837083)) = box12112_5_gram476_run96 := by decide +kernel

private theorem box12112_5_gram476_run : box12112_5_gram468_right.bind (run row12112Orientation.signs 116 0xb387a194b873b173b26351826082936291625132603292718231723163217280b387518671837083b87365826182b3628162b062806261326032b387b276b87386739172b36276217280213032105198b387b2767083b873958270329271823172317621b38772837183b873b36281628062823121303210b387b29686738162613260329271823176212130321072837183b8738673b3629162816292718231762121303210728371838673916281626132927182317621213032107283867381627632613282312130321086738162763261322130612032107283867321303210425372302130) = box12112_5_gram476_run96 :=
  run_from_eq row12112Orientation.signs 32 84 0xb387a194b873b173b26351826082936291625132603292718231723163217280b387518671837083b87365826182b3628162b062806261326032b387b276b87386739172b36276217280213032105198b387b2767083b873958270329271823172317621b38772837183b873b36281628062823121303210b387b29686738162613260329271823176212130321072837183b8738673b3629162816292718231762121303210728371838673916281626132927182317621213032107283867381627632613282312130321086738162763261322130612032107283867321303210425372302130 box12112_5_gram476_run0_eq (run_from_eq row12112Orientation.signs 32 52 0xb387a194b873b173b26351826082936291625132603292718231723163217280b387518671837083b87365826182b3628162b062806261326032b387b276b87386739172b36276217280213032105198b387b2767083b873958270329271823172317621b38772837183b873b36281628062823121303210b387b29686738162613260329271823176212130321072837183b8738673b36291628162927182317621213032107283 box12112_5_gram476_run32_eq (run_from_eq row12112Orientation.signs 32 20 0xb387a194b873b173b26351826082936291625132603292718231723163217280b387518671837083b87365826182b3628162b062806261326032b387b276b87386739172b36276217280213032105198b387b2767083b873958270329271823172317621b3877283 box12112_5_gram476_run64_eq (box12112_5_gram476_run96_eq)))

private def box12112_5_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram476_run96 0 0 3 6 (140517955832879) false).map Grid.toRows)
private def box12112_5_gram476_left : Option (Grid 12) := box12112_5_gram476_leftRows.map Grid.ofRows
private theorem box12112_5_gram476_left_eq : splitChild? row12112Orientation.signs box12112_5_gram476_run96 0 0 3 6 (140517955832879) false = box12112_5_gram476_left := by decide +kernel

private def box12112_5_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram476_run96 0 0 3 6 (140517955832879) true).map Grid.toRows)
private def box12112_5_gram476_right : Option (Grid 12) := box12112_5_gram476_rightRows.map Grid.ofRows
private theorem box12112_5_gram476_right_eq : splitChild? row12112Orientation.signs box12112_5_gram476_run96 0 0 3 6 (140517955832879) true = box12112_5_gram476_right := by decide +kernel

private def box12112_5_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram476_left.bind (run row12112Orientation.signs 32 0x21b7b1a4a194b263a9539582b372b3629362a152b432a2b142b19271a32143219780b4804230a3b7b1a472b3b873b263b0638453b372b172b362b432a1329071a3414031432197804210a3b7b387b873b263b372b362439190714031a7219780b263b36291629062613243919071a251))).map Grid.toRows)
private def box12112_5_gram477_run0 : Option (Grid 12) := box12112_5_gram477_run0Rows.map Grid.ofRows
private theorem box12112_5_gram477_run0_eq : (box12112_5_gram476_left.bind (run row12112Orientation.signs 32 0x21b7b1a4a194b263a9539582b372b3629362a152b432a2b142b19271a32143219780b4804230a3b7b1a472b3b873b263b0638453b372b172b362b432a1329071a3414031432197804210a3b7b387b873b263b372b362439190714031a7219780b263b36291629062613243919071a251)) = box12112_5_gram477_run0 := by decide +kernel

private def box12112_5_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram477_run0.bind (run row12112Orientation.signs 24 0x21b7b1a4a194b263a9539582b372b3629362a152b432a2b142b19271a32143219780b4804230a3b7b1a472b3b873b263))).map Grid.toRows)
private def box12112_5_gram477_run32 : Option (Grid 12) := box12112_5_gram477_run32Rows.map Grid.ofRows
private theorem box12112_5_gram477_run32_eq : (box12112_5_gram477_run0.bind (run row12112Orientation.signs 24 0x21b7b1a4a194b263a9539582b372b3629362a152b432a2b142b19271a32143219780b4804230a3b7b1a472b3b873b263)) = box12112_5_gram477_run32 := by decide +kernel

private theorem box12112_5_gram477_run : box12112_5_gram476_left.bind (run row12112Orientation.signs 56 0x21b7b1a4a194b263a9539582b372b3629362a152b432a2b142b19271a32143219780b4804230a3b7b1a472b3b873b263b0638453b372b172b362b432a1329071a3414031432197804210a3b7b387b873b263b372b362439190714031a7219780b263b36291629062613243919071a251) = box12112_5_gram477_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x21b7b1a4a194b263a9539582b372b3629362a152b432a2b142b19271a32143219780b4804230a3b7b1a472b3b873b263b0638453b372b172b362b432a1329071a3414031432197804210a3b7b387b873b263b372b362439190714031a7219780b263b36291629062613243919071a251 box12112_5_gram477_run0_eq (box12112_5_gram477_run32_eq)

def box12112_5_gram477 : Tree 12 := .close 56 0x21b7b1a4a194b263a9539582b372b3629362a152b432a2b142b19271a32143219780b4804230a3b7b1a472b3b873b263b0638453b372b172b362b432a1329071a3414031432197804210a3b7b387b873b263b372b362439190714031a7219780b263b36291629062613243919071a251
private theorem box12112_5_gram477_checked : box12112_5_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram476_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram477_run (by decide +kernel)

private def box12112_5_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram476_right.bind (run row12112Orientation.signs 13 0xb362b280b870b387b2867083b8738673b063b362b06280626032))).map Grid.toRows)
private def box12112_5_gram478_run0 : Option (Grid 12) := box12112_5_gram478_run0Rows.map Grid.ofRows
private theorem box12112_5_gram478_run0_eq : (box12112_5_gram476_right.bind (run row12112Orientation.signs 13 0xb362b280b870b387b2867083b8738673b063b362b06280626032)) = box12112_5_gram478_run0 := by decide +kernel

private theorem box12112_5_gram478_run : box12112_5_gram476_right.bind (run row12112Orientation.signs 13 0xb362b280b870b387b2867083b8738673b063b362b06280626032) = box12112_5_gram478_run0 :=
  box12112_5_gram478_run0_eq

def box12112_5_gram478 : Tree 12 := .close 13 0xb362b280b870b387b2867083b8738673b063b362b06280626032
private theorem box12112_5_gram478_checked : box12112_5_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram476_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram478_run (by decide +kernel)

def box12112_5_gram476 : Tree 12 := .split 116 0xb387a194b873b173b26351826082936291625132603292718231723163217280b387518671837083b87365826182b3628162b062806261326032b387b276b87386739172b36276217280213032105198b387b2767083b873958270329271823172317621b38772837183b873b36281628062823121303210b387b29686738162613260329271823176212130321072837183b8738673b3629162816292718231762121303210728371838673916281626132927182317621213032107283867381627632613282312130321086738162763261322130612032107283867321303210425372302130 3 6 (140517955832879) box12112_5_gram477 box12112_5_gram478
private theorem box12112_5_gram476_checked : box12112_5_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram468_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram476_run box12112_5_gram476_left_eq box12112_5_gram476_right_eq box12112_5_gram477_checked box12112_5_gram478_checked

def box12112_5_gram468 : Tree 12 := .split 0 0x0 2 3 (82819793119444) box12112_5_gram469 box12112_5_gram476
theorem box12112_5_gram468_checked : box12112_5_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram452_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram468_run box12112_5_gram468_left_eq box12112_5_gram468_right_eq box12112_5_gram469_checked box12112_5_gram476_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
