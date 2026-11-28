module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.Bounds

/-! # Gram checks for row 27034 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_12_gram89_run : box27034_12_gram5_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram5_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram5_right

private def box27034_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram5_right 0 0 0 6 (92208447679096) false).map Grid.toRows)
private def box27034_12_gram89_left : Option (Grid 12) := box27034_12_gram89_leftRows.map Grid.ofRows
private theorem box27034_12_gram89_left_eq : splitChild? row27034Orientation.signs box27034_12_gram5_right 0 0 0 6 (92208447679096) false = box27034_12_gram89_left := by decide +kernel

private def box27034_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram5_right 0 0 0 6 (92208447679096) true).map Grid.toRows)
private def box27034_12_gram89_right : Option (Grid 12) := box27034_12_gram89_rightRows.map Grid.ofRows
private theorem box27034_12_gram89_right_eq : splitChild? row27034Orientation.signs box27034_12_gram5_right 0 0 0 6 (92208447679096) true = box27034_12_gram89_right := by decide +kernel

private theorem box27034_12_gram90_run : box27034_12_gram89_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram89_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram89_left

private def box27034_12_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram89_left 0 0 0 11 (-24798028388194) false).map Grid.toRows)
private def box27034_12_gram90_left : Option (Grid 12) := box27034_12_gram90_leftRows.map Grid.ofRows
private theorem box27034_12_gram90_left_eq : splitChild? row27034Orientation.signs box27034_12_gram89_left 0 0 0 11 (-24798028388194) false = box27034_12_gram90_left := by decide +kernel

private def box27034_12_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram89_left 0 0 0 11 (-24798028388194) true).map Grid.toRows)
private def box27034_12_gram90_right : Option (Grid 12) := box27034_12_gram90_rightRows.map Grid.ofRows
private theorem box27034_12_gram90_right_eq : splitChild? row27034Orientation.signs box27034_12_gram89_left 0 0 0 11 (-24798028388194) true = box27034_12_gram90_right := by decide +kernel

private def box27034_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram90_left.bind (run row27034Orientation.signs 5 0x21306320321021b0b410))).map Grid.toRows)
private def box27034_12_gram91_run0 : Option (Grid 12) := box27034_12_gram91_run0Rows.map Grid.ofRows
private theorem box27034_12_gram91_run0_eq : (box27034_12_gram90_left.bind (run row27034Orientation.signs 5 0x21306320321021b0b410)) = box27034_12_gram91_run0 := by decide +kernel

private theorem box27034_12_gram91_run : box27034_12_gram90_left.bind (run row27034Orientation.signs 5 0x21306320321021b0b410) = box27034_12_gram91_run0 :=
  box27034_12_gram91_run0_eq

private def box27034_12_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram91_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box27034_12_gram91_left : Option (Grid 12) := box27034_12_gram91_leftRows.map Grid.ofRows
private theorem box27034_12_gram91_left_eq : splitChild? row27034Orientation.signs box27034_12_gram91_run0 0 0 4 6 (-72088758595504) false = box27034_12_gram91_left := by decide +kernel

private def box27034_12_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram91_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box27034_12_gram91_right : Option (Grid 12) := box27034_12_gram91_rightRows.map Grid.ofRows
private theorem box27034_12_gram91_right_eq : splitChild? row27034Orientation.signs box27034_12_gram91_run0 0 0 4 6 (-72088758595504) true = box27034_12_gram91_right := by decide +kernel

private def box27034_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram91_left.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_12_gram92_run0 : Option (Grid 12) := box27034_12_gram92_run0Rows.map Grid.ofRows
private theorem box27034_12_gram92_run0_eq : (box27034_12_gram91_left.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_12_gram92_run0 := by decide +kernel

private theorem box27034_12_gram92_run : box27034_12_gram91_left.bind (run row27034Orientation.signs 2 0x61436340) = box27034_12_gram92_run0 :=
  box27034_12_gram92_run0_eq

private def box27034_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram92_run0 0 0 0 6 (59398304581777) false).map Grid.toRows)
private def box27034_12_gram92_left : Option (Grid 12) := box27034_12_gram92_leftRows.map Grid.ofRows
private theorem box27034_12_gram92_left_eq : splitChild? row27034Orientation.signs box27034_12_gram92_run0 0 0 0 6 (59398304581777) false = box27034_12_gram92_left := by decide +kernel

private def box27034_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram92_run0 0 0 0 6 (59398304581777) true).map Grid.toRows)
private def box27034_12_gram92_right : Option (Grid 12) := box27034_12_gram92_rightRows.map Grid.ofRows
private theorem box27034_12_gram92_right_eq : splitChild? row27034Orientation.signs box27034_12_gram92_run0 0 0 0 6 (59398304581777) true = box27034_12_gram92_right := by decide +kernel

private def box27034_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram92_left.bind (run row27034Orientation.signs 31 0x4296927676424231214021303210429692312140429693649143923121306310936491436320612032109364423121306320321021303210216063406140))).map Grid.toRows)
private def box27034_12_gram93_run0 : Option (Grid 12) := box27034_12_gram93_run0Rows.map Grid.ofRows
private theorem box27034_12_gram93_run0_eq : (box27034_12_gram92_left.bind (run row27034Orientation.signs 31 0x4296927676424231214021303210429692312140429693649143923121306310936491436320612032109364423121306320321021303210216063406140)) = box27034_12_gram93_run0 := by decide +kernel

private theorem box27034_12_gram93_run : box27034_12_gram92_left.bind (run row27034Orientation.signs 31 0x4296927676424231214021303210429692312140429693649143923121306310936491436320612032109364423121306320321021303210216063406140) = box27034_12_gram93_run0 :=
  box27034_12_gram93_run0_eq

def box27034_12_gram93 : Tree 12 := .close 31 0x4296927676424231214021303210429692312140429693649143923121306310936491436320612032109364423121306320321021303210216063406140
private theorem box27034_12_gram93_checked : box27034_12_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram92_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram93_run (by decide +kernel)

private theorem box27034_12_gram94_run : box27034_12_gram92_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram92_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram92_right

private def box27034_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram92_right 0 0 0 11 (-48136886219878) false).map Grid.toRows)
private def box27034_12_gram94_left : Option (Grid 12) := box27034_12_gram94_leftRows.map Grid.ofRows
private theorem box27034_12_gram94_left_eq : splitChild? row27034Orientation.signs box27034_12_gram92_right 0 0 0 11 (-48136886219878) false = box27034_12_gram94_left := by decide +kernel

private def box27034_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram92_right 0 0 0 11 (-48136886219878) true).map Grid.toRows)
private def box27034_12_gram94_right : Option (Grid 12) := box27034_12_gram94_rightRows.map Grid.ofRows
private theorem box27034_12_gram94_right_eq : splitChild? row27034Orientation.signs box27034_12_gram92_right 0 0 0 11 (-48136886219878) true = box27034_12_gram94_right := by decide +kernel

private def box27034_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram94_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_12_gram95_run0 : Option (Grid 12) := box27034_12_gram95_run0Rows.map Grid.ofRows
private theorem box27034_12_gram95_run0_eq : (box27034_12_gram94_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_12_gram95_run0 := by decide +kernel

private theorem box27034_12_gram95_run : box27034_12_gram94_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_12_gram95_run0 :=
  box27034_12_gram95_run0_eq

private def box27034_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram95_run0 0 0 4 6 (-94839057151027) false).map Grid.toRows)
private def box27034_12_gram95_left : Option (Grid 12) := box27034_12_gram95_leftRows.map Grid.ofRows
private theorem box27034_12_gram95_left_eq : splitChild? row27034Orientation.signs box27034_12_gram95_run0 0 0 4 6 (-94839057151027) false = box27034_12_gram95_left := by decide +kernel

private def box27034_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram95_run0 0 0 4 6 (-94839057151027) true).map Grid.toRows)
private def box27034_12_gram95_right : Option (Grid 12) := box27034_12_gram95_rightRows.map Grid.ofRows
private theorem box27034_12_gram95_right_eq : splitChild? row27034Orientation.signs box27034_12_gram95_run0 0 0 4 6 (-94839057151027) true = box27034_12_gram95_right := by decide +kernel

private def box27034_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram95_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460))).map Grid.toRows)
private def box27034_12_gram96_run0 : Option (Grid 12) := box27034_12_gram96_run0Rows.map Grid.ofRows
private theorem box27034_12_gram96_run0_eq : (box27034_12_gram95_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460)) = box27034_12_gram96_run0 := by decide +kernel

private theorem box27034_12_gram96_run : box27034_12_gram95_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460) = box27034_12_gram96_run0 :=
  box27034_12_gram96_run0_eq

def box27034_12_gram96 : Tree 12 := .close 6 0xb0949064906292b6b964b460
private theorem box27034_12_gram96_checked : box27034_12_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram95_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram96_run (by decide +kernel)

private def box27034_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram95_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340))).map Grid.toRows)
private def box27034_12_gram97_run0 : Option (Grid 12) := box27034_12_gram97_run0Rows.map Grid.ofRows
private theorem box27034_12_gram97_run0_eq : (box27034_12_gram95_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340)) = box27034_12_gram97_run0 := by decide +kernel

private theorem box27034_12_gram97_run : box27034_12_gram95_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340) = box27034_12_gram97_run0 :=
  box27034_12_gram97_run0_eq

def box27034_12_gram97 : Tree 12 := .close 10 0x609490b39062b34092b690b6b9649364b4606340
private theorem box27034_12_gram97_checked : box27034_12_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram95_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram97_run (by decide +kernel)

def box27034_12_gram95 : Tree 12 := .split 1 0xb260 4 6 (-94839057151027) box27034_12_gram96 box27034_12_gram97
private theorem box27034_12_gram95_checked : box27034_12_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram94_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram95_run box27034_12_gram95_left_eq box27034_12_gram95_right_eq box27034_12_gram96_checked box27034_12_gram97_checked

private def box27034_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram94_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_12_gram98_run0 : Option (Grid 12) := box27034_12_gram98_run0Rows.map Grid.ofRows
private theorem box27034_12_gram98_run0_eq : (box27034_12_gram94_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_12_gram98_run0 := by decide +kernel

private theorem box27034_12_gram98_run : box27034_12_gram94_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_12_gram98_run0 :=
  box27034_12_gram98_run0_eq

private def box27034_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram98_run0 0 0 4 6 (-94839057151027) false).map Grid.toRows)
private def box27034_12_gram98_left : Option (Grid 12) := box27034_12_gram98_leftRows.map Grid.ofRows
private theorem box27034_12_gram98_left_eq : splitChild? row27034Orientation.signs box27034_12_gram98_run0 0 0 4 6 (-94839057151027) false = box27034_12_gram98_left := by decide +kernel

private def box27034_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram98_run0 0 0 4 6 (-94839057151027) true).map Grid.toRows)
private def box27034_12_gram98_right : Option (Grid 12) := box27034_12_gram98_rightRows.map Grid.ofRows
private theorem box27034_12_gram98_right_eq : splitChild? row27034Orientation.signs box27034_12_gram98_run0 0 0 4 6 (-94839057151027) true = box27034_12_gram98_right := by decide +kernel

private def box27034_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram98_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460))).map Grid.toRows)
private def box27034_12_gram99_run0 : Option (Grid 12) := box27034_12_gram99_run0Rows.map Grid.ofRows
private theorem box27034_12_gram99_run0_eq : (box27034_12_gram98_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460)) = box27034_12_gram99_run0 := by decide +kernel

private theorem box27034_12_gram99_run : box27034_12_gram98_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460) = box27034_12_gram99_run0 :=
  box27034_12_gram99_run0_eq

def box27034_12_gram99 : Tree 12 := .close 7 0xb0949064906292b690b6b964b460
private theorem box27034_12_gram99_checked : box27034_12_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram98_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram99_run (by decide +kernel)

private def box27034_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram98_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340))).map Grid.toRows)
private def box27034_12_gram100_run0 : Option (Grid 12) := box27034_12_gram100_run0Rows.map Grid.ofRows
private theorem box27034_12_gram100_run0_eq : (box27034_12_gram98_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340)) = box27034_12_gram100_run0 := by decide +kernel

private theorem box27034_12_gram100_run : box27034_12_gram98_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340) = box27034_12_gram100_run0 :=
  box27034_12_gram100_run0_eq

def box27034_12_gram100 : Tree 12 := .close 10 0x609490b39062b34092b690b6b9649364b4606340
private theorem box27034_12_gram100_checked : box27034_12_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram98_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram100_run (by decide +kernel)

def box27034_12_gram98 : Tree 12 := .split 1 0xb260 4 6 (-94839057151027) box27034_12_gram99 box27034_12_gram100
private theorem box27034_12_gram98_checked : box27034_12_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram94_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram98_run box27034_12_gram98_left_eq box27034_12_gram98_right_eq box27034_12_gram99_checked box27034_12_gram100_checked

def box27034_12_gram94 : Tree 12 := .split 0 0x0 0 11 (-48136886219878) box27034_12_gram95 box27034_12_gram98
private theorem box27034_12_gram94_checked : box27034_12_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram92_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram94_run box27034_12_gram94_left_eq box27034_12_gram94_right_eq box27034_12_gram95_checked box27034_12_gram98_checked

def box27034_12_gram92 : Tree 12 := .split 2 0x61436340 0 6 (59398304581777) box27034_12_gram93 box27034_12_gram94
private theorem box27034_12_gram92_checked : box27034_12_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram91_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram92_run box27034_12_gram92_left_eq box27034_12_gram92_right_eq box27034_12_gram93_checked box27034_12_gram94_checked

private def box27034_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram91_right.bind (run row27034Orientation.signs 21 0x914393412130321091439341904191439341213032109143934121303210914321606140936461436340))).map Grid.toRows)
private def box27034_12_gram101_run0 : Option (Grid 12) := box27034_12_gram101_run0Rows.map Grid.ofRows
private theorem box27034_12_gram101_run0_eq : (box27034_12_gram91_right.bind (run row27034Orientation.signs 21 0x914393412130321091439341904191439341213032109143934121303210914321606140936461436340)) = box27034_12_gram101_run0 := by decide +kernel

private theorem box27034_12_gram101_run : box27034_12_gram91_right.bind (run row27034Orientation.signs 21 0x914393412130321091439341904191439341213032109143934121303210914321606140936461436340) = box27034_12_gram101_run0 :=
  box27034_12_gram101_run0_eq

private def box27034_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram101_run0 0 0 0 6 (59398304581777) false).map Grid.toRows)
private def box27034_12_gram101_left : Option (Grid 12) := box27034_12_gram101_leftRows.map Grid.ofRows
private theorem box27034_12_gram101_left_eq : splitChild? row27034Orientation.signs box27034_12_gram101_run0 0 0 0 6 (59398304581777) false = box27034_12_gram101_left := by decide +kernel

private def box27034_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram101_run0 0 0 0 6 (59398304581777) true).map Grid.toRows)
private def box27034_12_gram101_right : Option (Grid 12) := box27034_12_gram101_rightRows.map Grid.ofRows
private theorem box27034_12_gram101_right_eq : splitChild? row27034Orientation.signs box27034_12_gram101_run0 0 0 0 6 (59398304581777) true = box27034_12_gram101_right := by decide +kernel

private def box27034_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram101_left.bind (run row27034Orientation.signs 8 0x31949364916292312160634061406120))).map Grid.toRows)
private def box27034_12_gram102_run0 : Option (Grid 12) := box27034_12_gram102_run0Rows.map Grid.ofRows
private theorem box27034_12_gram102_run0_eq : (box27034_12_gram101_left.bind (run row27034Orientation.signs 8 0x31949364916292312160634061406120)) = box27034_12_gram102_run0 := by decide +kernel

private theorem box27034_12_gram102_run : box27034_12_gram101_left.bind (run row27034Orientation.signs 8 0x31949364916292312160634061406120) = box27034_12_gram102_run0 :=
  box27034_12_gram102_run0_eq

def box27034_12_gram102 : Tree 12 := .close 8 0x31949364916292312160634061406120
private theorem box27034_12_gram102_checked : box27034_12_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram101_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram102_run (by decide +kernel)

private def box27034_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram101_right.bind (run row27034Orientation.signs 15 0x934193409140904393629062923190312130321091439341216063406140))).map Grid.toRows)
private def box27034_12_gram103_run0 : Option (Grid 12) := box27034_12_gram103_run0Rows.map Grid.ofRows
private theorem box27034_12_gram103_run0_eq : (box27034_12_gram101_right.bind (run row27034Orientation.signs 15 0x934193409140904393629062923190312130321091439341216063406140)) = box27034_12_gram103_run0 := by decide +kernel

private theorem box27034_12_gram103_run : box27034_12_gram101_right.bind (run row27034Orientation.signs 15 0x934193409140904393629062923190312130321091439341216063406140) = box27034_12_gram103_run0 :=
  box27034_12_gram103_run0_eq

def box27034_12_gram103 : Tree 12 := .close 15 0x934193409140904393629062923190312130321091439341216063406140
private theorem box27034_12_gram103_checked : box27034_12_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram101_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram103_run (by decide +kernel)

def box27034_12_gram101 : Tree 12 := .split 21 0x914393412130321091439341904191439341213032109143934121303210914321606140936461436340 0 6 (59398304581777) box27034_12_gram102 box27034_12_gram103
private theorem box27034_12_gram101_checked : box27034_12_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram91_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram101_run box27034_12_gram101_left_eq box27034_12_gram101_right_eq box27034_12_gram102_checked box27034_12_gram103_checked

def box27034_12_gram91 : Tree 12 := .split 5 0x21306320321021b0b410 4 6 (-72088758595504) box27034_12_gram92 box27034_12_gram101
private theorem box27034_12_gram91_checked : box27034_12_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram90_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram91_run box27034_12_gram91_left_eq box27034_12_gram91_right_eq box27034_12_gram92_checked box27034_12_gram101_checked

private def box27034_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram90_right.bind (run row27034Orientation.signs 3 0xb430b130b410))).map Grid.toRows)
private def box27034_12_gram104_run0 : Option (Grid 12) := box27034_12_gram104_run0Rows.map Grid.ofRows
private theorem box27034_12_gram104_run0_eq : (box27034_12_gram90_right.bind (run row27034Orientation.signs 3 0xb430b130b410)) = box27034_12_gram104_run0 := by decide +kernel

private theorem box27034_12_gram104_run : box27034_12_gram90_right.bind (run row27034Orientation.signs 3 0xb430b130b410) = box27034_12_gram104_run0 :=
  box27034_12_gram104_run0_eq

private def box27034_12_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram104_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box27034_12_gram104_left : Option (Grid 12) := box27034_12_gram104_leftRows.map Grid.ofRows
private theorem box27034_12_gram104_left_eq : splitChild? row27034Orientation.signs box27034_12_gram104_run0 0 0 4 6 (-72088758595504) false = box27034_12_gram104_left := by decide +kernel

private def box27034_12_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram104_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box27034_12_gram104_right : Option (Grid 12) := box27034_12_gram104_rightRows.map Grid.ofRows
private theorem box27034_12_gram104_right_eq : splitChild? row27034Orientation.signs box27034_12_gram104_run0 0 0 4 6 (-72088758595504) true = box27034_12_gram104_right := by decide +kernel

private def box27034_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram104_left.bind (run row27034Orientation.signs 18 0x4231321021303210614365b06340423021306310321050b161b021b0b140b496b4606140))).map Grid.toRows)
private def box27034_12_gram105_run0 : Option (Grid 12) := box27034_12_gram105_run0Rows.map Grid.ofRows
private theorem box27034_12_gram105_run0_eq : (box27034_12_gram104_left.bind (run row27034Orientation.signs 18 0x4231321021303210614365b06340423021306310321050b161b021b0b140b496b4606140)) = box27034_12_gram105_run0 := by decide +kernel

private theorem box27034_12_gram105_run : box27034_12_gram104_left.bind (run row27034Orientation.signs 18 0x4231321021303210614365b06340423021306310321050b161b021b0b140b496b4606140) = box27034_12_gram105_run0 :=
  box27034_12_gram105_run0_eq

private def box27034_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram105_run0 0 0 0 6 (59398304581777) false).map Grid.toRows)
private def box27034_12_gram105_left : Option (Grid 12) := box27034_12_gram105_leftRows.map Grid.ofRows
private theorem box27034_12_gram105_left_eq : splitChild? row27034Orientation.signs box27034_12_gram105_run0 0 0 0 6 (59398304581777) false = box27034_12_gram105_left := by decide +kernel

private def box27034_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram105_run0 0 0 0 6 (59398304581777) true).map Grid.toRows)
private def box27034_12_gram105_right : Option (Grid 12) := box27034_12_gram105_rightRows.map Grid.ofRows
private theorem box27034_12_gram105_right_eq : splitChild? row27034Orientation.signs box27034_12_gram105_run0 0 0 0 6 (59398304581777) true = box27034_12_gram105_right := by decide +kernel

private def box27034_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram105_left.bind (run row27034Orientation.signs 12 0xb064b054504154b0b450504154b0b450504154b0b4605460))).map Grid.toRows)
private def box27034_12_gram106_run0 : Option (Grid 12) := box27034_12_gram106_run0Rows.map Grid.ofRows
private theorem box27034_12_gram106_run0_eq : (box27034_12_gram105_left.bind (run row27034Orientation.signs 12 0xb064b054504154b0b450504154b0b450504154b0b4605460)) = box27034_12_gram106_run0 := by decide +kernel

private theorem box27034_12_gram106_run : box27034_12_gram105_left.bind (run row27034Orientation.signs 12 0xb064b054504154b0b450504154b0b450504154b0b4605460) = box27034_12_gram106_run0 :=
  box27034_12_gram106_run0_eq

def box27034_12_gram106 : Tree 12 := .close 12 0xb064b054504154b0b450504154b0b450504154b0b4605460
private theorem box27034_12_gram106_checked : box27034_12_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram105_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram106_run (by decide +kernel)

private def box27034_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram105_right.bind (run row27034Orientation.signs 32 0xb6406420b496429692b3b350b9403240321090b64296b96493649062b4502130321092b6b964504154b0b450504154b0b45021303210504154b0b340504154b0b4605460b2604260216063406140))).map Grid.toRows)
private def box27034_12_gram107_run0 : Option (Grid 12) := box27034_12_gram107_run0Rows.map Grid.ofRows
private theorem box27034_12_gram107_run0_eq : (box27034_12_gram105_right.bind (run row27034Orientation.signs 32 0xb6406420b496429692b3b350b9403240321090b64296b96493649062b4502130321092b6b964504154b0b450504154b0b45021303210504154b0b340504154b0b4605460b2604260216063406140)) = box27034_12_gram107_run0 := by decide +kernel

private def box27034_12_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram107_run0.bind (run row27034Orientation.signs 7 0xb6406420b496429692b3b350b940))).map Grid.toRows)
private def box27034_12_gram107_run32 : Option (Grid 12) := box27034_12_gram107_run32Rows.map Grid.ofRows
private theorem box27034_12_gram107_run32_eq : (box27034_12_gram107_run0.bind (run row27034Orientation.signs 7 0xb6406420b496429692b3b350b940)) = box27034_12_gram107_run32 := by decide +kernel

private theorem box27034_12_gram107_run : box27034_12_gram105_right.bind (run row27034Orientation.signs 39 0xb6406420b496429692b3b350b9403240321090b64296b96493649062b4502130321092b6b964504154b0b450504154b0b45021303210504154b0b340504154b0b4605460b2604260216063406140) = box27034_12_gram107_run32 :=
  run_from_eq row27034Orientation.signs 32 7 0xb6406420b496429692b3b350b9403240321090b64296b96493649062b4502130321092b6b964504154b0b450504154b0b45021303210504154b0b340504154b0b4605460b2604260216063406140 box27034_12_gram107_run0_eq (box27034_12_gram107_run32_eq)

def box27034_12_gram107 : Tree 12 := .close 39 0xb6406420b496429692b3b350b9403240321090b64296b96493649062b4502130321092b6b964504154b0b450504154b0b45021303210504154b0b340504154b0b4605460b2604260216063406140
private theorem box27034_12_gram107_checked : box27034_12_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram105_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram107_run (by decide +kernel)

def box27034_12_gram105 : Tree 12 := .split 18 0x4231321021303210614365b06340423021306310321050b161b021b0b140b496b4606140 0 6 (59398304581777) box27034_12_gram106 box27034_12_gram107
private theorem box27034_12_gram105_checked : box27034_12_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram104_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram105_run box27034_12_gram105_left_eq box27034_12_gram105_right_eq box27034_12_gram106_checked box27034_12_gram107_checked

private def box27034_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram104_right.bind (run row27034Orientation.signs 9 0x40b5b451504154b0546065b050b1b140b460))).map Grid.toRows)
private def box27034_12_gram108_run0 : Option (Grid 12) := box27034_12_gram108_run0Rows.map Grid.ofRows
private theorem box27034_12_gram108_run0_eq : (box27034_12_gram104_right.bind (run row27034Orientation.signs 9 0x40b5b451504154b0546065b050b1b140b460)) = box27034_12_gram108_run0 := by decide +kernel

private theorem box27034_12_gram108_run : box27034_12_gram104_right.bind (run row27034Orientation.signs 9 0x40b5b451504154b0546065b050b1b140b460) = box27034_12_gram108_run0 :=
  box27034_12_gram108_run0_eq

def box27034_12_gram108 : Tree 12 := .close 9 0x40b5b451504154b0546065b050b1b140b460
private theorem box27034_12_gram108_checked : box27034_12_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram104_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram108_run (by decide +kernel)

def box27034_12_gram104 : Tree 12 := .split 3 0xb430b130b410 4 6 (-72088758595504) box27034_12_gram105 box27034_12_gram108
private theorem box27034_12_gram104_checked : box27034_12_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram90_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram104_run box27034_12_gram104_left_eq box27034_12_gram104_right_eq box27034_12_gram105_checked box27034_12_gram108_checked

def box27034_12_gram90 : Tree 12 := .split 0 0x0 0 11 (-24798028388194) box27034_12_gram91 box27034_12_gram104
private theorem box27034_12_gram90_checked : box27034_12_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram89_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram90_run box27034_12_gram90_left_eq box27034_12_gram90_right_eq box27034_12_gram91_checked box27034_12_gram104_checked

private theorem box27034_12_gram109_run : box27034_12_gram89_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram89_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram89_right

private def box27034_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram89_right 0 0 0 11 (-24798028388194) false).map Grid.toRows)
private def box27034_12_gram109_left : Option (Grid 12) := box27034_12_gram109_leftRows.map Grid.ofRows
private theorem box27034_12_gram109_left_eq : splitChild? row27034Orientation.signs box27034_12_gram89_right 0 0 0 11 (-24798028388194) false = box27034_12_gram109_left := by decide +kernel

private def box27034_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram89_right 0 0 0 11 (-24798028388194) true).map Grid.toRows)
private def box27034_12_gram109_right : Option (Grid 12) := box27034_12_gram109_rightRows.map Grid.ofRows
private theorem box27034_12_gram109_right_eq : splitChild? row27034Orientation.signs box27034_12_gram89_right 0 0 0 11 (-24798028388194) true = box27034_12_gram109_right := by decide +kernel

private def box27034_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram109_left.bind (run row27034Orientation.signs 8 0x4231423021306310321060b261b021b0))).map Grid.toRows)
private def box27034_12_gram110_run0 : Option (Grid 12) := box27034_12_gram110_run0Rows.map Grid.ofRows
private theorem box27034_12_gram110_run0_eq : (box27034_12_gram109_left.bind (run row27034Orientation.signs 8 0x4231423021306310321060b261b021b0)) = box27034_12_gram110_run0 := by decide +kernel

private theorem box27034_12_gram110_run : box27034_12_gram109_left.bind (run row27034Orientation.signs 8 0x4231423021306310321060b261b021b0) = box27034_12_gram110_run0 :=
  box27034_12_gram110_run0_eq

private def box27034_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram110_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box27034_12_gram110_left : Option (Grid 12) := box27034_12_gram110_leftRows.map Grid.ofRows
private theorem box27034_12_gram110_left_eq : splitChild? row27034Orientation.signs box27034_12_gram110_run0 0 0 4 6 (-72088758595504) false = box27034_12_gram110_left := by decide +kernel

private def box27034_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram110_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box27034_12_gram110_right : Option (Grid 12) := box27034_12_gram110_rightRows.map Grid.ofRows
private theorem box27034_12_gram110_right_eq : splitChild? row27034Orientation.signs box27034_12_gram110_run0 0 0 4 6 (-72088758595504) true = box27034_12_gram110_right := by decide +kernel

private theorem box27034_12_gram111_run : box27034_12_gram110_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram110_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram110_left

private def box27034_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram110_left 0 0 0 11 (-48136886219878) false).map Grid.toRows)
private def box27034_12_gram111_left : Option (Grid 12) := box27034_12_gram111_leftRows.map Grid.ofRows
private theorem box27034_12_gram111_left_eq : splitChild? row27034Orientation.signs box27034_12_gram110_left 0 0 0 11 (-48136886219878) false = box27034_12_gram111_left := by decide +kernel

private def box27034_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram110_left 0 0 0 11 (-48136886219878) true).map Grid.toRows)
private def box27034_12_gram111_right : Option (Grid 12) := box27034_12_gram111_rightRows.map Grid.ofRows
private theorem box27034_12_gram111_right_eq : splitChild? row27034Orientation.signs box27034_12_gram110_left 0 0 0 11 (-48136886219878) true = box27034_12_gram111_right := by decide +kernel

private def box27034_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram111_left.bind (run row27034Orientation.signs 16 0x429692b6b26060b2b260b96460b2b460b26060b2b26060b2b26060b2b410b210))).map Grid.toRows)
private def box27034_12_gram112_run0 : Option (Grid 12) := box27034_12_gram112_run0Rows.map Grid.ofRows
private theorem box27034_12_gram112_run0_eq : (box27034_12_gram111_left.bind (run row27034Orientation.signs 16 0x429692b6b26060b2b260b96460b2b460b26060b2b26060b2b26060b2b410b210)) = box27034_12_gram112_run0 := by decide +kernel

private theorem box27034_12_gram112_run : box27034_12_gram111_left.bind (run row27034Orientation.signs 16 0x429692b6b26060b2b260b96460b2b460b26060b2b26060b2b26060b2b410b210) = box27034_12_gram112_run0 :=
  box27034_12_gram112_run0_eq

private def box27034_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram112_run0 0 0 4 6 (-94839057151027) false).map Grid.toRows)
private def box27034_12_gram112_left : Option (Grid 12) := box27034_12_gram112_leftRows.map Grid.ofRows
private theorem box27034_12_gram112_left_eq : splitChild? row27034Orientation.signs box27034_12_gram112_run0 0 0 4 6 (-94839057151027) false = box27034_12_gram112_left := by decide +kernel

private def box27034_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram112_run0 0 0 4 6 (-94839057151027) true).map Grid.toRows)
private def box27034_12_gram112_right : Option (Grid 12) := box27034_12_gram112_rightRows.map Grid.ofRows
private theorem box27034_12_gram112_right_eq : splitChild? row27034Orientation.signs box27034_12_gram112_run0 0 0 4 6 (-94839057151027) true = box27034_12_gram112_right := by decide +kernel

private def box27034_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram112_left.bind (run row27034Orientation.signs 6 0x429692b4b9649264b4604260))).map Grid.toRows)
private def box27034_12_gram113_run0 : Option (Grid 12) := box27034_12_gram113_run0Rows.map Grid.ofRows
private theorem box27034_12_gram113_run0_eq : (box27034_12_gram112_left.bind (run row27034Orientation.signs 6 0x429692b4b9649264b4604260)) = box27034_12_gram113_run0 := by decide +kernel

private theorem box27034_12_gram113_run : box27034_12_gram112_left.bind (run row27034Orientation.signs 6 0x429692b4b9649264b4604260) = box27034_12_gram113_run0 :=
  box27034_12_gram113_run0_eq

def box27034_12_gram113 : Tree 12 := .close 6 0x429692b4b9649264b4604260
private theorem box27034_12_gram113_checked : box27034_12_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram112_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram113_run (by decide +kernel)

private def box27034_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram112_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_12_gram114_run0 : Option (Grid 12) := box27034_12_gram114_run0Rows.map Grid.ofRows
private theorem box27034_12_gram114_run0_eq : (box27034_12_gram112_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_12_gram114_run0 := by decide +kernel

private theorem box27034_12_gram114_run : box27034_12_gram112_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_12_gram114_run0 :=
  box27034_12_gram114_run0_eq

def box27034_12_gram114 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_12_gram114_checked : box27034_12_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram112_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram114_run (by decide +kernel)

def box27034_12_gram112 : Tree 12 := .split 16 0x429692b6b26060b2b260b96460b2b460b26060b2b26060b2b26060b2b410b210 4 6 (-94839057151027) box27034_12_gram113 box27034_12_gram114
private theorem box27034_12_gram112_checked : box27034_12_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram111_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram112_run box27034_12_gram112_left_eq box27034_12_gram112_right_eq box27034_12_gram113_checked box27034_12_gram114_checked

private def box27034_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram111_right.bind (run row27034Orientation.signs 5 0x60b2b26060b2b260b410))).map Grid.toRows)
private def box27034_12_gram115_run0 : Option (Grid 12) := box27034_12_gram115_run0Rows.map Grid.ofRows
private theorem box27034_12_gram115_run0_eq : (box27034_12_gram111_right.bind (run row27034Orientation.signs 5 0x60b2b26060b2b260b410)) = box27034_12_gram115_run0 := by decide +kernel

private theorem box27034_12_gram115_run : box27034_12_gram111_right.bind (run row27034Orientation.signs 5 0x60b2b26060b2b260b410) = box27034_12_gram115_run0 :=
  box27034_12_gram115_run0_eq

private def box27034_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram115_run0 0 0 4 6 (-94839057151027) false).map Grid.toRows)
private def box27034_12_gram115_left : Option (Grid 12) := box27034_12_gram115_leftRows.map Grid.ofRows
private theorem box27034_12_gram115_left_eq : splitChild? row27034Orientation.signs box27034_12_gram115_run0 0 0 4 6 (-94839057151027) false = box27034_12_gram115_left := by decide +kernel

private def box27034_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram115_run0 0 0 4 6 (-94839057151027) true).map Grid.toRows)
private def box27034_12_gram115_right : Option (Grid 12) := box27034_12_gram115_rightRows.map Grid.ofRows
private theorem box27034_12_gram115_right_eq : splitChild? row27034Orientation.signs box27034_12_gram115_run0 0 0 4 6 (-94839057151027) true = box27034_12_gram115_right := by decide +kernel

private def box27034_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram115_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260))).map Grid.toRows)
private def box27034_12_gram116_run0 : Option (Grid 12) := box27034_12_gram116_run0Rows.map Grid.ofRows
private theorem box27034_12_gram116_run0_eq : (box27034_12_gram115_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260)) = box27034_12_gram116_run0 := by decide +kernel

private theorem box27034_12_gram116_run : box27034_12_gram115_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260) = box27034_12_gram116_run0 :=
  box27034_12_gram116_run0_eq

def box27034_12_gram116 : Tree 12 := .close 6 0x6420429692b6b964b4604260
private theorem box27034_12_gram116_checked : box27034_12_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram115_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram116_run (by decide +kernel)

private def box27034_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram115_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_12_gram117_run0 : Option (Grid 12) := box27034_12_gram117_run0Rows.map Grid.ofRows
private theorem box27034_12_gram117_run0_eq : (box27034_12_gram115_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_12_gram117_run0 := by decide +kernel

private theorem box27034_12_gram117_run : box27034_12_gram115_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_12_gram117_run0 :=
  box27034_12_gram117_run0_eq

def box27034_12_gram117 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_12_gram117_checked : box27034_12_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram115_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram117_run (by decide +kernel)

def box27034_12_gram115 : Tree 12 := .split 5 0x60b2b26060b2b260b410 4 6 (-94839057151027) box27034_12_gram116 box27034_12_gram117
private theorem box27034_12_gram115_checked : box27034_12_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram111_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram115_run box27034_12_gram115_left_eq box27034_12_gram115_right_eq box27034_12_gram116_checked box27034_12_gram117_checked

def box27034_12_gram111 : Tree 12 := .split 0 0x0 0 11 (-48136886219878) box27034_12_gram112 box27034_12_gram115
private theorem box27034_12_gram111_checked : box27034_12_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram110_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram111_run box27034_12_gram111_left_eq box27034_12_gram111_right_eq box27034_12_gram112_checked box27034_12_gram115_checked

private theorem box27034_12_gram118_run : box27034_12_gram110_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram110_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram110_right

private def box27034_12_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram110_right 0 0 0 11 (-48136886219878) false).map Grid.toRows)
private def box27034_12_gram118_left : Option (Grid 12) := box27034_12_gram118_leftRows.map Grid.ofRows
private theorem box27034_12_gram118_left_eq : splitChild? row27034Orientation.signs box27034_12_gram110_right 0 0 0 11 (-48136886219878) false = box27034_12_gram118_left := by decide +kernel

private def box27034_12_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram110_right 0 0 0 11 (-48136886219878) true).map Grid.toRows)
private def box27034_12_gram118_right : Option (Grid 12) := box27034_12_gram118_rightRows.map Grid.ofRows
private theorem box27034_12_gram118_right_eq : splitChild? row27034Orientation.signs box27034_12_gram110_right 0 0 0 11 (-48136886219878) true = box27034_12_gram118_right := by decide +kernel

private def box27034_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram118_left.bind (run row27034Orientation.signs 13 0x60b2b26021602130321060b2b2602160614060b2b26060b2b260))).map Grid.toRows)
private def box27034_12_gram119_run0 : Option (Grid 12) := box27034_12_gram119_run0Rows.map Grid.ofRows
private theorem box27034_12_gram119_run0_eq : (box27034_12_gram118_left.bind (run row27034Orientation.signs 13 0x60b2b26021602130321060b2b2602160614060b2b26060b2b260)) = box27034_12_gram119_run0 := by decide +kernel

private theorem box27034_12_gram119_run : box27034_12_gram118_left.bind (run row27034Orientation.signs 13 0x60b2b26021602130321060b2b2602160614060b2b26060b2b260) = box27034_12_gram119_run0 :=
  box27034_12_gram119_run0_eq

private def box27034_12_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram119_run0 0 0 4 6 (-49338460039981) false).map Grid.toRows)
private def box27034_12_gram119_left : Option (Grid 12) := box27034_12_gram119_leftRows.map Grid.ofRows
private theorem box27034_12_gram119_left_eq : splitChild? row27034Orientation.signs box27034_12_gram119_run0 0 0 4 6 (-49338460039981) false = box27034_12_gram119_left := by decide +kernel

private def box27034_12_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram119_run0 0 0 4 6 (-49338460039981) true).map Grid.toRows)
private def box27034_12_gram119_right : Option (Grid 12) := box27034_12_gram119_rightRows.map Grid.ofRows
private theorem box27034_12_gram119_right_eq : splitChild? row27034Orientation.signs box27034_12_gram119_run0 0 0 4 6 (-49338460039981) true = box27034_12_gram119_right := by decide +kernel

private def box27034_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram119_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_12_gram120_run0 : Option (Grid 12) := box27034_12_gram120_run0Rows.map Grid.ofRows
private theorem box27034_12_gram120_run0_eq : (box27034_12_gram119_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_12_gram120_run0 := by decide +kernel

private theorem box27034_12_gram120_run : box27034_12_gram119_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_12_gram120_run0 :=
  box27034_12_gram120_run0_eq

def box27034_12_gram120 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_12_gram120_checked : box27034_12_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram119_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram120_run (by decide +kernel)

private def box27034_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram119_right.bind (run row27034Orientation.signs 17 0x93419340914090439362906293416340321092649164906442602160614021303210))).map Grid.toRows)
private def box27034_12_gram121_run0 : Option (Grid 12) := box27034_12_gram121_run0Rows.map Grid.ofRows
private theorem box27034_12_gram121_run0_eq : (box27034_12_gram119_right.bind (run row27034Orientation.signs 17 0x93419340914090439362906293416340321092649164906442602160614021303210)) = box27034_12_gram121_run0 := by decide +kernel

private theorem box27034_12_gram121_run : box27034_12_gram119_right.bind (run row27034Orientation.signs 17 0x93419340914090439362906293416340321092649164906442602160614021303210) = box27034_12_gram121_run0 :=
  box27034_12_gram121_run0_eq

def box27034_12_gram121 : Tree 12 := .close 17 0x93419340914090439362906293416340321092649164906442602160614021303210
private theorem box27034_12_gram121_checked : box27034_12_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram119_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram121_run (by decide +kernel)

def box27034_12_gram119 : Tree 12 := .split 13 0x60b2b26021602130321060b2b2602160614060b2b26060b2b260 4 6 (-49338460039981) box27034_12_gram120 box27034_12_gram121
private theorem box27034_12_gram119_checked : box27034_12_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram118_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram119_run box27034_12_gram119_left_eq box27034_12_gram119_right_eq box27034_12_gram120_checked box27034_12_gram121_checked

private def box27034_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram118_right.bind (run row27034Orientation.signs 2 0x60b2b260))).map Grid.toRows)
private def box27034_12_gram122_run0 : Option (Grid 12) := box27034_12_gram122_run0Rows.map Grid.ofRows
private theorem box27034_12_gram122_run0_eq : (box27034_12_gram118_right.bind (run row27034Orientation.signs 2 0x60b2b260)) = box27034_12_gram122_run0 := by decide +kernel

private theorem box27034_12_gram122_run : box27034_12_gram118_right.bind (run row27034Orientation.signs 2 0x60b2b260) = box27034_12_gram122_run0 :=
  box27034_12_gram122_run0_eq

private def box27034_12_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram122_run0 0 0 4 6 (-49338460039981) false).map Grid.toRows)
private def box27034_12_gram122_left : Option (Grid 12) := box27034_12_gram122_leftRows.map Grid.ofRows
private theorem box27034_12_gram122_left_eq : splitChild? row27034Orientation.signs box27034_12_gram122_run0 0 0 4 6 (-49338460039981) false = box27034_12_gram122_left := by decide +kernel

private def box27034_12_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram122_run0 0 0 4 6 (-49338460039981) true).map Grid.toRows)
private def box27034_12_gram122_right : Option (Grid 12) := box27034_12_gram122_rightRows.map Grid.ofRows
private theorem box27034_12_gram122_right_eq : splitChild? row27034Orientation.signs box27034_12_gram122_run0 0 0 4 6 (-49338460039981) true = box27034_12_gram122_right := by decide +kernel

private def box27034_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram122_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_12_gram123_run0 : Option (Grid 12) := box27034_12_gram123_run0Rows.map Grid.ofRows
private theorem box27034_12_gram123_run0_eq : (box27034_12_gram122_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_12_gram123_run0 := by decide +kernel

private theorem box27034_12_gram123_run : box27034_12_gram122_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_12_gram123_run0 :=
  box27034_12_gram123_run0_eq

def box27034_12_gram123 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_12_gram123_checked : box27034_12_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram122_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram123_run (by decide +kernel)

private def box27034_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram122_right.bind (run row27034Orientation.signs 15 0x934193409140904390629031926491439341936491649064426063406140))).map Grid.toRows)
private def box27034_12_gram124_run0 : Option (Grid 12) := box27034_12_gram124_run0Rows.map Grid.ofRows
private theorem box27034_12_gram124_run0_eq : (box27034_12_gram122_right.bind (run row27034Orientation.signs 15 0x934193409140904390629031926491439341936491649064426063406140)) = box27034_12_gram124_run0 := by decide +kernel

private theorem box27034_12_gram124_run : box27034_12_gram122_right.bind (run row27034Orientation.signs 15 0x934193409140904390629031926491439341936491649064426063406140) = box27034_12_gram124_run0 :=
  box27034_12_gram124_run0_eq

def box27034_12_gram124 : Tree 12 := .close 15 0x934193409140904390629031926491439341936491649064426063406140
private theorem box27034_12_gram124_checked : box27034_12_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram122_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram124_run (by decide +kernel)

def box27034_12_gram122 : Tree 12 := .split 2 0x60b2b260 4 6 (-49338460039981) box27034_12_gram123 box27034_12_gram124
private theorem box27034_12_gram122_checked : box27034_12_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram118_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram122_run box27034_12_gram122_left_eq box27034_12_gram122_right_eq box27034_12_gram123_checked box27034_12_gram124_checked

def box27034_12_gram118 : Tree 12 := .split 0 0x0 0 11 (-48136886219878) box27034_12_gram119 box27034_12_gram122
private theorem box27034_12_gram118_checked : box27034_12_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram110_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram118_run box27034_12_gram118_left_eq box27034_12_gram118_right_eq box27034_12_gram119_checked box27034_12_gram122_checked

def box27034_12_gram110 : Tree 12 := .split 8 0x4231423021306310321060b261b021b0 4 6 (-72088758595504) box27034_12_gram111 box27034_12_gram118
private theorem box27034_12_gram110_checked : box27034_12_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram109_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram110_run box27034_12_gram110_left_eq box27034_12_gram110_right_eq box27034_12_gram111_checked box27034_12_gram118_checked

private def box27034_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram109_right.bind (run row27034Orientation.signs 5 0x60b261b0b430b130b410))).map Grid.toRows)
private def box27034_12_gram125_run0 : Option (Grid 12) := box27034_12_gram125_run0Rows.map Grid.ofRows
private theorem box27034_12_gram125_run0_eq : (box27034_12_gram109_right.bind (run row27034Orientation.signs 5 0x60b261b0b430b130b410)) = box27034_12_gram125_run0 := by decide +kernel

private theorem box27034_12_gram125_run : box27034_12_gram109_right.bind (run row27034Orientation.signs 5 0x60b261b0b430b130b410) = box27034_12_gram125_run0 :=
  box27034_12_gram125_run0_eq

private def box27034_12_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram125_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box27034_12_gram125_left : Option (Grid 12) := box27034_12_gram125_leftRows.map Grid.ofRows
private theorem box27034_12_gram125_left_eq : splitChild? row27034Orientation.signs box27034_12_gram125_run0 0 0 4 6 (-72088758595504) false = box27034_12_gram125_left := by decide +kernel

private def box27034_12_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram125_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box27034_12_gram125_right : Option (Grid 12) := box27034_12_gram125_rightRows.map Grid.ofRows
private theorem box27034_12_gram125_right_eq : splitChild? row27034Orientation.signs box27034_12_gram125_run0 0 0 4 6 (-72088758595504) true = box27034_12_gram125_right := by decide +kernel

private def box27034_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram125_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_12_gram126_run0 : Option (Grid 12) := box27034_12_gram126_run0Rows.map Grid.ofRows
private theorem box27034_12_gram126_run0_eq : (box27034_12_gram125_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_12_gram126_run0 := by decide +kernel

private theorem box27034_12_gram126_run : box27034_12_gram125_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_12_gram126_run0 :=
  box27034_12_gram126_run0_eq

private def box27034_12_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram126_run0 0 0 0 6 (124440114273852) false).map Grid.toRows)
private def box27034_12_gram126_left : Option (Grid 12) := box27034_12_gram126_leftRows.map Grid.ofRows
private theorem box27034_12_gram126_left_eq : splitChild? row27034Orientation.signs box27034_12_gram126_run0 0 0 0 6 (124440114273852) false = box27034_12_gram126_left := by decide +kernel

private def box27034_12_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram126_run0 0 0 0 6 (124440114273852) true).map Grid.toRows)
private def box27034_12_gram126_right : Option (Grid 12) := box27034_12_gram126_rightRows.map Grid.ofRows
private theorem box27034_12_gram126_right_eq : splitChild? row27034Orientation.signs box27034_12_gram126_run0 0 0 0 6 (124440114273852) true = box27034_12_gram126_right := by decide +kernel

private def box27034_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram126_left.bind (run row27034Orientation.signs 3 0x936463406310))).map Grid.toRows)
private def box27034_12_gram127_run0 : Option (Grid 12) := box27034_12_gram127_run0Rows.map Grid.ofRows
private theorem box27034_12_gram127_run0_eq : (box27034_12_gram126_left.bind (run row27034Orientation.signs 3 0x936463406310)) = box27034_12_gram127_run0 := by decide +kernel

private theorem box27034_12_gram127_run : box27034_12_gram126_left.bind (run row27034Orientation.signs 3 0x936463406310) = box27034_12_gram127_run0 :=
  box27034_12_gram127_run0_eq

private def box27034_12_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram127_run0 0 0 0 11 (-1459170556511) false).map Grid.toRows)
private def box27034_12_gram127_left : Option (Grid 12) := box27034_12_gram127_leftRows.map Grid.ofRows
private theorem box27034_12_gram127_left_eq : splitChild? row27034Orientation.signs box27034_12_gram127_run0 0 0 0 11 (-1459170556511) false = box27034_12_gram127_left := by decide +kernel

private def box27034_12_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram127_run0 0 0 0 11 (-1459170556511) true).map Grid.toRows)
private def box27034_12_gram127_right : Option (Grid 12) := box27034_12_gram127_rightRows.map Grid.ofRows
private theorem box27034_12_gram127_right_eq : splitChild? row27034Orientation.signs box27034_12_gram127_run0 0 0 0 11 (-1459170556511) true = box27034_12_gram127_right := by decide +kernel

private def box27034_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram127_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_12_gram128_run0 : Option (Grid 12) := box27034_12_gram128_run0Rows.map Grid.ofRows
private theorem box27034_12_gram128_run0_eq : (box27034_12_gram127_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_12_gram128_run0 := by decide +kernel

private theorem box27034_12_gram128_run : box27034_12_gram127_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_12_gram128_run0 :=
  box27034_12_gram128_run0_eq

private def box27034_12_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram128_run0 0 0 4 6 (-94839057151027) false).map Grid.toRows)
private def box27034_12_gram128_left : Option (Grid 12) := box27034_12_gram128_leftRows.map Grid.ofRows
private theorem box27034_12_gram128_left_eq : splitChild? row27034Orientation.signs box27034_12_gram128_run0 0 0 4 6 (-94839057151027) false = box27034_12_gram128_left := by decide +kernel

private def box27034_12_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram128_run0 0 0 4 6 (-94839057151027) true).map Grid.toRows)
private def box27034_12_gram128_right : Option (Grid 12) := box27034_12_gram128_rightRows.map Grid.ofRows
private theorem box27034_12_gram128_right_eq : splitChild? row27034Orientation.signs box27034_12_gram128_run0 0 0 4 6 (-94839057151027) true = box27034_12_gram128_right := by decide +kernel

private def box27034_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram128_left.bind (run row27034Orientation.signs 11 0x609490649062903192b690b6b96493649164b4606140))).map Grid.toRows)
private def box27034_12_gram129_run0 : Option (Grid 12) := box27034_12_gram129_run0Rows.map Grid.ofRows
private theorem box27034_12_gram129_run0_eq : (box27034_12_gram128_left.bind (run row27034Orientation.signs 11 0x609490649062903192b690b6b96493649164b4606140)) = box27034_12_gram129_run0 := by decide +kernel

private theorem box27034_12_gram129_run : box27034_12_gram128_left.bind (run row27034Orientation.signs 11 0x609490649062903192b690b6b96493649164b4606140) = box27034_12_gram129_run0 :=
  box27034_12_gram129_run0_eq

def box27034_12_gram129 : Tree 12 := .close 11 0x609490649062903192b690b6b96493649164b4606140
private theorem box27034_12_gram129_checked : box27034_12_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram128_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram129_run (by decide +kernel)

private def box27034_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram128_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_12_gram130_run0 : Option (Grid 12) := box27034_12_gram130_run0Rows.map Grid.ofRows
private theorem box27034_12_gram130_run0_eq : (box27034_12_gram128_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_12_gram130_run0 := by decide +kernel

private theorem box27034_12_gram130_run : box27034_12_gram128_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_12_gram130_run0 :=
  box27034_12_gram130_run0_eq

def box27034_12_gram130 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_12_gram130_checked : box27034_12_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram128_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram130_run (by decide +kernel)

def box27034_12_gram128 : Tree 12 := .split 1 0xb260 4 6 (-94839057151027) box27034_12_gram129 box27034_12_gram130
private theorem box27034_12_gram128_checked : box27034_12_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram127_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram128_run box27034_12_gram128_left_eq box27034_12_gram128_right_eq box27034_12_gram129_checked box27034_12_gram130_checked

private def box27034_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram127_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96342b032b0b340b460b260))).map Grid.toRows)
private def box27034_12_gram131_run0 : Option (Grid 12) := box27034_12_gram131_run0Rows.map Grid.ofRows
private theorem box27034_12_gram131_run0_eq : (box27034_12_gram127_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96342b032b0b340b460b260)) = box27034_12_gram131_run0 := by decide +kernel

private theorem box27034_12_gram131_run : box27034_12_gram127_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96342b032b0b340b460b260) = box27034_12_gram131_run0 :=
  box27034_12_gram131_run0_eq

def box27034_12_gram131 : Tree 12 := .close 9 0x6420429692b3b96342b032b0b340b460b260
private theorem box27034_12_gram131_checked : box27034_12_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram127_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram131_run (by decide +kernel)

def box27034_12_gram127 : Tree 12 := .split 3 0x936463406310 0 11 (-1459170556511) box27034_12_gram128 box27034_12_gram131
private theorem box27034_12_gram127_checked : box27034_12_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram126_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram127_run box27034_12_gram127_left_eq box27034_12_gram127_right_eq box27034_12_gram128_checked box27034_12_gram131_checked

private theorem box27034_12_gram132_run : box27034_12_gram126_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram126_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram126_right

private def box27034_12_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram126_right 0 0 0 11 (-1459170556511) false).map Grid.toRows)
private def box27034_12_gram132_left : Option (Grid 12) := box27034_12_gram132_leftRows.map Grid.ofRows
private theorem box27034_12_gram132_left_eq : splitChild? row27034Orientation.signs box27034_12_gram126_right 0 0 0 11 (-1459170556511) false = box27034_12_gram132_left := by decide +kernel

private def box27034_12_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram126_right 0 0 0 11 (-1459170556511) true).map Grid.toRows)
private def box27034_12_gram132_right : Option (Grid 12) := box27034_12_gram132_rightRows.map Grid.ofRows
private theorem box27034_12_gram132_right_eq : splitChild? row27034Orientation.signs box27034_12_gram126_right 0 0 0 11 (-1459170556511) true = box27034_12_gram132_right := by decide +kernel

private def box27034_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram132_left.bind (run row27034Orientation.signs 10 0x429692b6b96442b0b460b26060b2b26060b2b260))).map Grid.toRows)
private def box27034_12_gram133_run0 : Option (Grid 12) := box27034_12_gram133_run0Rows.map Grid.ofRows
private theorem box27034_12_gram133_run0_eq : (box27034_12_gram132_left.bind (run row27034Orientation.signs 10 0x429692b6b96442b0b460b26060b2b26060b2b260)) = box27034_12_gram133_run0 := by decide +kernel

private theorem box27034_12_gram133_run : box27034_12_gram132_left.bind (run row27034Orientation.signs 10 0x429692b6b96442b0b460b26060b2b26060b2b260) = box27034_12_gram133_run0 :=
  box27034_12_gram133_run0_eq

private def box27034_12_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram133_run0 0 0 4 6 (-94839057151027) false).map Grid.toRows)
private def box27034_12_gram133_left : Option (Grid 12) := box27034_12_gram133_leftRows.map Grid.ofRows
private theorem box27034_12_gram133_left_eq : splitChild? row27034Orientation.signs box27034_12_gram133_run0 0 0 4 6 (-94839057151027) false = box27034_12_gram133_left := by decide +kernel

private def box27034_12_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram133_run0 0 0 4 6 (-94839057151027) true).map Grid.toRows)
private def box27034_12_gram133_right : Option (Grid 12) := box27034_12_gram133_rightRows.map Grid.ofRows
private theorem box27034_12_gram133_right_eq : splitChild? row27034Orientation.signs box27034_12_gram133_run0 0 0 4 6 (-94839057151027) true = box27034_12_gram133_right := by decide +kernel

private def box27034_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram133_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_12_gram134_run0 : Option (Grid 12) := box27034_12_gram134_run0Rows.map Grid.ofRows
private theorem box27034_12_gram134_run0_eq : (box27034_12_gram133_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_12_gram134_run0 := by decide +kernel

private theorem box27034_12_gram134_run : box27034_12_gram133_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_12_gram134_run0 :=
  box27034_12_gram134_run0_eq

def box27034_12_gram134 : Tree 12 := .close 3 0x429692644260
private theorem box27034_12_gram134_checked : box27034_12_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram133_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram134_run (by decide +kernel)

private def box27034_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram133_right.bind (run row27034Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box27034_12_gram135_run0 : Option (Grid 12) := box27034_12_gram135_run0Rows.map Grid.ofRows
private theorem box27034_12_gram135_run0_eq : (box27034_12_gram133_right.bind (run row27034Orientation.signs 2 0x42969264)) = box27034_12_gram135_run0 := by decide +kernel

private theorem box27034_12_gram135_run : box27034_12_gram133_right.bind (run row27034Orientation.signs 2 0x42969264) = box27034_12_gram135_run0 :=
  box27034_12_gram135_run0_eq

def box27034_12_gram135 : Tree 12 := .close 2 0x42969264
private theorem box27034_12_gram135_checked : box27034_12_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram133_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram135_run (by decide +kernel)

def box27034_12_gram133 : Tree 12 := .split 10 0x429692b6b96442b0b460b26060b2b26060b2b260 4 6 (-94839057151027) box27034_12_gram134 box27034_12_gram135
private theorem box27034_12_gram133_checked : box27034_12_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram132_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram133_run box27034_12_gram133_left_eq box27034_12_gram133_right_eq box27034_12_gram134_checked box27034_12_gram135_checked

private def box27034_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram132_right.bind (run row27034Orientation.signs 3 0xb26060b2b260))).map Grid.toRows)
private def box27034_12_gram136_run0 : Option (Grid 12) := box27034_12_gram136_run0Rows.map Grid.ofRows
private theorem box27034_12_gram136_run0_eq : (box27034_12_gram132_right.bind (run row27034Orientation.signs 3 0xb26060b2b260)) = box27034_12_gram136_run0 := by decide +kernel

private theorem box27034_12_gram136_run : box27034_12_gram132_right.bind (run row27034Orientation.signs 3 0xb26060b2b260) = box27034_12_gram136_run0 :=
  box27034_12_gram136_run0_eq

private def box27034_12_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram136_run0 0 0 4 6 (-94839057151027) false).map Grid.toRows)
private def box27034_12_gram136_left : Option (Grid 12) := box27034_12_gram136_leftRows.map Grid.ofRows
private theorem box27034_12_gram136_left_eq : splitChild? row27034Orientation.signs box27034_12_gram136_run0 0 0 4 6 (-94839057151027) false = box27034_12_gram136_left := by decide +kernel

private def box27034_12_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram136_run0 0 0 4 6 (-94839057151027) true).map Grid.toRows)
private def box27034_12_gram136_right : Option (Grid 12) := box27034_12_gram136_rightRows.map Grid.ofRows
private theorem box27034_12_gram136_right_eq : splitChild? row27034Orientation.signs box27034_12_gram136_run0 0 0 4 6 (-94839057151027) true = box27034_12_gram136_right := by decide +kernel

private def box27034_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram136_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_12_gram137_run0 : Option (Grid 12) := box27034_12_gram137_run0Rows.map Grid.ofRows
private theorem box27034_12_gram137_run0_eq : (box27034_12_gram136_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_12_gram137_run0 := by decide +kernel

private theorem box27034_12_gram137_run : box27034_12_gram136_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_12_gram137_run0 :=
  box27034_12_gram137_run0_eq

def box27034_12_gram137 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_12_gram137_checked : box27034_12_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram136_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram137_run (by decide +kernel)

private def box27034_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram136_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_12_gram138_run0 : Option (Grid 12) := box27034_12_gram138_run0Rows.map Grid.ofRows
private theorem box27034_12_gram138_run0_eq : (box27034_12_gram136_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_12_gram138_run0 := by decide +kernel

private theorem box27034_12_gram138_run : box27034_12_gram136_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_12_gram138_run0 :=
  box27034_12_gram138_run0_eq

def box27034_12_gram138 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_12_gram138_checked : box27034_12_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram136_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram138_run (by decide +kernel)

def box27034_12_gram136 : Tree 12 := .split 3 0xb26060b2b260 4 6 (-94839057151027) box27034_12_gram137 box27034_12_gram138
private theorem box27034_12_gram136_checked : box27034_12_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram132_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram136_run box27034_12_gram136_left_eq box27034_12_gram136_right_eq box27034_12_gram137_checked box27034_12_gram138_checked

def box27034_12_gram132 : Tree 12 := .split 0 0x0 0 11 (-1459170556511) box27034_12_gram133 box27034_12_gram136
private theorem box27034_12_gram132_checked : box27034_12_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram126_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram132_run box27034_12_gram132_left_eq box27034_12_gram132_right_eq box27034_12_gram133_checked box27034_12_gram136_checked

def box27034_12_gram126 : Tree 12 := .split 1 0x6140 0 6 (124440114273852) box27034_12_gram127 box27034_12_gram132
private theorem box27034_12_gram126_checked : box27034_12_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram125_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram126_run box27034_12_gram126_left_eq box27034_12_gram126_right_eq box27034_12_gram127_checked box27034_12_gram132_checked

private def box27034_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram125_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_12_gram139_run0 : Option (Grid 12) := box27034_12_gram139_run0Rows.map Grid.ofRows
private theorem box27034_12_gram139_run0_eq : (box27034_12_gram125_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_12_gram139_run0 := by decide +kernel

private theorem box27034_12_gram139_run : box27034_12_gram125_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_12_gram139_run0 :=
  box27034_12_gram139_run0_eq

private def box27034_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram139_run0 0 0 0 6 (124440114273852) false).map Grid.toRows)
private def box27034_12_gram139_left : Option (Grid 12) := box27034_12_gram139_leftRows.map Grid.ofRows
private theorem box27034_12_gram139_left_eq : splitChild? row27034Orientation.signs box27034_12_gram139_run0 0 0 0 6 (124440114273852) false = box27034_12_gram139_left := by decide +kernel

private def box27034_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram139_run0 0 0 0 6 (124440114273852) true).map Grid.toRows)
private def box27034_12_gram139_right : Option (Grid 12) := box27034_12_gram139_rightRows.map Grid.ofRows
private theorem box27034_12_gram139_right_eq : splitChild? row27034Orientation.signs box27034_12_gram139_run0 0 0 0 6 (124440114273852) true = box27034_12_gram139_right := by decide +kernel

private def box27034_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram139_left.bind (run row27034Orientation.signs 32 0xb46242b0b450b24064204296b2649264504164b054b042b0b450b264b064504154b042b0b450504154b0b450b451504154b0506165b05463506165b0506165b050b1b14061406143b460b26063406310))).map Grid.toRows)
private def box27034_12_gram140_run0 : Option (Grid 12) := box27034_12_gram140_run0Rows.map Grid.ofRows
private theorem box27034_12_gram140_run0_eq : (box27034_12_gram139_left.bind (run row27034Orientation.signs 32 0xb46242b0b450b24064204296b2649264504164b054b042b0b450b264b064504154b042b0b450504154b0b450b451504154b0506165b05463506165b0506165b050b1b14061406143b460b26063406310)) = box27034_12_gram140_run0 := by decide +kernel

private def box27034_12_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram140_run0.bind (run row27034Orientation.signs 8 0xb46242b0b450b24064204296b2649264))).map Grid.toRows)
private def box27034_12_gram140_run32 : Option (Grid 12) := box27034_12_gram140_run32Rows.map Grid.ofRows
private theorem box27034_12_gram140_run32_eq : (box27034_12_gram140_run0.bind (run row27034Orientation.signs 8 0xb46242b0b450b24064204296b2649264)) = box27034_12_gram140_run32 := by decide +kernel

private theorem box27034_12_gram140_run : box27034_12_gram139_left.bind (run row27034Orientation.signs 40 0xb46242b0b450b24064204296b2649264504164b054b042b0b450b264b064504154b042b0b450504154b0b450b451504154b0506165b05463506165b0506165b050b1b14061406143b460b26063406310) = box27034_12_gram140_run32 :=
  run_from_eq row27034Orientation.signs 32 8 0xb46242b0b450b24064204296b2649264504164b054b042b0b450b264b064504154b042b0b450504154b0b450b451504154b0506165b05463506165b0506165b050b1b14061406143b460b26063406310 box27034_12_gram140_run0_eq (box27034_12_gram140_run32_eq)

def box27034_12_gram140 : Tree 12 := .close 40 0xb46242b0b450b24064204296b2649264504164b054b042b0b450b264b064504154b042b0b450504154b0b450b451504154b0506165b05463506165b0506165b050b1b14061406143b460b26063406310
private theorem box27034_12_gram140_checked : box27034_12_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram139_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram140_run (by decide +kernel)

private def box27034_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram139_right.bind (run row27034Orientation.signs 10 0x421021606140614363406310906460b261b0b260))).map Grid.toRows)
private def box27034_12_gram141_run0 : Option (Grid 12) := box27034_12_gram141_run0Rows.map Grid.ofRows
private theorem box27034_12_gram141_run0_eq : (box27034_12_gram139_right.bind (run row27034Orientation.signs 10 0x421021606140614363406310906460b261b0b260)) = box27034_12_gram141_run0 := by decide +kernel

private theorem box27034_12_gram141_run : box27034_12_gram139_right.bind (run row27034Orientation.signs 10 0x421021606140614363406310906460b261b0b260) = box27034_12_gram141_run0 :=
  box27034_12_gram141_run0_eq

private def box27034_12_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram141_run0 0 0 0 11 (-1459170556511) false).map Grid.toRows)
private def box27034_12_gram141_left : Option (Grid 12) := box27034_12_gram141_leftRows.map Grid.ofRows
private theorem box27034_12_gram141_left_eq : splitChild? row27034Orientation.signs box27034_12_gram141_run0 0 0 0 11 (-1459170556511) false = box27034_12_gram141_left := by decide +kernel

private def box27034_12_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram141_run0 0 0 0 11 (-1459170556511) true).map Grid.toRows)
private def box27034_12_gram141_right : Option (Grid 12) := box27034_12_gram141_rightRows.map Grid.ofRows
private theorem box27034_12_gram141_right_eq : splitChild? row27034Orientation.signs box27034_12_gram141_run0 0 0 0 11 (-1459170556511) true = box27034_12_gram141_right := by decide +kernel

private def box27034_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram141_left.bind (run row27034Orientation.signs 32 0x93419340914090439362903192b032b0b350b940b340b96491439362906293415041903154b032b0b450b35091439341504154b0914393629341504154b032b0b460b260b34063409264914360b29362504154b032b0b460b2604260b34093649264546360b250b1b460b2604260b1606340614060b242b0b260b130b410))).map Grid.toRows)
private def box27034_12_gram142_run0 : Option (Grid 12) := box27034_12_gram142_run0Rows.map Grid.ofRows
private theorem box27034_12_gram142_run0_eq : (box27034_12_gram141_left.bind (run row27034Orientation.signs 32 0x93419340914090439362903192b032b0b350b940b340b96491439362906293415041903154b032b0b450b35091439341504154b0914393629341504154b032b0b460b260b34063409264914360b29362504154b032b0b460b2604260b34093649264546360b250b1b460b2604260b1606340614060b242b0b260b130b410)) = box27034_12_gram142_run0 := by decide +kernel

private def box27034_12_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram142_run0.bind (run row27034Orientation.signs 31 0x93419340914090439362903192b032b0b350b940b340b96491439362906293415041903154b032b0b450b35091439341504154b0914393629341504154b0))).map Grid.toRows)
private def box27034_12_gram142_run32 : Option (Grid 12) := box27034_12_gram142_run32Rows.map Grid.ofRows
private theorem box27034_12_gram142_run32_eq : (box27034_12_gram142_run0.bind (run row27034Orientation.signs 31 0x93419340914090439362903192b032b0b350b940b340b96491439362906293415041903154b032b0b450b35091439341504154b0914393629341504154b0)) = box27034_12_gram142_run32 := by decide +kernel

private theorem box27034_12_gram142_run : box27034_12_gram141_left.bind (run row27034Orientation.signs 63 0x93419340914090439362903192b032b0b350b940b340b96491439362906293415041903154b032b0b450b35091439341504154b0914393629341504154b032b0b460b260b34063409264914360b29362504154b032b0b460b2604260b34093649264546360b250b1b460b2604260b1606340614060b242b0b260b130b410) = box27034_12_gram142_run32 :=
  run_from_eq row27034Orientation.signs 32 31 0x93419340914090439362903192b032b0b350b940b340b96491439362906293415041903154b032b0b450b35091439341504154b0914393629341504154b032b0b460b260b34063409264914360b29362504154b032b0b460b2604260b34093649264546360b250b1b460b2604260b1606340614060b242b0b260b130b410 box27034_12_gram142_run0_eq (box27034_12_gram142_run32_eq)

def box27034_12_gram142 : Tree 12 := .close 63 0x93419340914090439362903192b032b0b350b940b340b96491439362906293415041903154b032b0b450b35091439341504154b0914393629341504154b032b0b460b260b34063409264914360b29362504154b032b0b460b2604260b34093649264546360b250b1b460b2604260b1606340614060b242b0b260b130b410
private theorem box27034_12_gram142_checked : box27034_12_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram141_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram142_run (by decide +kernel)

private def box27034_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram141_right.bind (run row27034Orientation.signs 30 0x319493509540906295415341504195b054b0b450b94092649062504154b042b0b4509264504154b0b4604260546360b250b142b0b260b160b430b410))).map Grid.toRows)
private def box27034_12_gram143_run0 : Option (Grid 12) := box27034_12_gram143_run0Rows.map Grid.ofRows
private theorem box27034_12_gram143_run0_eq : (box27034_12_gram141_right.bind (run row27034Orientation.signs 30 0x319493509540906295415341504195b054b0b450b94092649062504154b042b0b4509264504154b0b4604260546360b250b142b0b260b160b430b410)) = box27034_12_gram143_run0 := by decide +kernel

private theorem box27034_12_gram143_run : box27034_12_gram141_right.bind (run row27034Orientation.signs 30 0x319493509540906295415341504195b054b0b450b94092649062504154b042b0b4509264504154b0b4604260546360b250b142b0b260b160b430b410) = box27034_12_gram143_run0 :=
  box27034_12_gram143_run0_eq

def box27034_12_gram143 : Tree 12 := .close 30 0x319493509540906295415341504195b054b0b450b94092649062504154b042b0b4509264504154b0b4604260546360b250b142b0b260b160b430b410
private theorem box27034_12_gram143_checked : box27034_12_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram141_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram143_run (by decide +kernel)

def box27034_12_gram141 : Tree 12 := .split 10 0x421021606140614363406310906460b261b0b260 0 11 (-1459170556511) box27034_12_gram142 box27034_12_gram143
private theorem box27034_12_gram141_checked : box27034_12_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram139_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram141_run box27034_12_gram141_left_eq box27034_12_gram141_right_eq box27034_12_gram142_checked box27034_12_gram143_checked

def box27034_12_gram139 : Tree 12 := .split 1 0x4296 0 6 (124440114273852) box27034_12_gram140 box27034_12_gram141
private theorem box27034_12_gram139_checked : box27034_12_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram125_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram139_run box27034_12_gram139_left_eq box27034_12_gram139_right_eq box27034_12_gram140_checked box27034_12_gram141_checked

def box27034_12_gram125 : Tree 12 := .split 5 0x60b261b0b430b130b410 4 6 (-72088758595504) box27034_12_gram126 box27034_12_gram139
private theorem box27034_12_gram125_checked : box27034_12_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram109_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram125_run box27034_12_gram125_left_eq box27034_12_gram125_right_eq box27034_12_gram126_checked box27034_12_gram139_checked

def box27034_12_gram109 : Tree 12 := .split 0 0x0 0 11 (-24798028388194) box27034_12_gram110 box27034_12_gram125
private theorem box27034_12_gram109_checked : box27034_12_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram89_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram109_run box27034_12_gram109_left_eq box27034_12_gram109_right_eq box27034_12_gram110_checked box27034_12_gram125_checked

def box27034_12_gram89 : Tree 12 := .split 0 0x0 0 6 (92208447679096) box27034_12_gram90 box27034_12_gram109
theorem box27034_12_gram89_checked : box27034_12_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram89_run box27034_12_gram89_left_eq box27034_12_gram89_right_eq box27034_12_gram90_checked box27034_12_gram109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
