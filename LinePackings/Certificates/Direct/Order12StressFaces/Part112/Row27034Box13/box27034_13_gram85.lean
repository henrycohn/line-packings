module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.Bounds

/-! # Gram checks for row 27034 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_13_gram85_run : box27034_13_gram5_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram5_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram5_right

private def box27034_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram5_right 0 0 0 6 (92995676144007) false).map Grid.toRows)
private def box27034_13_gram85_left : Option (Grid 12) := box27034_13_gram85_leftRows.map Grid.ofRows
private theorem box27034_13_gram85_left_eq : splitChild? row27034Orientation.signs box27034_13_gram5_right 0 0 0 6 (92995676144007) false = box27034_13_gram85_left := by decide +kernel

private def box27034_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram5_right 0 0 0 6 (92995676144007) true).map Grid.toRows)
private def box27034_13_gram85_right : Option (Grid 12) := box27034_13_gram85_rightRows.map Grid.ofRows
private theorem box27034_13_gram85_right_eq : splitChild? row27034Orientation.signs box27034_13_gram5_right 0 0 0 6 (92995676144007) true = box27034_13_gram85_right := by decide +kernel

private theorem box27034_13_gram86_run : box27034_13_gram85_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram85_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram85_left

private def box27034_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram85_left 0 0 0 11 (-23888773838125) false).map Grid.toRows)
private def box27034_13_gram86_left : Option (Grid 12) := box27034_13_gram86_leftRows.map Grid.ofRows
private theorem box27034_13_gram86_left_eq : splitChild? row27034Orientation.signs box27034_13_gram85_left 0 0 0 11 (-23888773838125) false = box27034_13_gram86_left := by decide +kernel

private def box27034_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram85_left 0 0 0 11 (-23888773838125) true).map Grid.toRows)
private def box27034_13_gram86_right : Option (Grid 12) := box27034_13_gram86_rightRows.map Grid.ofRows
private theorem box27034_13_gram86_right_eq : splitChild? row27034Orientation.signs box27034_13_gram85_left 0 0 0 11 (-23888773838125) true = box27034_13_gram86_right := by decide +kernel

private def box27034_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram86_left.bind (run row27034Orientation.signs 5 0x21306320321021b0b410))).map Grid.toRows)
private def box27034_13_gram87_run0 : Option (Grid 12) := box27034_13_gram87_run0Rows.map Grid.ofRows
private theorem box27034_13_gram87_run0_eq : (box27034_13_gram86_left.bind (run row27034Orientation.signs 5 0x21306320321021b0b410)) = box27034_13_gram87_run0 := by decide +kernel

private theorem box27034_13_gram87_run : box27034_13_gram86_left.bind (run row27034Orientation.signs 5 0x21306320321021b0b410) = box27034_13_gram87_run0 :=
  box27034_13_gram87_run0_eq

private def box27034_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram87_run0 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box27034_13_gram87_left : Option (Grid 12) := box27034_13_gram87_leftRows.map Grid.ofRows
private theorem box27034_13_gram87_left_eq : splitChild? row27034Orientation.signs box27034_13_gram87_run0 0 0 4 6 (-73001715535640) false = box27034_13_gram87_left := by decide +kernel

private def box27034_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram87_run0 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box27034_13_gram87_right : Option (Grid 12) := box27034_13_gram87_rightRows.map Grid.ofRows
private theorem box27034_13_gram87_right_eq : splitChild? row27034Orientation.signs box27034_13_gram87_run0 0 0 4 6 (-73001715535640) true = box27034_13_gram87_right := by decide +kernel

private def box27034_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram87_left.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_13_gram88_run0 : Option (Grid 12) := box27034_13_gram88_run0Rows.map Grid.ofRows
private theorem box27034_13_gram88_run0_eq : (box27034_13_gram87_left.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_13_gram88_run0 := by decide +kernel

private theorem box27034_13_gram88_run : box27034_13_gram87_left.bind (run row27034Orientation.signs 2 0x61436340) = box27034_13_gram88_run0 :=
  box27034_13_gram88_run0_eq

private def box27034_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram88_run0 0 0 0 6 (60338984123167) false).map Grid.toRows)
private def box27034_13_gram88_left : Option (Grid 12) := box27034_13_gram88_leftRows.map Grid.ofRows
private theorem box27034_13_gram88_left_eq : splitChild? row27034Orientation.signs box27034_13_gram88_run0 0 0 0 6 (60338984123167) false = box27034_13_gram88_left := by decide +kernel

private def box27034_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram88_run0 0 0 0 6 (60338984123167) true).map Grid.toRows)
private def box27034_13_gram88_right : Option (Grid 12) := box27034_13_gram88_rightRows.map Grid.ofRows
private theorem box27034_13_gram88_right_eq : splitChild? row27034Orientation.signs box27034_13_gram88_run0 0 0 0 6 (60338984123167) true = box27034_13_gram88_right := by decide +kernel

private def box27034_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram88_left.bind (run row27034Orientation.signs 32 0x429664329231423121402130632032104296936491436342923142312140213063203210429693649231214021306310321042969143923193649143612063109364213063206120321021303210423121303210216063406140))).map Grid.toRows)
private def box27034_13_gram89_run0 : Option (Grid 12) := box27034_13_gram89_run0Rows.map Grid.ofRows
private theorem box27034_13_gram89_run0_eq : (box27034_13_gram88_left.bind (run row27034Orientation.signs 32 0x429664329231423121402130632032104296936491436342923142312140213063203210429693649231214021306310321042969143923193649143612063109364213063206120321021303210423121303210216063406140)) = box27034_13_gram89_run0 := by decide +kernel

private def box27034_13_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram89_run0.bind (run row27034Orientation.signs 13 0x4296643292314231214021306320321042969364914363429231))).map Grid.toRows)
private def box27034_13_gram89_run32 : Option (Grid 12) := box27034_13_gram89_run32Rows.map Grid.ofRows
private theorem box27034_13_gram89_run32_eq : (box27034_13_gram89_run0.bind (run row27034Orientation.signs 13 0x4296643292314231214021306320321042969364914363429231)) = box27034_13_gram89_run32 := by decide +kernel

private theorem box27034_13_gram89_run : box27034_13_gram88_left.bind (run row27034Orientation.signs 45 0x429664329231423121402130632032104296936491436342923142312140213063203210429693649231214021306310321042969143923193649143612063109364213063206120321021303210423121303210216063406140) = box27034_13_gram89_run32 :=
  run_from_eq row27034Orientation.signs 32 13 0x429664329231423121402130632032104296936491436342923142312140213063203210429693649231214021306310321042969143923193649143612063109364213063206120321021303210423121303210216063406140 box27034_13_gram89_run0_eq (box27034_13_gram89_run32_eq)

def box27034_13_gram89 : Tree 12 := .close 45 0x429664329231423121402130632032104296936491436342923142312140213063203210429693649231214021306310321042969143923193649143612063109364213063206120321021303210423121303210216063406140
private theorem box27034_13_gram89_checked : box27034_13_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram88_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram89_run (by decide +kernel)

private def box27034_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram88_right.bind (run row27034Orientation.signs 1 0x4260))).map Grid.toRows)
private def box27034_13_gram90_run0 : Option (Grid 12) := box27034_13_gram90_run0Rows.map Grid.ofRows
private theorem box27034_13_gram90_run0_eq : (box27034_13_gram88_right.bind (run row27034Orientation.signs 1 0x4260)) = box27034_13_gram90_run0 := by decide +kernel

private theorem box27034_13_gram90_run : box27034_13_gram88_right.bind (run row27034Orientation.signs 1 0x4260) = box27034_13_gram90_run0 :=
  box27034_13_gram90_run0_eq

private def box27034_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram90_run0 0 0 0 11 (-47173649805495) false).map Grid.toRows)
private def box27034_13_gram90_left : Option (Grid 12) := box27034_13_gram90_leftRows.map Grid.ofRows
private theorem box27034_13_gram90_left_eq : splitChild? row27034Orientation.signs box27034_13_gram90_run0 0 0 0 11 (-47173649805495) false = box27034_13_gram90_left := by decide +kernel

private def box27034_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram90_run0 0 0 0 11 (-47173649805495) true).map Grid.toRows)
private def box27034_13_gram90_right : Option (Grid 12) := box27034_13_gram90_rightRows.map Grid.ofRows
private theorem box27034_13_gram90_right_eq : splitChild? row27034Orientation.signs box27034_13_gram90_run0 0 0 0 11 (-47173649805495) true = box27034_13_gram90_right := by decide +kernel

private def box27034_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram90_left.bind (run row27034Orientation.signs 3 0x42b0b460b260))).map Grid.toRows)
private def box27034_13_gram91_run0 : Option (Grid 12) := box27034_13_gram91_run0Rows.map Grid.ofRows
private theorem box27034_13_gram91_run0_eq : (box27034_13_gram90_left.bind (run row27034Orientation.signs 3 0x42b0b460b260)) = box27034_13_gram91_run0 := by decide +kernel

private theorem box27034_13_gram91_run : box27034_13_gram90_left.bind (run row27034Orientation.signs 3 0x42b0b460b260) = box27034_13_gram91_run0 :=
  box27034_13_gram91_run0_eq

private def box27034_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram91_run0 0 0 4 6 (-95661427252296) false).map Grid.toRows)
private def box27034_13_gram91_left : Option (Grid 12) := box27034_13_gram91_leftRows.map Grid.ofRows
private theorem box27034_13_gram91_left_eq : splitChild? row27034Orientation.signs box27034_13_gram91_run0 0 0 4 6 (-95661427252296) false = box27034_13_gram91_left := by decide +kernel

private def box27034_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram91_run0 0 0 4 6 (-95661427252296) true).map Grid.toRows)
private def box27034_13_gram91_right : Option (Grid 12) := box27034_13_gram91_rightRows.map Grid.ofRows
private theorem box27034_13_gram91_right_eq : splitChild? row27034Orientation.signs box27034_13_gram91_run0 0 0 4 6 (-95661427252296) true = box27034_13_gram91_right := by decide +kernel

private def box27034_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram91_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460))).map Grid.toRows)
private def box27034_13_gram92_run0 : Option (Grid 12) := box27034_13_gram92_run0Rows.map Grid.ofRows
private theorem box27034_13_gram92_run0_eq : (box27034_13_gram91_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460)) = box27034_13_gram92_run0 := by decide +kernel

private theorem box27034_13_gram92_run : box27034_13_gram91_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460) = box27034_13_gram92_run0 :=
  box27034_13_gram92_run0_eq

def box27034_13_gram92 : Tree 12 := .close 5 0x6420429692b6b964b460
private theorem box27034_13_gram92_checked : box27034_13_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram91_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram92_run (by decide +kernel)

private def box27034_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram91_right.bind (run row27034Orientation.signs 11 0x6094906490b39062b34092b690b6b9649364b4606340))).map Grid.toRows)
private def box27034_13_gram93_run0 : Option (Grid 12) := box27034_13_gram93_run0Rows.map Grid.ofRows
private theorem box27034_13_gram93_run0_eq : (box27034_13_gram91_right.bind (run row27034Orientation.signs 11 0x6094906490b39062b34092b690b6b9649364b4606340)) = box27034_13_gram93_run0 := by decide +kernel

private theorem box27034_13_gram93_run : box27034_13_gram91_right.bind (run row27034Orientation.signs 11 0x6094906490b39062b34092b690b6b9649364b4606340) = box27034_13_gram93_run0 :=
  box27034_13_gram93_run0_eq

def box27034_13_gram93 : Tree 12 := .close 11 0x6094906490b39062b34092b690b6b9649364b4606340
private theorem box27034_13_gram93_checked : box27034_13_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram93_run (by decide +kernel)

def box27034_13_gram91 : Tree 12 := .split 3 0x42b0b460b260 4 6 (-95661427252296) box27034_13_gram92 box27034_13_gram93
private theorem box27034_13_gram91_checked : box27034_13_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram90_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram91_run box27034_13_gram91_left_eq box27034_13_gram91_right_eq box27034_13_gram92_checked box27034_13_gram93_checked

private def box27034_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram90_right.bind (run row27034Orientation.signs 3 0x42b0b460b260))).map Grid.toRows)
private def box27034_13_gram94_run0 : Option (Grid 12) := box27034_13_gram94_run0Rows.map Grid.ofRows
private theorem box27034_13_gram94_run0_eq : (box27034_13_gram90_right.bind (run row27034Orientation.signs 3 0x42b0b460b260)) = box27034_13_gram94_run0 := by decide +kernel

private theorem box27034_13_gram94_run : box27034_13_gram90_right.bind (run row27034Orientation.signs 3 0x42b0b460b260) = box27034_13_gram94_run0 :=
  box27034_13_gram94_run0_eq

private def box27034_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram94_run0 0 0 4 6 (-95661427252296) false).map Grid.toRows)
private def box27034_13_gram94_left : Option (Grid 12) := box27034_13_gram94_leftRows.map Grid.ofRows
private theorem box27034_13_gram94_left_eq : splitChild? row27034Orientation.signs box27034_13_gram94_run0 0 0 4 6 (-95661427252296) false = box27034_13_gram94_left := by decide +kernel

private def box27034_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram94_run0 0 0 4 6 (-95661427252296) true).map Grid.toRows)
private def box27034_13_gram94_right : Option (Grid 12) := box27034_13_gram94_rightRows.map Grid.ofRows
private theorem box27034_13_gram94_right_eq : splitChild? row27034Orientation.signs box27034_13_gram94_run0 0 0 4 6 (-95661427252296) true = box27034_13_gram94_right := by decide +kernel

private def box27034_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram94_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460))).map Grid.toRows)
private def box27034_13_gram95_run0 : Option (Grid 12) := box27034_13_gram95_run0Rows.map Grid.ofRows
private theorem box27034_13_gram95_run0_eq : (box27034_13_gram94_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460)) = box27034_13_gram95_run0 := by decide +kernel

private theorem box27034_13_gram95_run : box27034_13_gram94_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460) = box27034_13_gram95_run0 :=
  box27034_13_gram95_run0_eq

def box27034_13_gram95 : Tree 12 := .close 5 0x6420429692b6b964b460
private theorem box27034_13_gram95_checked : box27034_13_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram94_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram95_run (by decide +kernel)

private def box27034_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram94_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340))).map Grid.toRows)
private def box27034_13_gram96_run0 : Option (Grid 12) := box27034_13_gram96_run0Rows.map Grid.ofRows
private theorem box27034_13_gram96_run0_eq : (box27034_13_gram94_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340)) = box27034_13_gram96_run0 := by decide +kernel

private theorem box27034_13_gram96_run : box27034_13_gram94_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340) = box27034_13_gram96_run0 :=
  box27034_13_gram96_run0_eq

def box27034_13_gram96 : Tree 12 := .close 10 0x609490b39062b34092b690b6b9649364b4606340
private theorem box27034_13_gram96_checked : box27034_13_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram94_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram96_run (by decide +kernel)

def box27034_13_gram94 : Tree 12 := .split 3 0x42b0b460b260 4 6 (-95661427252296) box27034_13_gram95 box27034_13_gram96
private theorem box27034_13_gram94_checked : box27034_13_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram90_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram94_run box27034_13_gram94_left_eq box27034_13_gram94_right_eq box27034_13_gram95_checked box27034_13_gram96_checked

def box27034_13_gram90 : Tree 12 := .split 1 0x4260 0 11 (-47173649805495) box27034_13_gram91 box27034_13_gram94
private theorem box27034_13_gram90_checked : box27034_13_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram88_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram90_run box27034_13_gram90_left_eq box27034_13_gram90_right_eq box27034_13_gram91_checked box27034_13_gram94_checked

def box27034_13_gram88 : Tree 12 := .split 2 0x61436340 0 6 (60338984123167) box27034_13_gram89 box27034_13_gram90
private theorem box27034_13_gram88_checked : box27034_13_gram88.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram87_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram88_run box27034_13_gram88_left_eq box27034_13_gram88_right_eq box27034_13_gram89_checked box27034_13_gram90_checked

private def box27034_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram87_right.bind (run row27034Orientation.signs 17 0x91439341213032109143934190412130321091439341914321606140936461436340))).map Grid.toRows)
private def box27034_13_gram97_run0 : Option (Grid 12) := box27034_13_gram97_run0Rows.map Grid.ofRows
private theorem box27034_13_gram97_run0_eq : (box27034_13_gram87_right.bind (run row27034Orientation.signs 17 0x91439341213032109143934190412130321091439341914321606140936461436340)) = box27034_13_gram97_run0 := by decide +kernel

private theorem box27034_13_gram97_run : box27034_13_gram87_right.bind (run row27034Orientation.signs 17 0x91439341213032109143934190412130321091439341914321606140936461436340) = box27034_13_gram97_run0 :=
  box27034_13_gram97_run0_eq

private def box27034_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram97_run0 0 0 0 6 (60338984123167) false).map Grid.toRows)
private def box27034_13_gram97_left : Option (Grid 12) := box27034_13_gram97_leftRows.map Grid.ofRows
private theorem box27034_13_gram97_left_eq : splitChild? row27034Orientation.signs box27034_13_gram97_run0 0 0 0 6 (60338984123167) false = box27034_13_gram97_left := by decide +kernel

private def box27034_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram97_run0 0 0 0 6 (60338984123167) true).map Grid.toRows)
private def box27034_13_gram97_right : Option (Grid 12) := box27034_13_gram97_rightRows.map Grid.ofRows
private theorem box27034_13_gram97_right_eq : splitChild? row27034Orientation.signs box27034_13_gram97_run0 0 0 0 6 (60338984123167) true = box27034_13_gram97_right := by decide +kernel

private def box27034_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram97_left.bind (run row27034Orientation.signs 7 0x6432423121306320321021606140))).map Grid.toRows)
private def box27034_13_gram98_run0 : Option (Grid 12) := box27034_13_gram98_run0Rows.map Grid.ofRows
private theorem box27034_13_gram98_run0_eq : (box27034_13_gram97_left.bind (run row27034Orientation.signs 7 0x6432423121306320321021606140)) = box27034_13_gram98_run0 := by decide +kernel

private theorem box27034_13_gram98_run : box27034_13_gram97_left.bind (run row27034Orientation.signs 7 0x6432423121306320321021606140) = box27034_13_gram98_run0 :=
  box27034_13_gram98_run0_eq

def box27034_13_gram98 : Tree 12 := .close 7 0x6432423121306320321021606140
private theorem box27034_13_gram98_checked : box27034_13_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram97_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram98_run (by decide +kernel)

private def box27034_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram97_right.bind (run row27034Orientation.signs 19 0x9341934091409043936293419231903191403210906292319031213032109341216063406140))).map Grid.toRows)
private def box27034_13_gram99_run0 : Option (Grid 12) := box27034_13_gram99_run0Rows.map Grid.ofRows
private theorem box27034_13_gram99_run0_eq : (box27034_13_gram97_right.bind (run row27034Orientation.signs 19 0x9341934091409043936293419231903191403210906292319031213032109341216063406140)) = box27034_13_gram99_run0 := by decide +kernel

private theorem box27034_13_gram99_run : box27034_13_gram97_right.bind (run row27034Orientation.signs 19 0x9341934091409043936293419231903191403210906292319031213032109341216063406140) = box27034_13_gram99_run0 :=
  box27034_13_gram99_run0_eq

def box27034_13_gram99 : Tree 12 := .close 19 0x9341934091409043936293419231903191403210906292319031213032109341216063406140
private theorem box27034_13_gram99_checked : box27034_13_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram97_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram99_run (by decide +kernel)

def box27034_13_gram97 : Tree 12 := .split 17 0x91439341213032109143934190412130321091439341914321606140936461436340 0 6 (60338984123167) box27034_13_gram98 box27034_13_gram99
private theorem box27034_13_gram97_checked : box27034_13_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram87_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram97_run box27034_13_gram97_left_eq box27034_13_gram97_right_eq box27034_13_gram98_checked box27034_13_gram99_checked

def box27034_13_gram87 : Tree 12 := .split 5 0x21306320321021b0b410 4 6 (-73001715535640) box27034_13_gram88 box27034_13_gram97
private theorem box27034_13_gram87_checked : box27034_13_gram87.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram86_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram87_run box27034_13_gram87_left_eq box27034_13_gram87_right_eq box27034_13_gram88_checked box27034_13_gram97_checked

private def box27034_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram86_right.bind (run row27034Orientation.signs 3 0xb430b130b410))).map Grid.toRows)
private def box27034_13_gram100_run0 : Option (Grid 12) := box27034_13_gram100_run0Rows.map Grid.ofRows
private theorem box27034_13_gram100_run0_eq : (box27034_13_gram86_right.bind (run row27034Orientation.signs 3 0xb430b130b410)) = box27034_13_gram100_run0 := by decide +kernel

private theorem box27034_13_gram100_run : box27034_13_gram86_right.bind (run row27034Orientation.signs 3 0xb430b130b410) = box27034_13_gram100_run0 :=
  box27034_13_gram100_run0_eq

private def box27034_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram100_run0 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box27034_13_gram100_left : Option (Grid 12) := box27034_13_gram100_leftRows.map Grid.ofRows
private theorem box27034_13_gram100_left_eq : splitChild? row27034Orientation.signs box27034_13_gram100_run0 0 0 4 6 (-73001715535640) false = box27034_13_gram100_left := by decide +kernel

private def box27034_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram100_run0 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box27034_13_gram100_right : Option (Grid 12) := box27034_13_gram100_rightRows.map Grid.ofRows
private theorem box27034_13_gram100_right_eq : splitChild? row27034Orientation.signs box27034_13_gram100_run0 0 0 4 6 (-73001715535640) true = box27034_13_gram100_right := by decide +kernel

private def box27034_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram100_left.bind (run row27034Orientation.signs 13 0x614365b0634021306310321050b161b021b0b140b496b4606140))).map Grid.toRows)
private def box27034_13_gram101_run0 : Option (Grid 12) := box27034_13_gram101_run0Rows.map Grid.ofRows
private theorem box27034_13_gram101_run0_eq : (box27034_13_gram100_left.bind (run row27034Orientation.signs 13 0x614365b0634021306310321050b161b021b0b140b496b4606140)) = box27034_13_gram101_run0 := by decide +kernel

private theorem box27034_13_gram101_run : box27034_13_gram100_left.bind (run row27034Orientation.signs 13 0x614365b0634021306310321050b161b021b0b140b496b4606140) = box27034_13_gram101_run0 :=
  box27034_13_gram101_run0_eq

private def box27034_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram101_run0 0 0 0 6 (60338984123167) false).map Grid.toRows)
private def box27034_13_gram101_left : Option (Grid 12) := box27034_13_gram101_leftRows.map Grid.ofRows
private theorem box27034_13_gram101_left_eq : splitChild? row27034Orientation.signs box27034_13_gram101_run0 0 0 0 6 (60338984123167) false = box27034_13_gram101_left := by decide +kernel

private def box27034_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram101_run0 0 0 0 6 (60338984123167) true).map Grid.toRows)
private def box27034_13_gram101_right : Option (Grid 12) := box27034_13_gram101_rightRows.map Grid.ofRows
private theorem box27034_13_gram101_right_eq : splitChild? row27034Orientation.signs box27034_13_gram101_run0 0 0 0 6 (60338984123167) true = box27034_13_gram101_right := by decide +kernel

private def box27034_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram101_left.bind (run row27034Orientation.signs 32 0x429692b4b964b26492b3423164b0b450b350b240213042103210b9645041423154b0b450b340213032109364506165b054b042b0b4605460b260216063406140))).map Grid.toRows)
private def box27034_13_gram102_run0 : Option (Grid 12) := box27034_13_gram102_run0Rows.map Grid.ofRows
private theorem box27034_13_gram102_run0_eq : (box27034_13_gram101_left.bind (run row27034Orientation.signs 32 0x429692b4b964b26492b3423164b0b450b350b240213042103210b9645041423154b0b450b340213032109364506165b054b042b0b4605460b260216063406140)) = box27034_13_gram102_run0 := by decide +kernel

private theorem box27034_13_gram102_run : box27034_13_gram101_left.bind (run row27034Orientation.signs 32 0x429692b4b964b26492b3423164b0b450b350b240213042103210b9645041423154b0b450b340213032109364506165b054b042b0b4605460b260216063406140) = box27034_13_gram102_run0 :=
  box27034_13_gram102_run0_eq

def box27034_13_gram102 : Tree 12 := .close 32 0x429692b4b964b26492b3423164b0b450b350b240213042103210b9645041423154b0b450b340213032109364506165b054b042b0b4605460b260216063406140
private theorem box27034_13_gram102_checked : box27034_13_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram101_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram102_run (by decide +kernel)

private def box27034_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram101_right.bind (run row27034Orientation.signs 32 0xb960b94090b6b49690b4b96464b0b940b496b9409062b45092b690b6b964504154b0b450504154b0b450504154b0b450504154b0b450504154b05061b2606140))).map Grid.toRows)
private def box27034_13_gram103_run0 : Option (Grid 12) := box27034_13_gram103_run0Rows.map Grid.ofRows
private theorem box27034_13_gram103_run0_eq : (box27034_13_gram101_right.bind (run row27034Orientation.signs 32 0xb960b94090b6b49690b4b96464b0b940b496b9409062b45092b690b6b964504154b0b450504154b0b450504154b0b450504154b0b450504154b05061b2606140)) = box27034_13_gram103_run0 := by decide +kernel

private theorem box27034_13_gram103_run : box27034_13_gram101_right.bind (run row27034Orientation.signs 32 0xb960b94090b6b49690b4b96464b0b940b496b9409062b45092b690b6b964504154b0b450504154b0b450504154b0b450504154b0b450504154b05061b2606140) = box27034_13_gram103_run0 :=
  box27034_13_gram103_run0_eq

def box27034_13_gram103 : Tree 12 := .close 32 0xb960b94090b6b49690b4b96464b0b940b496b9409062b45092b690b6b964504154b0b450504154b0b450504154b0b450504154b0b450504154b05061b2606140
private theorem box27034_13_gram103_checked : box27034_13_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram101_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram103_run (by decide +kernel)

def box27034_13_gram101 : Tree 12 := .split 13 0x614365b0634021306310321050b161b021b0b140b496b4606140 0 6 (60338984123167) box27034_13_gram102 box27034_13_gram103
private theorem box27034_13_gram101_checked : box27034_13_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram100_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram101_run box27034_13_gram101_left_eq box27034_13_gram101_right_eq box27034_13_gram102_checked box27034_13_gram103_checked

private def box27034_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram100_right.bind (run row27034Orientation.signs 9 0x40b5b451504154b0546065b050b1b140b460))).map Grid.toRows)
private def box27034_13_gram104_run0 : Option (Grid 12) := box27034_13_gram104_run0Rows.map Grid.ofRows
private theorem box27034_13_gram104_run0_eq : (box27034_13_gram100_right.bind (run row27034Orientation.signs 9 0x40b5b451504154b0546065b050b1b140b460)) = box27034_13_gram104_run0 := by decide +kernel

private theorem box27034_13_gram104_run : box27034_13_gram100_right.bind (run row27034Orientation.signs 9 0x40b5b451504154b0546065b050b1b140b460) = box27034_13_gram104_run0 :=
  box27034_13_gram104_run0_eq

def box27034_13_gram104 : Tree 12 := .close 9 0x40b5b451504154b0546065b050b1b140b460
private theorem box27034_13_gram104_checked : box27034_13_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram100_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram104_run (by decide +kernel)

def box27034_13_gram100 : Tree 12 := .split 3 0xb430b130b410 4 6 (-73001715535640) box27034_13_gram101 box27034_13_gram104
private theorem box27034_13_gram100_checked : box27034_13_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram86_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram100_run box27034_13_gram100_left_eq box27034_13_gram100_right_eq box27034_13_gram101_checked box27034_13_gram104_checked

def box27034_13_gram86 : Tree 12 := .split 0 0x0 0 11 (-23888773838125) box27034_13_gram87 box27034_13_gram100
private theorem box27034_13_gram86_checked : box27034_13_gram86.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram86_run box27034_13_gram86_left_eq box27034_13_gram86_right_eq box27034_13_gram87_checked box27034_13_gram100_checked

private theorem box27034_13_gram105_run : box27034_13_gram85_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram85_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram85_right

private def box27034_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram85_right 0 0 0 11 (-23888773838125) false).map Grid.toRows)
private def box27034_13_gram105_left : Option (Grid 12) := box27034_13_gram105_leftRows.map Grid.ofRows
private theorem box27034_13_gram105_left_eq : splitChild? row27034Orientation.signs box27034_13_gram85_right 0 0 0 11 (-23888773838125) false = box27034_13_gram105_left := by decide +kernel

private def box27034_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram85_right 0 0 0 11 (-23888773838125) true).map Grid.toRows)
private def box27034_13_gram105_right : Option (Grid 12) := box27034_13_gram105_rightRows.map Grid.ofRows
private theorem box27034_13_gram105_right_eq : splitChild? row27034Orientation.signs box27034_13_gram85_right 0 0 0 11 (-23888773838125) true = box27034_13_gram105_right := by decide +kernel

private def box27034_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram105_left.bind (run row27034Orientation.signs 8 0x4231423021306310321060b261b021b0))).map Grid.toRows)
private def box27034_13_gram106_run0 : Option (Grid 12) := box27034_13_gram106_run0Rows.map Grid.ofRows
private theorem box27034_13_gram106_run0_eq : (box27034_13_gram105_left.bind (run row27034Orientation.signs 8 0x4231423021306310321060b261b021b0)) = box27034_13_gram106_run0 := by decide +kernel

private theorem box27034_13_gram106_run : box27034_13_gram105_left.bind (run row27034Orientation.signs 8 0x4231423021306310321060b261b021b0) = box27034_13_gram106_run0 :=
  box27034_13_gram106_run0_eq

private def box27034_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram106_run0 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box27034_13_gram106_left : Option (Grid 12) := box27034_13_gram106_leftRows.map Grid.ofRows
private theorem box27034_13_gram106_left_eq : splitChild? row27034Orientation.signs box27034_13_gram106_run0 0 0 4 6 (-73001715535640) false = box27034_13_gram106_left := by decide +kernel

private def box27034_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram106_run0 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box27034_13_gram106_right : Option (Grid 12) := box27034_13_gram106_rightRows.map Grid.ofRows
private theorem box27034_13_gram106_right_eq : splitChild? row27034Orientation.signs box27034_13_gram106_run0 0 0 4 6 (-73001715535640) true = box27034_13_gram106_right := by decide +kernel

private def box27034_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram106_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_13_gram107_run0 : Option (Grid 12) := box27034_13_gram107_run0Rows.map Grid.ofRows
private theorem box27034_13_gram107_run0_eq : (box27034_13_gram106_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_13_gram107_run0 := by decide +kernel

private theorem box27034_13_gram107_run : box27034_13_gram106_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_13_gram107_run0 :=
  box27034_13_gram107_run0_eq

private def box27034_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram107_run0 0 0 0 11 (-47173649805495) false).map Grid.toRows)
private def box27034_13_gram107_left : Option (Grid 12) := box27034_13_gram107_leftRows.map Grid.ofRows
private theorem box27034_13_gram107_left_eq : splitChild? row27034Orientation.signs box27034_13_gram107_run0 0 0 0 11 (-47173649805495) false = box27034_13_gram107_left := by decide +kernel

private def box27034_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram107_run0 0 0 0 11 (-47173649805495) true).map Grid.toRows)
private def box27034_13_gram107_right : Option (Grid 12) := box27034_13_gram107_rightRows.map Grid.ofRows
private theorem box27034_13_gram107_right_eq : splitChild? row27034Orientation.signs box27034_13_gram107_run0 0 0 0 11 (-47173649805495) true = box27034_13_gram107_right := by decide +kernel

private def box27034_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram107_left.bind (run row27034Orientation.signs 15 0x429660b2b26092b6b96460b2b460b26060b2b26060b2b26060b2b410b210))).map Grid.toRows)
private def box27034_13_gram108_run0 : Option (Grid 12) := box27034_13_gram108_run0Rows.map Grid.ofRows
private theorem box27034_13_gram108_run0_eq : (box27034_13_gram107_left.bind (run row27034Orientation.signs 15 0x429660b2b26092b6b96460b2b460b26060b2b26060b2b26060b2b410b210)) = box27034_13_gram108_run0 := by decide +kernel

private theorem box27034_13_gram108_run : box27034_13_gram107_left.bind (run row27034Orientation.signs 15 0x429660b2b26092b6b96460b2b460b26060b2b26060b2b26060b2b410b210) = box27034_13_gram108_run0 :=
  box27034_13_gram108_run0_eq

private def box27034_13_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram108_run0 0 0 4 6 (-95661427252296) false).map Grid.toRows)
private def box27034_13_gram108_left : Option (Grid 12) := box27034_13_gram108_leftRows.map Grid.ofRows
private theorem box27034_13_gram108_left_eq : splitChild? row27034Orientation.signs box27034_13_gram108_run0 0 0 4 6 (-95661427252296) false = box27034_13_gram108_left := by decide +kernel

private def box27034_13_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram108_run0 0 0 4 6 (-95661427252296) true).map Grid.toRows)
private def box27034_13_gram108_right : Option (Grid 12) := box27034_13_gram108_rightRows.map Grid.ofRows
private theorem box27034_13_gram108_right_eq : splitChild? row27034Orientation.signs box27034_13_gram108_run0 0 0 4 6 (-95661427252296) true = box27034_13_gram108_right := by decide +kernel

private def box27034_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram108_left.bind (run row27034Orientation.signs 6 0x429692b4b9649264b4604260))).map Grid.toRows)
private def box27034_13_gram109_run0 : Option (Grid 12) := box27034_13_gram109_run0Rows.map Grid.ofRows
private theorem box27034_13_gram109_run0_eq : (box27034_13_gram108_left.bind (run row27034Orientation.signs 6 0x429692b4b9649264b4604260)) = box27034_13_gram109_run0 := by decide +kernel

private theorem box27034_13_gram109_run : box27034_13_gram108_left.bind (run row27034Orientation.signs 6 0x429692b4b9649264b4604260) = box27034_13_gram109_run0 :=
  box27034_13_gram109_run0_eq

def box27034_13_gram109 : Tree 12 := .close 6 0x429692b4b9649264b4604260
private theorem box27034_13_gram109_checked : box27034_13_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram108_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram109_run (by decide +kernel)

private def box27034_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram108_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_13_gram110_run0 : Option (Grid 12) := box27034_13_gram110_run0Rows.map Grid.ofRows
private theorem box27034_13_gram110_run0_eq : (box27034_13_gram108_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_13_gram110_run0 := by decide +kernel

private theorem box27034_13_gram110_run : box27034_13_gram108_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_13_gram110_run0 :=
  box27034_13_gram110_run0_eq

def box27034_13_gram110 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_13_gram110_checked : box27034_13_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram108_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram110_run (by decide +kernel)

def box27034_13_gram108 : Tree 12 := .split 15 0x429660b2b26092b6b96460b2b460b26060b2b26060b2b26060b2b410b210 4 6 (-95661427252296) box27034_13_gram109 box27034_13_gram110
private theorem box27034_13_gram108_checked : box27034_13_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram107_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram108_run box27034_13_gram108_left_eq box27034_13_gram108_right_eq box27034_13_gram109_checked box27034_13_gram110_checked

private def box27034_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram107_right.bind (run row27034Orientation.signs 4 0xb26060b2b260b410))).map Grid.toRows)
private def box27034_13_gram111_run0 : Option (Grid 12) := box27034_13_gram111_run0Rows.map Grid.ofRows
private theorem box27034_13_gram111_run0_eq : (box27034_13_gram107_right.bind (run row27034Orientation.signs 4 0xb26060b2b260b410)) = box27034_13_gram111_run0 := by decide +kernel

private theorem box27034_13_gram111_run : box27034_13_gram107_right.bind (run row27034Orientation.signs 4 0xb26060b2b260b410) = box27034_13_gram111_run0 :=
  box27034_13_gram111_run0_eq

private def box27034_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram111_run0 0 0 4 6 (-95661427252296) false).map Grid.toRows)
private def box27034_13_gram111_left : Option (Grid 12) := box27034_13_gram111_leftRows.map Grid.ofRows
private theorem box27034_13_gram111_left_eq : splitChild? row27034Orientation.signs box27034_13_gram111_run0 0 0 4 6 (-95661427252296) false = box27034_13_gram111_left := by decide +kernel

private def box27034_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram111_run0 0 0 4 6 (-95661427252296) true).map Grid.toRows)
private def box27034_13_gram111_right : Option (Grid 12) := box27034_13_gram111_rightRows.map Grid.ofRows
private theorem box27034_13_gram111_right_eq : splitChild? row27034Orientation.signs box27034_13_gram111_run0 0 0 4 6 (-95661427252296) true = box27034_13_gram111_right := by decide +kernel

private def box27034_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram111_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260))).map Grid.toRows)
private def box27034_13_gram112_run0 : Option (Grid 12) := box27034_13_gram112_run0Rows.map Grid.ofRows
private theorem box27034_13_gram112_run0_eq : (box27034_13_gram111_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260)) = box27034_13_gram112_run0 := by decide +kernel

private theorem box27034_13_gram112_run : box27034_13_gram111_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260) = box27034_13_gram112_run0 :=
  box27034_13_gram112_run0_eq

def box27034_13_gram112 : Tree 12 := .close 6 0x6420429692b6b964b4604260
private theorem box27034_13_gram112_checked : box27034_13_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram111_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram112_run (by decide +kernel)

private def box27034_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram111_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_13_gram113_run0 : Option (Grid 12) := box27034_13_gram113_run0Rows.map Grid.ofRows
private theorem box27034_13_gram113_run0_eq : (box27034_13_gram111_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_13_gram113_run0 := by decide +kernel

private theorem box27034_13_gram113_run : box27034_13_gram111_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_13_gram113_run0 :=
  box27034_13_gram113_run0_eq

def box27034_13_gram113 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_13_gram113_checked : box27034_13_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram111_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram113_run (by decide +kernel)

def box27034_13_gram111 : Tree 12 := .split 4 0xb26060b2b260b410 4 6 (-95661427252296) box27034_13_gram112 box27034_13_gram113
private theorem box27034_13_gram111_checked : box27034_13_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram107_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram111_run box27034_13_gram111_left_eq box27034_13_gram111_right_eq box27034_13_gram112_checked box27034_13_gram113_checked

def box27034_13_gram107 : Tree 12 := .split 1 0x4296 0 11 (-47173649805495) box27034_13_gram108 box27034_13_gram111
private theorem box27034_13_gram107_checked : box27034_13_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram106_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram107_run box27034_13_gram107_left_eq box27034_13_gram107_right_eq box27034_13_gram108_checked box27034_13_gram111_checked

private theorem box27034_13_gram114_run : box27034_13_gram106_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram106_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram106_right

private def box27034_13_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram106_right 0 0 0 11 (-47173649805495) false).map Grid.toRows)
private def box27034_13_gram114_left : Option (Grid 12) := box27034_13_gram114_leftRows.map Grid.ofRows
private theorem box27034_13_gram114_left_eq : splitChild? row27034Orientation.signs box27034_13_gram106_right 0 0 0 11 (-47173649805495) false = box27034_13_gram114_left := by decide +kernel

private def box27034_13_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram106_right 0 0 0 11 (-47173649805495) true).map Grid.toRows)
private def box27034_13_gram114_right : Option (Grid 12) := box27034_13_gram114_rightRows.map Grid.ofRows
private theorem box27034_13_gram114_right_eq : splitChild? row27034Orientation.signs box27034_13_gram106_right 0 0 0 11 (-47173649805495) true = box27034_13_gram114_right := by decide +kernel

private def box27034_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram114_left.bind (run row27034Orientation.signs 21 0x2130321060b2b2602130321060b2b2602130321060b2b26060b2b26060b2b2602130321060b221b0b260))).map Grid.toRows)
private def box27034_13_gram115_run0 : Option (Grid 12) := box27034_13_gram115_run0Rows.map Grid.ofRows
private theorem box27034_13_gram115_run0_eq : (box27034_13_gram114_left.bind (run row27034Orientation.signs 21 0x2130321060b2b2602130321060b2b2602130321060b2b26060b2b26060b2b2602130321060b221b0b260)) = box27034_13_gram115_run0 := by decide +kernel

private theorem box27034_13_gram115_run : box27034_13_gram114_left.bind (run row27034Orientation.signs 21 0x2130321060b2b2602130321060b2b2602130321060b2b26060b2b26060b2b2602130321060b221b0b260) = box27034_13_gram115_run0 :=
  box27034_13_gram115_run0_eq

private def box27034_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram115_run0 0 0 4 6 (-50342003818984) false).map Grid.toRows)
private def box27034_13_gram115_left : Option (Grid 12) := box27034_13_gram115_leftRows.map Grid.ofRows
private theorem box27034_13_gram115_left_eq : splitChild? row27034Orientation.signs box27034_13_gram115_run0 0 0 4 6 (-50342003818984) false = box27034_13_gram115_left := by decide +kernel

private def box27034_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram115_run0 0 0 4 6 (-50342003818984) true).map Grid.toRows)
private def box27034_13_gram115_right : Option (Grid 12) := box27034_13_gram115_rightRows.map Grid.ofRows
private theorem box27034_13_gram115_right_eq : splitChild? row27034Orientation.signs box27034_13_gram115_run0 0 0 4 6 (-50342003818984) true = box27034_13_gram115_right := by decide +kernel

private def box27034_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram115_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_13_gram116_run0 : Option (Grid 12) := box27034_13_gram116_run0Rows.map Grid.ofRows
private theorem box27034_13_gram116_run0_eq : (box27034_13_gram115_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_13_gram116_run0 := by decide +kernel

private theorem box27034_13_gram116_run : box27034_13_gram115_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_13_gram116_run0 :=
  box27034_13_gram116_run0_eq

def box27034_13_gram116 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_13_gram116_checked : box27034_13_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram115_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram116_run (by decide +kernel)

private def box27034_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram115_right.bind (run row27034Orientation.signs 17 0x93419340914090439362906293416340321092649164906460b2b260426021606140))).map Grid.toRows)
private def box27034_13_gram117_run0 : Option (Grid 12) := box27034_13_gram117_run0Rows.map Grid.ofRows
private theorem box27034_13_gram117_run0_eq : (box27034_13_gram115_right.bind (run row27034Orientation.signs 17 0x93419340914090439362906293416340321092649164906460b2b260426021606140)) = box27034_13_gram117_run0 := by decide +kernel

private theorem box27034_13_gram117_run : box27034_13_gram115_right.bind (run row27034Orientation.signs 17 0x93419340914090439362906293416340321092649164906460b2b260426021606140) = box27034_13_gram117_run0 :=
  box27034_13_gram117_run0_eq

def box27034_13_gram117 : Tree 12 := .close 17 0x93419340914090439362906293416340321092649164906460b2b260426021606140
private theorem box27034_13_gram117_checked : box27034_13_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram115_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram117_run (by decide +kernel)

def box27034_13_gram115 : Tree 12 := .split 21 0x2130321060b2b2602130321060b2b2602130321060b2b26060b2b26060b2b2602130321060b221b0b260 4 6 (-50342003818984) box27034_13_gram116 box27034_13_gram117
private theorem box27034_13_gram115_checked : box27034_13_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram114_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram115_run box27034_13_gram115_left_eq box27034_13_gram115_right_eq box27034_13_gram116_checked box27034_13_gram117_checked

private def box27034_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram114_right.bind (run row27034Orientation.signs 2 0x60b2b260))).map Grid.toRows)
private def box27034_13_gram118_run0 : Option (Grid 12) := box27034_13_gram118_run0Rows.map Grid.ofRows
private theorem box27034_13_gram118_run0_eq : (box27034_13_gram114_right.bind (run row27034Orientation.signs 2 0x60b2b260)) = box27034_13_gram118_run0 := by decide +kernel

private theorem box27034_13_gram118_run : box27034_13_gram114_right.bind (run row27034Orientation.signs 2 0x60b2b260) = box27034_13_gram118_run0 :=
  box27034_13_gram118_run0_eq

private def box27034_13_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram118_run0 0 0 4 6 (-50342003818984) false).map Grid.toRows)
private def box27034_13_gram118_left : Option (Grid 12) := box27034_13_gram118_leftRows.map Grid.ofRows
private theorem box27034_13_gram118_left_eq : splitChild? row27034Orientation.signs box27034_13_gram118_run0 0 0 4 6 (-50342003818984) false = box27034_13_gram118_left := by decide +kernel

private def box27034_13_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram118_run0 0 0 4 6 (-50342003818984) true).map Grid.toRows)
private def box27034_13_gram118_right : Option (Grid 12) := box27034_13_gram118_rightRows.map Grid.ofRows
private theorem box27034_13_gram118_right_eq : splitChild? row27034Orientation.signs box27034_13_gram118_run0 0 0 4 6 (-50342003818984) true = box27034_13_gram118_right := by decide +kernel

private def box27034_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram118_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_13_gram119_run0 : Option (Grid 12) := box27034_13_gram119_run0Rows.map Grid.ofRows
private theorem box27034_13_gram119_run0_eq : (box27034_13_gram118_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_13_gram119_run0 := by decide +kernel

private theorem box27034_13_gram119_run : box27034_13_gram118_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_13_gram119_run0 :=
  box27034_13_gram119_run0_eq

def box27034_13_gram119 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_13_gram119_checked : box27034_13_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram118_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram119_run (by decide +kernel)

private def box27034_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram118_right.bind (run row27034Orientation.signs 16 0x9341934091409043906293419031926491439341936491649064426063406140))).map Grid.toRows)
private def box27034_13_gram120_run0 : Option (Grid 12) := box27034_13_gram120_run0Rows.map Grid.ofRows
private theorem box27034_13_gram120_run0_eq : (box27034_13_gram118_right.bind (run row27034Orientation.signs 16 0x9341934091409043906293419031926491439341936491649064426063406140)) = box27034_13_gram120_run0 := by decide +kernel

private theorem box27034_13_gram120_run : box27034_13_gram118_right.bind (run row27034Orientation.signs 16 0x9341934091409043906293419031926491439341936491649064426063406140) = box27034_13_gram120_run0 :=
  box27034_13_gram120_run0_eq

def box27034_13_gram120 : Tree 12 := .close 16 0x9341934091409043906293419031926491439341936491649064426063406140
private theorem box27034_13_gram120_checked : box27034_13_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram118_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram120_run (by decide +kernel)

def box27034_13_gram118 : Tree 12 := .split 2 0x60b2b260 4 6 (-50342003818984) box27034_13_gram119 box27034_13_gram120
private theorem box27034_13_gram118_checked : box27034_13_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram114_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram118_run box27034_13_gram118_left_eq box27034_13_gram118_right_eq box27034_13_gram119_checked box27034_13_gram120_checked

def box27034_13_gram114 : Tree 12 := .split 0 0x0 0 11 (-47173649805495) box27034_13_gram115 box27034_13_gram118
private theorem box27034_13_gram114_checked : box27034_13_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram106_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram114_run box27034_13_gram114_left_eq box27034_13_gram114_right_eq box27034_13_gram115_checked box27034_13_gram118_checked

def box27034_13_gram106 : Tree 12 := .split 8 0x4231423021306310321060b261b021b0 4 6 (-73001715535640) box27034_13_gram107 box27034_13_gram114
private theorem box27034_13_gram106_checked : box27034_13_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram105_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram106_run box27034_13_gram106_left_eq box27034_13_gram106_right_eq box27034_13_gram107_checked box27034_13_gram114_checked

private def box27034_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram105_right.bind (run row27034Orientation.signs 5 0x60b261b0b430b130b410))).map Grid.toRows)
private def box27034_13_gram121_run0 : Option (Grid 12) := box27034_13_gram121_run0Rows.map Grid.ofRows
private theorem box27034_13_gram121_run0_eq : (box27034_13_gram105_right.bind (run row27034Orientation.signs 5 0x60b261b0b430b130b410)) = box27034_13_gram121_run0 := by decide +kernel

private theorem box27034_13_gram121_run : box27034_13_gram105_right.bind (run row27034Orientation.signs 5 0x60b261b0b430b130b410) = box27034_13_gram121_run0 :=
  box27034_13_gram121_run0_eq

private def box27034_13_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram121_run0 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box27034_13_gram121_left : Option (Grid 12) := box27034_13_gram121_leftRows.map Grid.ofRows
private theorem box27034_13_gram121_left_eq : splitChild? row27034Orientation.signs box27034_13_gram121_run0 0 0 4 6 (-73001715535640) false = box27034_13_gram121_left := by decide +kernel

private def box27034_13_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram121_run0 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box27034_13_gram121_right : Option (Grid 12) := box27034_13_gram121_rightRows.map Grid.ofRows
private theorem box27034_13_gram121_right_eq : splitChild? row27034Orientation.signs box27034_13_gram121_run0 0 0 4 6 (-73001715535640) true = box27034_13_gram121_right := by decide +kernel

private def box27034_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram121_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_13_gram122_run0 : Option (Grid 12) := box27034_13_gram122_run0Rows.map Grid.ofRows
private theorem box27034_13_gram122_run0_eq : (box27034_13_gram121_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_13_gram122_run0 := by decide +kernel

private theorem box27034_13_gram122_run : box27034_13_gram121_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_13_gram122_run0 :=
  box27034_13_gram122_run0_eq

private def box27034_13_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram122_run0 0 0 0 6 (125089803255974) false).map Grid.toRows)
private def box27034_13_gram122_left : Option (Grid 12) := box27034_13_gram122_leftRows.map Grid.ofRows
private theorem box27034_13_gram122_left_eq : splitChild? row27034Orientation.signs box27034_13_gram122_run0 0 0 0 6 (125089803255974) false = box27034_13_gram122_left := by decide +kernel

private def box27034_13_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram122_run0 0 0 0 6 (125089803255974) true).map Grid.toRows)
private def box27034_13_gram122_right : Option (Grid 12) := box27034_13_gram122_rightRows.map Grid.ofRows
private theorem box27034_13_gram122_right_eq : splitChild? row27034Orientation.signs box27034_13_gram122_run0 0 0 0 6 (125089803255974) true = box27034_13_gram122_right := by decide +kernel

private def box27034_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram122_left.bind (run row27034Orientation.signs 3 0x936463406310))).map Grid.toRows)
private def box27034_13_gram123_run0 : Option (Grid 12) := box27034_13_gram123_run0Rows.map Grid.ofRows
private theorem box27034_13_gram123_run0_eq : (box27034_13_gram122_left.bind (run row27034Orientation.signs 3 0x936463406310)) = box27034_13_gram123_run0 := by decide +kernel

private theorem box27034_13_gram123_run : box27034_13_gram122_left.bind (run row27034Orientation.signs 3 0x936463406310) = box27034_13_gram123_run0 :=
  box27034_13_gram123_run0_eq

private def box27034_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram123_run0 0 0 0 11 (-603897870755) false).map Grid.toRows)
private def box27034_13_gram123_left : Option (Grid 12) := box27034_13_gram123_leftRows.map Grid.ofRows
private theorem box27034_13_gram123_left_eq : splitChild? row27034Orientation.signs box27034_13_gram123_run0 0 0 0 11 (-603897870755) false = box27034_13_gram123_left := by decide +kernel

private def box27034_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram123_run0 0 0 0 11 (-603897870755) true).map Grid.toRows)
private def box27034_13_gram123_right : Option (Grid 12) := box27034_13_gram123_rightRows.map Grid.ofRows
private theorem box27034_13_gram123_right_eq : splitChild? row27034Orientation.signs box27034_13_gram123_run0 0 0 0 11 (-603897870755) true = box27034_13_gram123_right := by decide +kernel

private def box27034_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram123_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_13_gram124_run0 : Option (Grid 12) := box27034_13_gram124_run0Rows.map Grid.ofRows
private theorem box27034_13_gram124_run0_eq : (box27034_13_gram123_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_13_gram124_run0 := by decide +kernel

private theorem box27034_13_gram124_run : box27034_13_gram123_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_13_gram124_run0 :=
  box27034_13_gram124_run0_eq

private def box27034_13_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram124_run0 0 0 4 6 (-95661427252296) false).map Grid.toRows)
private def box27034_13_gram124_left : Option (Grid 12) := box27034_13_gram124_leftRows.map Grid.ofRows
private theorem box27034_13_gram124_left_eq : splitChild? row27034Orientation.signs box27034_13_gram124_run0 0 0 4 6 (-95661427252296) false = box27034_13_gram124_left := by decide +kernel

private def box27034_13_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram124_run0 0 0 4 6 (-95661427252296) true).map Grid.toRows)
private def box27034_13_gram124_right : Option (Grid 12) := box27034_13_gram124_rightRows.map Grid.ofRows
private theorem box27034_13_gram124_right_eq : splitChild? row27034Orientation.signs box27034_13_gram124_run0 0 0 4 6 (-95661427252296) true = box27034_13_gram124_right := by decide +kernel

private def box27034_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram124_left.bind (run row27034Orientation.signs 11 0x609490649062903192b690b6b96493649164b4606140))).map Grid.toRows)
private def box27034_13_gram125_run0 : Option (Grid 12) := box27034_13_gram125_run0Rows.map Grid.ofRows
private theorem box27034_13_gram125_run0_eq : (box27034_13_gram124_left.bind (run row27034Orientation.signs 11 0x609490649062903192b690b6b96493649164b4606140)) = box27034_13_gram125_run0 := by decide +kernel

private theorem box27034_13_gram125_run : box27034_13_gram124_left.bind (run row27034Orientation.signs 11 0x609490649062903192b690b6b96493649164b4606140) = box27034_13_gram125_run0 :=
  box27034_13_gram125_run0_eq

def box27034_13_gram125 : Tree 12 := .close 11 0x609490649062903192b690b6b96493649164b4606140
private theorem box27034_13_gram125_checked : box27034_13_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram124_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram125_run (by decide +kernel)

private def box27034_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram124_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_13_gram126_run0 : Option (Grid 12) := box27034_13_gram126_run0Rows.map Grid.ofRows
private theorem box27034_13_gram126_run0_eq : (box27034_13_gram124_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_13_gram126_run0 := by decide +kernel

private theorem box27034_13_gram126_run : box27034_13_gram124_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_13_gram126_run0 :=
  box27034_13_gram126_run0_eq

def box27034_13_gram126 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_13_gram126_checked : box27034_13_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram124_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram126_run (by decide +kernel)

def box27034_13_gram124 : Tree 12 := .split 1 0xb260 4 6 (-95661427252296) box27034_13_gram125 box27034_13_gram126
private theorem box27034_13_gram124_checked : box27034_13_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram123_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram124_run box27034_13_gram124_left_eq box27034_13_gram124_right_eq box27034_13_gram125_checked box27034_13_gram126_checked

private def box27034_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram123_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96342b032b0b340b460b260))).map Grid.toRows)
private def box27034_13_gram127_run0 : Option (Grid 12) := box27034_13_gram127_run0Rows.map Grid.ofRows
private theorem box27034_13_gram127_run0_eq : (box27034_13_gram123_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96342b032b0b340b460b260)) = box27034_13_gram127_run0 := by decide +kernel

private theorem box27034_13_gram127_run : box27034_13_gram123_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96342b032b0b340b460b260) = box27034_13_gram127_run0 :=
  box27034_13_gram127_run0_eq

def box27034_13_gram127 : Tree 12 := .close 9 0x6420429692b3b96342b032b0b340b460b260
private theorem box27034_13_gram127_checked : box27034_13_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram123_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram127_run (by decide +kernel)

def box27034_13_gram123 : Tree 12 := .split 3 0x936463406310 0 11 (-603897870755) box27034_13_gram124 box27034_13_gram127
private theorem box27034_13_gram123_checked : box27034_13_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram122_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram123_run box27034_13_gram123_left_eq box27034_13_gram123_right_eq box27034_13_gram124_checked box27034_13_gram127_checked

private theorem box27034_13_gram128_run : box27034_13_gram122_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram122_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram122_right

private def box27034_13_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram122_right 0 0 0 11 (-603897870755) false).map Grid.toRows)
private def box27034_13_gram128_left : Option (Grid 12) := box27034_13_gram128_leftRows.map Grid.ofRows
private theorem box27034_13_gram128_left_eq : splitChild? row27034Orientation.signs box27034_13_gram122_right 0 0 0 11 (-603897870755) false = box27034_13_gram128_left := by decide +kernel

private def box27034_13_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram122_right 0 0 0 11 (-603897870755) true).map Grid.toRows)
private def box27034_13_gram128_right : Option (Grid 12) := box27034_13_gram128_rightRows.map Grid.ofRows
private theorem box27034_13_gram128_right_eq : splitChild? row27034Orientation.signs box27034_13_gram122_right 0 0 0 11 (-603897870755) true = box27034_13_gram128_right := by decide +kernel

private def box27034_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram128_left.bind (run row27034Orientation.signs 5 0x42b0b460b26060b2b260))).map Grid.toRows)
private def box27034_13_gram129_run0 : Option (Grid 12) := box27034_13_gram129_run0Rows.map Grid.ofRows
private theorem box27034_13_gram129_run0_eq : (box27034_13_gram128_left.bind (run row27034Orientation.signs 5 0x42b0b460b26060b2b260)) = box27034_13_gram129_run0 := by decide +kernel

private theorem box27034_13_gram129_run : box27034_13_gram128_left.bind (run row27034Orientation.signs 5 0x42b0b460b26060b2b260) = box27034_13_gram129_run0 :=
  box27034_13_gram129_run0_eq

private def box27034_13_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram129_run0 0 0 4 6 (-95661427252296) false).map Grid.toRows)
private def box27034_13_gram129_left : Option (Grid 12) := box27034_13_gram129_leftRows.map Grid.ofRows
private theorem box27034_13_gram129_left_eq : splitChild? row27034Orientation.signs box27034_13_gram129_run0 0 0 4 6 (-95661427252296) false = box27034_13_gram129_left := by decide +kernel

private def box27034_13_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram129_run0 0 0 4 6 (-95661427252296) true).map Grid.toRows)
private def box27034_13_gram129_right : Option (Grid 12) := box27034_13_gram129_rightRows.map Grid.ofRows
private theorem box27034_13_gram129_right_eq : splitChild? row27034Orientation.signs box27034_13_gram129_run0 0 0 4 6 (-95661427252296) true = box27034_13_gram129_right := by decide +kernel

private def box27034_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram129_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_13_gram130_run0 : Option (Grid 12) := box27034_13_gram130_run0Rows.map Grid.ofRows
private theorem box27034_13_gram130_run0_eq : (box27034_13_gram129_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_13_gram130_run0 := by decide +kernel

private theorem box27034_13_gram130_run : box27034_13_gram129_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_13_gram130_run0 :=
  box27034_13_gram130_run0_eq

def box27034_13_gram130 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_13_gram130_checked : box27034_13_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram129_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram130_run (by decide +kernel)

private def box27034_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram129_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_13_gram131_run0 : Option (Grid 12) := box27034_13_gram131_run0Rows.map Grid.ofRows
private theorem box27034_13_gram131_run0_eq : (box27034_13_gram129_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_13_gram131_run0 := by decide +kernel

private theorem box27034_13_gram131_run : box27034_13_gram129_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_13_gram131_run0 :=
  box27034_13_gram131_run0_eq

def box27034_13_gram131 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_13_gram131_checked : box27034_13_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram129_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram131_run (by decide +kernel)

def box27034_13_gram129 : Tree 12 := .split 5 0x42b0b460b26060b2b260 4 6 (-95661427252296) box27034_13_gram130 box27034_13_gram131
private theorem box27034_13_gram129_checked : box27034_13_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram128_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram129_run box27034_13_gram129_left_eq box27034_13_gram129_right_eq box27034_13_gram130_checked box27034_13_gram131_checked

private def box27034_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram128_right.bind (run row27034Orientation.signs 3 0xb26060b2b260))).map Grid.toRows)
private def box27034_13_gram132_run0 : Option (Grid 12) := box27034_13_gram132_run0Rows.map Grid.ofRows
private theorem box27034_13_gram132_run0_eq : (box27034_13_gram128_right.bind (run row27034Orientation.signs 3 0xb26060b2b260)) = box27034_13_gram132_run0 := by decide +kernel

private theorem box27034_13_gram132_run : box27034_13_gram128_right.bind (run row27034Orientation.signs 3 0xb26060b2b260) = box27034_13_gram132_run0 :=
  box27034_13_gram132_run0_eq

private def box27034_13_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram132_run0 0 0 4 6 (-95661427252296) false).map Grid.toRows)
private def box27034_13_gram132_left : Option (Grid 12) := box27034_13_gram132_leftRows.map Grid.ofRows
private theorem box27034_13_gram132_left_eq : splitChild? row27034Orientation.signs box27034_13_gram132_run0 0 0 4 6 (-95661427252296) false = box27034_13_gram132_left := by decide +kernel

private def box27034_13_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram132_run0 0 0 4 6 (-95661427252296) true).map Grid.toRows)
private def box27034_13_gram132_right : Option (Grid 12) := box27034_13_gram132_rightRows.map Grid.ofRows
private theorem box27034_13_gram132_right_eq : splitChild? row27034Orientation.signs box27034_13_gram132_run0 0 0 4 6 (-95661427252296) true = box27034_13_gram132_right := by decide +kernel

private def box27034_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram132_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_13_gram133_run0 : Option (Grid 12) := box27034_13_gram133_run0Rows.map Grid.ofRows
private theorem box27034_13_gram133_run0_eq : (box27034_13_gram132_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_13_gram133_run0 := by decide +kernel

private theorem box27034_13_gram133_run : box27034_13_gram132_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_13_gram133_run0 :=
  box27034_13_gram133_run0_eq

def box27034_13_gram133 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_13_gram133_checked : box27034_13_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram132_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram133_run (by decide +kernel)

private def box27034_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram132_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_13_gram134_run0 : Option (Grid 12) := box27034_13_gram134_run0Rows.map Grid.ofRows
private theorem box27034_13_gram134_run0_eq : (box27034_13_gram132_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_13_gram134_run0 := by decide +kernel

private theorem box27034_13_gram134_run : box27034_13_gram132_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_13_gram134_run0 :=
  box27034_13_gram134_run0_eq

def box27034_13_gram134 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_13_gram134_checked : box27034_13_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram132_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram134_run (by decide +kernel)

def box27034_13_gram132 : Tree 12 := .split 3 0xb26060b2b260 4 6 (-95661427252296) box27034_13_gram133 box27034_13_gram134
private theorem box27034_13_gram132_checked : box27034_13_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram128_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram132_run box27034_13_gram132_left_eq box27034_13_gram132_right_eq box27034_13_gram133_checked box27034_13_gram134_checked

def box27034_13_gram128 : Tree 12 := .split 0 0x0 0 11 (-603897870755) box27034_13_gram129 box27034_13_gram132
private theorem box27034_13_gram128_checked : box27034_13_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram122_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram128_run box27034_13_gram128_left_eq box27034_13_gram128_right_eq box27034_13_gram129_checked box27034_13_gram132_checked

def box27034_13_gram122 : Tree 12 := .split 1 0x6140 0 6 (125089803255974) box27034_13_gram123 box27034_13_gram128
private theorem box27034_13_gram122_checked : box27034_13_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram121_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram122_run box27034_13_gram122_left_eq box27034_13_gram122_right_eq box27034_13_gram123_checked box27034_13_gram128_checked

private def box27034_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram121_right.bind (run row27034Orientation.signs 1 0x9064))).map Grid.toRows)
private def box27034_13_gram135_run0 : Option (Grid 12) := box27034_13_gram135_run0Rows.map Grid.ofRows
private theorem box27034_13_gram135_run0_eq : (box27034_13_gram121_right.bind (run row27034Orientation.signs 1 0x9064)) = box27034_13_gram135_run0 := by decide +kernel

private theorem box27034_13_gram135_run : box27034_13_gram121_right.bind (run row27034Orientation.signs 1 0x9064) = box27034_13_gram135_run0 :=
  box27034_13_gram135_run0_eq

private def box27034_13_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram135_run0 0 0 0 6 (125089803255974) false).map Grid.toRows)
private def box27034_13_gram135_left : Option (Grid 12) := box27034_13_gram135_leftRows.map Grid.ofRows
private theorem box27034_13_gram135_left_eq : splitChild? row27034Orientation.signs box27034_13_gram135_run0 0 0 0 6 (125089803255974) false = box27034_13_gram135_left := by decide +kernel

private def box27034_13_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram135_run0 0 0 0 6 (125089803255974) true).map Grid.toRows)
private def box27034_13_gram135_right : Option (Grid 12) := box27034_13_gram135_rightRows.map Grid.ofRows
private theorem box27034_13_gram135_right_eq : splitChild? row27034Orientation.signs box27034_13_gram135_run0 0 0 0 6 (125089803255974) true = box27034_13_gram135_right := by decide +kernel

private def box27034_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram135_left.bind (run row27034Orientation.signs 32 0x609490439062934164b092b0b450b940b264b064905391435341504164b054b0b4509350954093415341504195b054b0b450b940b9649541504154b0b450504154b0504154b05460506165b0506165b0506165b09062506165b09264916450b14260b1406140614342b0b460b26063406310))).map Grid.toRows)
private def box27034_13_gram136_run0 : Option (Grid 12) := box27034_13_gram136_run0Rows.map Grid.ofRows
private theorem box27034_13_gram136_run0_eq : (box27034_13_gram135_left.bind (run row27034Orientation.signs 32 0x609490439062934164b092b0b450b940b264b064905391435341504164b054b0b4509350954093415341504195b054b0b450b940b9649541504154b0b450504154b0504154b05460506165b0506165b0506165b09062506165b09264916450b14260b1406140614342b0b460b26063406310)) = box27034_13_gram136_run0 := by decide +kernel

private def box27034_13_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram136_run0.bind (run row27034Orientation.signs 25 0x609490439062934164b092b0b450b940b264b064905391435341504164b054b0b4509350954093415341504195b054b0b450))).map Grid.toRows)
private def box27034_13_gram136_run32 : Option (Grid 12) := box27034_13_gram136_run32Rows.map Grid.ofRows
private theorem box27034_13_gram136_run32_eq : (box27034_13_gram136_run0.bind (run row27034Orientation.signs 25 0x609490439062934164b092b0b450b940b264b064905391435341504164b054b0b4509350954093415341504195b054b0b450)) = box27034_13_gram136_run32 := by decide +kernel

private theorem box27034_13_gram136_run : box27034_13_gram135_left.bind (run row27034Orientation.signs 57 0x609490439062934164b092b0b450b940b264b064905391435341504164b054b0b4509350954093415341504195b054b0b450b940b9649541504154b0b450504154b0504154b05460506165b0506165b0506165b09062506165b09264916450b14260b1406140614342b0b460b26063406310) = box27034_13_gram136_run32 :=
  run_from_eq row27034Orientation.signs 32 25 0x609490439062934164b092b0b450b940b264b064905391435341504164b054b0b4509350954093415341504195b054b0b450b940b9649541504154b0b450504154b0504154b05460506165b0506165b0506165b09062506165b09264916450b14260b1406140614342b0b460b26063406310 box27034_13_gram136_run0_eq (box27034_13_gram136_run32_eq)

def box27034_13_gram136 : Tree 12 := .close 57 0x609490439062934164b092b0b450b940b264b064905391435341504164b054b0b4509350954093415341504195b054b0b450b940b9649541504154b0b450504154b0504154b05460506165b0506165b0506165b09062506165b09264916450b14260b1406140614342b0b460b26063406310
private theorem box27034_13_gram136_checked : box27034_13_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram135_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram136_run (by decide +kernel)

private def box27034_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram135_right.bind (run row27034Orientation.signs 10 0x421021606140614363406310906460b261b0b260))).map Grid.toRows)
private def box27034_13_gram137_run0 : Option (Grid 12) := box27034_13_gram137_run0Rows.map Grid.ofRows
private theorem box27034_13_gram137_run0_eq : (box27034_13_gram135_right.bind (run row27034Orientation.signs 10 0x421021606140614363406310906460b261b0b260)) = box27034_13_gram137_run0 := by decide +kernel

private theorem box27034_13_gram137_run : box27034_13_gram135_right.bind (run row27034Orientation.signs 10 0x421021606140614363406310906460b261b0b260) = box27034_13_gram137_run0 :=
  box27034_13_gram137_run0_eq

private def box27034_13_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram137_run0 0 0 0 11 (-603897870755) false).map Grid.toRows)
private def box27034_13_gram137_left : Option (Grid 12) := box27034_13_gram137_leftRows.map Grid.ofRows
private theorem box27034_13_gram137_left_eq : splitChild? row27034Orientation.signs box27034_13_gram137_run0 0 0 0 11 (-603897870755) false = box27034_13_gram137_left := by decide +kernel

private def box27034_13_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram137_run0 0 0 0 11 (-603897870755) true).map Grid.toRows)
private def box27034_13_gram137_right : Option (Grid 12) := box27034_13_gram137_rightRows.map Grid.ofRows
private theorem box27034_13_gram137_right_eq : splitChild? row27034Orientation.signs box27034_13_gram137_run0 0 0 0 11 (-603897870755) true = box27034_13_gram137_right := by decide +kernel

private def box27034_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram137_left.bind (run row27034Orientation.signs 32 0x934193409140904390629341903192b09350b9409540b9649143936290629541934153415041903195b054b032b0b450b350b940914393629341504154b032b0b450b350b340634092649143936290629341504154b032b0b460b2604260b450b350914360b293629341504154b032b0b350b3409264914393629341504154b032b0b460b2604260b34063409264914360b29362504154b032b0b460b2604260b34060b250b1b460b2606340b14093649264546360b2b460b2604260634060b242b0b260b410))).map Grid.toRows)
private def box27034_13_gram138_run0 : Option (Grid 12) := box27034_13_gram138_run0Rows.map Grid.ofRows
private theorem box27034_13_gram138_run0_eq : (box27034_13_gram137_left.bind (run row27034Orientation.signs 32 0x934193409140904390629341903192b09350b9409540b9649143936290629541934153415041903195b054b032b0b450b350b940914393629341504154b032b0b450b350b340634092649143936290629341504154b032b0b460b2604260b450b350914360b293629341504154b032b0b350b3409264914393629341504154b032b0b460b2604260b34063409264914360b29362504154b032b0b460b2604260b34060b250b1b460b2606340b14093649264546360b2b460b2604260634060b242b0b260b410)) = box27034_13_gram138_run0 := by decide +kernel

private def box27034_13_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram138_run0.bind (run row27034Orientation.signs 32 0x934193409140904390629341903192b09350b9409540b9649143936290629541934153415041903195b054b032b0b450b350b940914393629341504154b032b0b450b350b340634092649143936290629341504154b032b0b460b2604260b450b350914360b293629341504154b032b0b350b3409264914393629341504154b032b0b460b260))).map Grid.toRows)
private def box27034_13_gram138_run32 : Option (Grid 12) := box27034_13_gram138_run32Rows.map Grid.ofRows
private theorem box27034_13_gram138_run32_eq : (box27034_13_gram138_run0.bind (run row27034Orientation.signs 32 0x934193409140904390629341903192b09350b9409540b9649143936290629541934153415041903195b054b032b0b450b350b940914393629341504154b032b0b450b350b340634092649143936290629341504154b032b0b460b2604260b450b350914360b293629341504154b032b0b350b3409264914393629341504154b032b0b460b260)) = box27034_13_gram138_run32 := by decide +kernel

private def box27034_13_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram138_run32.bind (run row27034Orientation.signs 32 0x934193409140904390629341903192b09350b9409540b9649143936290629541934153415041903195b054b032b0b450b350b940914393629341504154b032b0b450b350b340))).map Grid.toRows)
private def box27034_13_gram138_run64 : Option (Grid 12) := box27034_13_gram138_run64Rows.map Grid.ofRows
private theorem box27034_13_gram138_run64_eq : (box27034_13_gram138_run32.bind (run row27034Orientation.signs 32 0x934193409140904390629341903192b09350b9409540b9649143936290629541934153415041903195b054b032b0b450b350b940914393629341504154b032b0b450b350b340)) = box27034_13_gram138_run64 := by decide +kernel

private def box27034_13_gram138_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram138_run64.bind (run row27034Orientation.signs 3 0x934193409140))).map Grid.toRows)
private def box27034_13_gram138_run96 : Option (Grid 12) := box27034_13_gram138_run96Rows.map Grid.ofRows
private theorem box27034_13_gram138_run96_eq : (box27034_13_gram138_run64.bind (run row27034Orientation.signs 3 0x934193409140)) = box27034_13_gram138_run96 := by decide +kernel

private theorem box27034_13_gram138_run : box27034_13_gram137_left.bind (run row27034Orientation.signs 99 0x934193409140904390629341903192b09350b9409540b9649143936290629541934153415041903195b054b032b0b450b350b940914393629341504154b032b0b450b350b340634092649143936290629341504154b032b0b460b2604260b450b350914360b293629341504154b032b0b350b3409264914393629341504154b032b0b460b2604260b34063409264914360b29362504154b032b0b460b2604260b34060b250b1b460b2606340b14093649264546360b2b460b2604260634060b242b0b260b410) = box27034_13_gram138_run96 :=
  run_from_eq row27034Orientation.signs 32 67 0x934193409140904390629341903192b09350b9409540b9649143936290629541934153415041903195b054b032b0b450b350b940914393629341504154b032b0b450b350b340634092649143936290629341504154b032b0b460b2604260b450b350914360b293629341504154b032b0b350b3409264914393629341504154b032b0b460b2604260b34063409264914360b29362504154b032b0b460b2604260b34060b250b1b460b2606340b14093649264546360b2b460b2604260634060b242b0b260b410 box27034_13_gram138_run0_eq (run_from_eq row27034Orientation.signs 32 35 0x934193409140904390629341903192b09350b9409540b9649143936290629541934153415041903195b054b032b0b450b350b940914393629341504154b032b0b450b350b340634092649143936290629341504154b032b0b460b2604260b450b350914360b293629341504154b032b0b350b3409264914393629341504154b032b0b460b260 box27034_13_gram138_run32_eq (run_from_eq row27034Orientation.signs 32 3 0x934193409140904390629341903192b09350b9409540b9649143936290629541934153415041903195b054b032b0b450b350b940914393629341504154b032b0b450b350b340 box27034_13_gram138_run64_eq (box27034_13_gram138_run96_eq)))

def box27034_13_gram138 : Tree 12 := .close 99 0x934193409140904390629341903192b09350b9409540b9649143936290629541934153415041903195b054b032b0b450b350b940914393629341504154b032b0b450b350b340634092649143936290629341504154b032b0b460b2604260b450b350914360b293629341504154b032b0b350b3409264914393629341504154b032b0b460b2604260b34063409264914360b29362504154b032b0b460b2604260b34060b250b1b460b2606340b14093649264546360b2b460b2604260634060b242b0b260b410
private theorem box27034_13_gram138_checked : box27034_13_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram137_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram138_run (by decide +kernel)

private def box27034_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram137_right.bind (run row27034Orientation.signs 29 0x319493509540906295415341504195b054b0b94092649062504154b042b0b450504154b09264504154b0546350b142b0b460b260b160b430b410))).map Grid.toRows)
private def box27034_13_gram139_run0 : Option (Grid 12) := box27034_13_gram139_run0Rows.map Grid.ofRows
private theorem box27034_13_gram139_run0_eq : (box27034_13_gram137_right.bind (run row27034Orientation.signs 29 0x319493509540906295415341504195b054b0b94092649062504154b042b0b450504154b09264504154b0546350b142b0b460b260b160b430b410)) = box27034_13_gram139_run0 := by decide +kernel

private theorem box27034_13_gram139_run : box27034_13_gram137_right.bind (run row27034Orientation.signs 29 0x319493509540906295415341504195b054b0b94092649062504154b042b0b450504154b09264504154b0546350b142b0b460b260b160b430b410) = box27034_13_gram139_run0 :=
  box27034_13_gram139_run0_eq

def box27034_13_gram139 : Tree 12 := .close 29 0x319493509540906295415341504195b054b0b94092649062504154b042b0b450504154b09264504154b0546350b142b0b460b260b160b430b410
private theorem box27034_13_gram139_checked : box27034_13_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram137_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram139_run (by decide +kernel)

def box27034_13_gram137 : Tree 12 := .split 10 0x421021606140614363406310906460b261b0b260 0 11 (-603897870755) box27034_13_gram138 box27034_13_gram139
private theorem box27034_13_gram137_checked : box27034_13_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram135_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram137_run box27034_13_gram137_left_eq box27034_13_gram137_right_eq box27034_13_gram138_checked box27034_13_gram139_checked

def box27034_13_gram135 : Tree 12 := .split 1 0x9064 0 6 (125089803255974) box27034_13_gram136 box27034_13_gram137
private theorem box27034_13_gram135_checked : box27034_13_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram121_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram135_run box27034_13_gram135_left_eq box27034_13_gram135_right_eq box27034_13_gram136_checked box27034_13_gram137_checked

def box27034_13_gram121 : Tree 12 := .split 5 0x60b261b0b430b130b410 4 6 (-73001715535640) box27034_13_gram122 box27034_13_gram135
private theorem box27034_13_gram121_checked : box27034_13_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram105_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram121_run box27034_13_gram121_left_eq box27034_13_gram121_right_eq box27034_13_gram122_checked box27034_13_gram135_checked

def box27034_13_gram105 : Tree 12 := .split 0 0x0 0 11 (-23888773838125) box27034_13_gram106 box27034_13_gram121
private theorem box27034_13_gram105_checked : box27034_13_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram85_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram105_run box27034_13_gram105_left_eq box27034_13_gram105_right_eq box27034_13_gram106_checked box27034_13_gram121_checked

def box27034_13_gram85 : Tree 12 := .split 0 0x0 0 6 (92995676144007) box27034_13_gram86 box27034_13_gram105
theorem box27034_13_gram85_checked : box27034_13_gram85.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram85_run box27034_13_gram85_left_eq box27034_13_gram85_right_eq box27034_13_gram86_checked box27034_13_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
