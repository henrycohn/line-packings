module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box13.Bounds

/-! # Gram checks for row 19921 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram3_right.bind (run row19921Orientation.signs 12 0x21b572a3b253a253a0512130321063b8a1b521b5a5b3b253))).map Grid.toRows)
private def box19921_13_gram33_run0 : Option (Grid 12) := box19921_13_gram33_run0Rows.map Grid.ofRows
private theorem box19921_13_gram33_run0_eq : (box19921_13_gram3_right.bind (run row19921Orientation.signs 12 0x21b572a3b253a253a0512130321063b8a1b521b5a5b3b253)) = box19921_13_gram33_run0 := by decide +kernel

private theorem box19921_13_gram33_run : box19921_13_gram3_right.bind (run row19921Orientation.signs 12 0x21b572a3b253a253a0512130321063b8a1b521b5a5b3b253) = box19921_13_gram33_run0 :=
  box19921_13_gram33_run0_eq

private def box19921_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram33_run0 0 0 1 11 (93328210768593) false).map Grid.toRows)
private def box19921_13_gram33_left : Option (Grid 12) := box19921_13_gram33_leftRows.map Grid.ofRows
private theorem box19921_13_gram33_left_eq : splitChild? row19921Orientation.signs box19921_13_gram33_run0 0 0 1 11 (93328210768593) false = box19921_13_gram33_left := by decide +kernel

private def box19921_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram33_run0 0 0 1 11 (93328210768593) true).map Grid.toRows)
private def box19921_13_gram33_right : Option (Grid 12) := box19921_13_gram33_rightRows.map Grid.ofRows
private theorem box19921_13_gram33_right_eq : splitChild? row19921Orientation.signs box19921_13_gram33_run0 0 0 1 11 (93328210768593) true = box19921_13_gram33_right := by decide +kernel

private def box19921_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram33_left.bind (run row19921Orientation.signs 3 0x32b1b2313210))).map Grid.toRows)
private def box19921_13_gram34_run0 : Option (Grid 12) := box19921_13_gram34_run0Rows.map Grid.ofRows
private theorem box19921_13_gram34_run0_eq : (box19921_13_gram33_left.bind (run row19921Orientation.signs 3 0x32b1b2313210)) = box19921_13_gram34_run0 := by decide +kernel

private theorem box19921_13_gram34_run : box19921_13_gram33_left.bind (run row19921Orientation.signs 3 0x32b1b2313210) = box19921_13_gram34_run0 :=
  box19921_13_gram34_run0_eq

def box19921_13_gram34 : Tree 12 := .close 3 0x32b1b2313210
private theorem box19921_13_gram34_checked : box19921_13_gram34.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram34_run (by decide +kernel)

private def box19921_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram33_right.bind (run row19921Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19921_13_gram35_run0 : Option (Grid 12) := box19921_13_gram35_run0Rows.map Grid.ofRows
private theorem box19921_13_gram35_run0_eq : (box19921_13_gram33_right.bind (run row19921Orientation.signs 1 0xb051)) = box19921_13_gram35_run0 := by decide +kernel

private theorem box19921_13_gram35_run : box19921_13_gram33_right.bind (run row19921Orientation.signs 1 0xb051) = box19921_13_gram35_run0 :=
  box19921_13_gram35_run0_eq

private def box19921_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram35_run0 0 0 3 11 (-73686053206437) false).map Grid.toRows)
private def box19921_13_gram35_left : Option (Grid 12) := box19921_13_gram35_leftRows.map Grid.ofRows
private theorem box19921_13_gram35_left_eq : splitChild? row19921Orientation.signs box19921_13_gram35_run0 0 0 3 11 (-73686053206437) false = box19921_13_gram35_left := by decide +kernel

private def box19921_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram35_run0 0 0 3 11 (-73686053206437) true).map Grid.toRows)
private def box19921_13_gram35_right : Option (Grid 12) := box19921_13_gram35_rightRows.map Grid.ofRows
private theorem box19921_13_gram35_right_eq : splitChild? row19921Orientation.signs box19921_13_gram35_run0 0 0 3 11 (-73686053206437) true = box19921_13_gram35_right := by decide +kernel

private def box19921_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram35_left.bind (run row19921Orientation.signs 11 0xb07363b2615270a365b221303210a3b7a0b3b073b253))).map Grid.toRows)
private def box19921_13_gram36_run0 : Option (Grid 12) := box19921_13_gram36_run0Rows.map Grid.ofRows
private theorem box19921_13_gram36_run0_eq : (box19921_13_gram35_left.bind (run row19921Orientation.signs 11 0xb07363b2615270a365b221303210a3b7a0b3b073b253)) = box19921_13_gram36_run0 := by decide +kernel

private theorem box19921_13_gram36_run : box19921_13_gram35_left.bind (run row19921Orientation.signs 11 0xb07363b2615270a365b221303210a3b7a0b3b073b253) = box19921_13_gram36_run0 :=
  box19921_13_gram36_run0_eq

private def box19921_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram36_run0 0 0 1 11 (104269197212971) false).map Grid.toRows)
private def box19921_13_gram36_left : Option (Grid 12) := box19921_13_gram36_leftRows.map Grid.ofRows
private theorem box19921_13_gram36_left_eq : splitChild? row19921Orientation.signs box19921_13_gram36_run0 0 0 1 11 (104269197212971) false = box19921_13_gram36_left := by decide +kernel

private def box19921_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram36_run0 0 0 1 11 (104269197212971) true).map Grid.toRows)
private def box19921_13_gram36_right : Option (Grid 12) := box19921_13_gram36_rightRows.map Grid.ofRows
private theorem box19921_13_gram36_right_eq : splitChild? row19921Orientation.signs box19921_13_gram36_run0 0 0 1 11 (104269197212971) true = box19921_13_gram36_right := by decide +kernel

private def box19921_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram36_left.bind (run row19921Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19921_13_gram37_run0 : Option (Grid 12) := box19921_13_gram37_run0Rows.map Grid.ofRows
private theorem box19921_13_gram37_run0_eq : (box19921_13_gram36_left.bind (run row19921Orientation.signs 2 0x30b1b031)) = box19921_13_gram37_run0 := by decide +kernel

private theorem box19921_13_gram37_run : box19921_13_gram36_left.bind (run row19921Orientation.signs 2 0x30b1b031) = box19921_13_gram37_run0 :=
  box19921_13_gram37_run0_eq

def box19921_13_gram37 : Tree 12 := .close 2 0x30b1b031
private theorem box19921_13_gram37_checked : box19921_13_gram37.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram37_run (by decide +kernel)

private def box19921_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram36_right.bind (run row19921Orientation.signs 6 0x61a464b0b480a1b76032b051))).map Grid.toRows)
private def box19921_13_gram38_run0 : Option (Grid 12) := box19921_13_gram38_run0Rows.map Grid.ofRows
private theorem box19921_13_gram38_run0_eq : (box19921_13_gram36_right.bind (run row19921Orientation.signs 6 0x61a464b0b480a1b76032b051)) = box19921_13_gram38_run0 := by decide +kernel

private theorem box19921_13_gram38_run : box19921_13_gram36_right.bind (run row19921Orientation.signs 6 0x61a464b0b480a1b76032b051) = box19921_13_gram38_run0 :=
  box19921_13_gram38_run0_eq

private def box19921_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram38_run0 0 0 3 11 (-80724369558415) false).map Grid.toRows)
private def box19921_13_gram38_left : Option (Grid 12) := box19921_13_gram38_leftRows.map Grid.ofRows
private theorem box19921_13_gram38_left_eq : splitChild? row19921Orientation.signs box19921_13_gram38_run0 0 0 3 11 (-80724369558415) false = box19921_13_gram38_left := by decide +kernel

private def box19921_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram38_run0 0 0 3 11 (-80724369558415) true).map Grid.toRows)
private def box19921_13_gram38_right : Option (Grid 12) := box19921_13_gram38_rightRows.map Grid.ofRows
private theorem box19921_13_gram38_right_eq : splitChild? row19921Orientation.signs box19921_13_gram38_run0 0 0 3 11 (-80724369558415) true = box19921_13_gram38_right := by decide +kernel

private def box19921_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram38_left.bind (run row19921Orientation.signs 15 0x61b261b02130321060b1547121303210a3b7a1b521b5a5b375b3b073b253))).map Grid.toRows)
private def box19921_13_gram39_run0 : Option (Grid 12) := box19921_13_gram39_run0Rows.map Grid.ofRows
private theorem box19921_13_gram39_run0_eq : (box19921_13_gram38_left.bind (run row19921Orientation.signs 15 0x61b261b02130321060b1547121303210a3b7a1b521b5a5b375b3b073b253)) = box19921_13_gram39_run0 := by decide +kernel

private theorem box19921_13_gram39_run : box19921_13_gram38_left.bind (run row19921Orientation.signs 15 0x61b261b02130321060b1547121303210a3b7a1b521b5a5b375b3b073b253) = box19921_13_gram39_run0 :=
  box19921_13_gram39_run0_eq

private def box19921_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram39_run0 0 0 1 11 (109739690435160) false).map Grid.toRows)
private def box19921_13_gram39_left : Option (Grid 12) := box19921_13_gram39_leftRows.map Grid.ofRows
private theorem box19921_13_gram39_left_eq : splitChild? row19921Orientation.signs box19921_13_gram39_run0 0 0 1 11 (109739690435160) false = box19921_13_gram39_left := by decide +kernel

private def box19921_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram39_run0 0 0 1 11 (109739690435160) true).map Grid.toRows)
private def box19921_13_gram39_right : Option (Grid 12) := box19921_13_gram39_rightRows.map Grid.ofRows
private theorem box19921_13_gram39_right_eq : splitChild? row19921Orientation.signs box19921_13_gram39_run0 0 0 1 11 (109739690435160) true = box19921_13_gram39_right := by decide +kernel

private def box19921_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram39_left.bind (run row19921Orientation.signs 17 0x724172314231723071302130321042a621b5a2b370b3b25364b153b1b451b251b031))).map Grid.toRows)
private def box19921_13_gram40_run0 : Option (Grid 12) := box19921_13_gram40_run0Rows.map Grid.ofRows
private theorem box19921_13_gram40_run0_eq : (box19921_13_gram39_left.bind (run row19921Orientation.signs 17 0x724172314231723071302130321042a621b5a2b370b3b25364b153b1b451b251b031)) = box19921_13_gram40_run0 := by decide +kernel

private theorem box19921_13_gram40_run : box19921_13_gram39_left.bind (run row19921Orientation.signs 17 0x724172314231723071302130321042a621b5a2b370b3b25364b153b1b451b251b031) = box19921_13_gram40_run0 :=
  box19921_13_gram40_run0_eq

def box19921_13_gram40 : Tree 12 := .close 17 0x724172314231723071302130321042a621b5a2b370b3b25364b153b1b451b251b031
private theorem box19921_13_gram40_checked : box19921_13_gram40.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram40_run (by decide +kernel)

private def box19921_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram39_right.bind (run row19921Orientation.signs 7 0x64b1b48061a4a1b364b1b251b051))).map Grid.toRows)
private def box19921_13_gram41_run0 : Option (Grid 12) := box19921_13_gram41_run0Rows.map Grid.ofRows
private theorem box19921_13_gram41_run0_eq : (box19921_13_gram39_right.bind (run row19921Orientation.signs 7 0x64b1b48061a4a1b364b1b251b051)) = box19921_13_gram41_run0 := by decide +kernel

private theorem box19921_13_gram41_run : box19921_13_gram39_right.bind (run row19921Orientation.signs 7 0x64b1b48061a4a1b364b1b251b051) = box19921_13_gram41_run0 :=
  box19921_13_gram41_run0_eq

private def box19921_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram41_run0 0 0 3 11 (-84243527734404) false).map Grid.toRows)
private def box19921_13_gram41_left : Option (Grid 12) := box19921_13_gram41_leftRows.map Grid.ofRows
private theorem box19921_13_gram41_left_eq : splitChild? row19921Orientation.signs box19921_13_gram41_run0 0 0 3 11 (-84243527734404) false = box19921_13_gram41_left := by decide +kernel

private def box19921_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram41_run0 0 0 3 11 (-84243527734404) true).map Grid.toRows)
private def box19921_13_gram41_right : Option (Grid 12) := box19921_13_gram41_rightRows.map Grid.ofRows
private theorem box19921_13_gram41_right_eq : splitChild? row19921Orientation.signs box19921_13_gram41_run0 0 0 3 11 (-84243527734404) true = box19921_13_gram41_right := by decide +kernel

private def box19921_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram41_left.bind (run row19921Orientation.signs 22 0xa54354324321213042a6a263a2536320321043a721b543a5a5b360b15471a3b761a475b3a1b3b073b25353b1))).map Grid.toRows)
private def box19921_13_gram42_run0 : Option (Grid 12) := box19921_13_gram42_run0Rows.map Grid.ofRows
private theorem box19921_13_gram42_run0_eq : (box19921_13_gram41_left.bind (run row19921Orientation.signs 22 0xa54354324321213042a6a263a2536320321043a721b543a5a5b360b15471a3b761a475b3a1b3b073b25353b1)) = box19921_13_gram42_run0 := by decide +kernel

private theorem box19921_13_gram42_run : box19921_13_gram41_left.bind (run row19921Orientation.signs 22 0xa54354324321213042a6a263a2536320321043a721b543a5a5b360b15471a3b761a475b3a1b3b073b25353b1) = box19921_13_gram42_run0 :=
  box19921_13_gram42_run0_eq

def box19921_13_gram42 : Tree 12 := .close 22 0xa54354324321213042a6a263a2536320321043a721b543a5a5b360b15471a3b761a475b3a1b3b073b25353b1
private theorem box19921_13_gram42_checked : box19921_13_gram42.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box19921_13_gram42_run (by decide +kernel)

private def box19921_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram41_right.bind (run row19921Orientation.signs 20 0xa1434372743272414231432121303210a3b742a6a1b521b543a5a5b3a2b372b3a1b3b253725353b1))).map Grid.toRows)
private def box19921_13_gram43_run0 : Option (Grid 12) := box19921_13_gram43_run0Rows.map Grid.ofRows
private theorem box19921_13_gram43_run0_eq : (box19921_13_gram41_right.bind (run row19921Orientation.signs 20 0xa1434372743272414231432121303210a3b742a6a1b521b543a5a5b3a2b372b3a1b3b253725353b1)) = box19921_13_gram43_run0 := by decide +kernel

private theorem box19921_13_gram43_run : box19921_13_gram41_right.bind (run row19921Orientation.signs 20 0xa1434372743272414231432121303210a3b742a6a1b521b543a5a5b3a2b372b3a1b3b253725353b1) = box19921_13_gram43_run0 :=
  box19921_13_gram43_run0_eq

def box19921_13_gram43 : Tree 12 := .close 20 0xa1434372743272414231432121303210a3b742a6a1b521b543a5a5b3a2b372b3a1b3b253725353b1
private theorem box19921_13_gram43_checked : box19921_13_gram43.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram43_run (by decide +kernel)

def box19921_13_gram41 : Tree 12 := .split 7 0x64b1b48061a4a1b364b1b251b051 3 11 (-84243527734404) box19921_13_gram42 box19921_13_gram43
private theorem box19921_13_gram41_checked : box19921_13_gram41.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram41_run box19921_13_gram41_left_eq box19921_13_gram41_right_eq box19921_13_gram42_checked box19921_13_gram43_checked

def box19921_13_gram39 : Tree 12 := .split 15 0x61b261b02130321060b1547121303210a3b7a1b521b5a5b375b3b073b253 1 11 (109739690435160) box19921_13_gram40 box19921_13_gram41
private theorem box19921_13_gram39_checked : box19921_13_gram39.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram39_run box19921_13_gram39_left_eq box19921_13_gram39_right_eq box19921_13_gram40_checked box19921_13_gram41_checked

private def box19921_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram38_right.bind (run row19921Orientation.signs 21 0x61a4a1b364b261b24271b251b23164b0b480a1802130321042a621b5a2b372b3a0b3b253725353b1b031))).map Grid.toRows)
private def box19921_13_gram44_run0 : Option (Grid 12) := box19921_13_gram44_run0Rows.map Grid.ofRows
private theorem box19921_13_gram44_run0_eq : (box19921_13_gram38_right.bind (run row19921Orientation.signs 21 0x61a4a1b364b261b24271b251b23164b0b480a1802130321042a621b5a2b372b3a0b3b253725353b1b031)) = box19921_13_gram44_run0 := by decide +kernel

private theorem box19921_13_gram44_run : box19921_13_gram38_right.bind (run row19921Orientation.signs 21 0x61a4a1b364b261b24271b251b23164b0b480a1802130321042a621b5a2b372b3a0b3b253725353b1b031) = box19921_13_gram44_run0 :=
  box19921_13_gram44_run0_eq

def box19921_13_gram44 : Tree 12 := .close 21 0x61a4a1b364b261b24271b251b23164b0b480a1802130321042a621b5a2b372b3a0b3b253725353b1b031
private theorem box19921_13_gram44_checked : box19921_13_gram44.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram44_run (by decide +kernel)

def box19921_13_gram38 : Tree 12 := .split 6 0x61a464b0b480a1b76032b051 3 11 (-80724369558415) box19921_13_gram39 box19921_13_gram44
private theorem box19921_13_gram38_checked : box19921_13_gram38.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram38_run box19921_13_gram38_left_eq box19921_13_gram38_right_eq box19921_13_gram39_checked box19921_13_gram44_checked

def box19921_13_gram36 : Tree 12 := .split 11 0xb07363b2615270a365b221303210a3b7a0b3b073b253 1 11 (104269197212971) box19921_13_gram37 box19921_13_gram38
private theorem box19921_13_gram36_checked : box19921_13_gram36.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram36_run box19921_13_gram36_left_eq box19921_13_gram36_right_eq box19921_13_gram37_checked box19921_13_gram38_checked

private def box19921_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram35_right.bind (run row19921Orientation.signs 5 0xb031b130b310b083b031))).map Grid.toRows)
private def box19921_13_gram45_run0 : Option (Grid 12) := box19921_13_gram45_run0Rows.map Grid.ofRows
private theorem box19921_13_gram45_run0_eq : (box19921_13_gram35_right.bind (run row19921Orientation.signs 5 0xb031b130b310b083b031)) = box19921_13_gram45_run0 := by decide +kernel

private theorem box19921_13_gram45_run : box19921_13_gram35_right.bind (run row19921Orientation.signs 5 0xb031b130b310b083b031) = box19921_13_gram45_run0 :=
  box19921_13_gram45_run0_eq

def box19921_13_gram45 : Tree 12 := .close 5 0xb031b130b310b083b031
private theorem box19921_13_gram45_checked : box19921_13_gram45.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box19921_13_gram45_run (by decide +kernel)

def box19921_13_gram35 : Tree 12 := .split 1 0xb051 3 11 (-73686053206437) box19921_13_gram36 box19921_13_gram45
private theorem box19921_13_gram35_checked : box19921_13_gram35.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram35_run box19921_13_gram35_left_eq box19921_13_gram35_right_eq box19921_13_gram36_checked box19921_13_gram45_checked

def box19921_13_gram33 : Tree 12 := .split 12 0x21b572a3b253a253a0512130321063b8a1b521b5a5b3b253 1 11 (93328210768593) box19921_13_gram34 box19921_13_gram35
theorem box19921_13_gram33_checked : box19921_13_gram33.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram33_run box19921_13_gram33_left_eq box19921_13_gram33_right_eq box19921_13_gram34_checked box19921_13_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
