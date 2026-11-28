module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram145_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_28_gram169_run0 : Option (Grid 12) := box30328_28_gram169_run0Rows.map Grid.ofRows
private theorem box30328_28_gram169_run0_eq : (box30328_28_gram145_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_28_gram169_run0 := by decide +kernel

private theorem box30328_28_gram169_run : box30328_28_gram145_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_28_gram169_run0 :=
  box30328_28_gram169_run0_eq

private def box30328_28_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram169_run0 0 0 0 5 (96415740332583) false).map Grid.toRows)
private def box30328_28_gram169_left : Option (Grid 12) := box30328_28_gram169_leftRows.map Grid.ofRows
private theorem box30328_28_gram169_left_eq : splitChild? row30328Orientation.signs box30328_28_gram169_run0 0 0 0 5 (96415740332583) false = box30328_28_gram169_left := by decide +kernel

private def box30328_28_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram169_run0 0 0 0 5 (96415740332583) true).map Grid.toRows)
private def box30328_28_gram169_right : Option (Grid 12) := box30328_28_gram169_rightRows.map Grid.ofRows
private theorem box30328_28_gram169_right_eq : splitChild? row30328Orientation.signs box30328_28_gram169_run0 0 0 0 5 (96415740332583) true = box30328_28_gram169_right := by decide +kernel

private def box30328_28_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram169_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_28_gram170_run0 : Option (Grid 12) := box30328_28_gram170_run0Rows.map Grid.ofRows
private theorem box30328_28_gram170_run0_eq : (box30328_28_gram169_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_28_gram170_run0 := by decide +kernel

private theorem box30328_28_gram170_run : box30328_28_gram169_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_28_gram170_run0 :=
  box30328_28_gram170_run0_eq

private def box30328_28_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram170_run0 0 0 0 7 (141507325715165) false).map Grid.toRows)
private def box30328_28_gram170_left : Option (Grid 12) := box30328_28_gram170_leftRows.map Grid.ofRows
private theorem box30328_28_gram170_left_eq : splitChild? row30328Orientation.signs box30328_28_gram170_run0 0 0 0 7 (141507325715165) false = box30328_28_gram170_left := by decide +kernel

private def box30328_28_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram170_run0 0 0 0 7 (141507325715165) true).map Grid.toRows)
private def box30328_28_gram170_right : Option (Grid 12) := box30328_28_gram170_rightRows.map Grid.ofRows
private theorem box30328_28_gram170_right_eq : splitChild? row30328Orientation.signs box30328_28_gram170_run0 0 0 0 7 (141507325715165) true = box30328_28_gram170_right := by decide +kernel

private def box30328_28_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram170_left.bind (run row30328Orientation.signs 6 0x5320312053a7a37232707120))).map Grid.toRows)
private def box30328_28_gram171_run0 : Option (Grid 12) := box30328_28_gram171_run0Rows.map Grid.ofRows
private theorem box30328_28_gram171_run0_eq : (box30328_28_gram170_left.bind (run row30328Orientation.signs 6 0x5320312053a7a37232707120)) = box30328_28_gram171_run0 := by decide +kernel

private theorem box30328_28_gram171_run : box30328_28_gram170_left.bind (run row30328Orientation.signs 6 0x5320312053a7a37232707120) = box30328_28_gram171_run0 :=
  box30328_28_gram171_run0_eq

private def box30328_28_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram171_run0 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram171_left : Option (Grid 12) := box30328_28_gram171_leftRows.map Grid.ofRows
private theorem box30328_28_gram171_left_eq : splitChild? row30328Orientation.signs box30328_28_gram171_run0 0 0 5 7 (-148820689048518) false = box30328_28_gram171_left := by decide +kernel

private def box30328_28_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram171_run0 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram171_right : Option (Grid 12) := box30328_28_gram171_rightRows.map Grid.ofRows
private theorem box30328_28_gram171_right_eq : splitChild? row30328Orientation.signs box30328_28_gram171_run0 0 0 5 7 (-148820689048518) true = box30328_28_gram171_right := by decide +kernel

private def box30328_28_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram171_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_28_gram172_run0 : Option (Grid 12) := box30328_28_gram172_run0Rows.map Grid.ofRows
private theorem box30328_28_gram172_run0_eq : (box30328_28_gram171_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_28_gram172_run0 := by decide +kernel

private theorem box30328_28_gram172_run : box30328_28_gram171_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_28_gram172_run0 :=
  box30328_28_gram172_run0_eq

private def box30328_28_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram172_run0 0 0 0 5 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram172_left : Option (Grid 12) := box30328_28_gram172_leftRows.map Grid.ofRows
private theorem box30328_28_gram172_left_eq : splitChild? row30328Orientation.signs box30328_28_gram172_run0 0 0 0 5 (85142843986937) false = box30328_28_gram172_left := by decide +kernel

private def box30328_28_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram172_run0 0 0 0 5 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram172_right : Option (Grid 12) := box30328_28_gram172_rightRows.map Grid.ofRows
private theorem box30328_28_gram172_right_eq : splitChild? row30328Orientation.signs box30328_28_gram172_run0 0 0 0 5 (85142843986937) true = box30328_28_gram172_right := by decide +kernel

private theorem box30328_28_gram173_run : box30328_28_gram172_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram172_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram172_left

private def box30328_28_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram172_left 0 0 0 7 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram173_left : Option (Grid 12) := box30328_28_gram173_leftRows.map Grid.ofRows
private theorem box30328_28_gram173_left_eq : splitChild? row30328Orientation.signs box30328_28_gram172_left 0 0 0 7 (130234429369519) false = box30328_28_gram173_left := by decide +kernel

private def box30328_28_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram172_left 0 0 0 7 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram173_right : Option (Grid 12) := box30328_28_gram173_rightRows.map Grid.ofRows
private theorem box30328_28_gram173_right_eq : splitChild? row30328Orientation.signs box30328_28_gram172_left 0 0 0 7 (130234429369519) true = box30328_28_gram173_right := by decide +kernel

private def box30328_28_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram173_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250))).map Grid.toRows)
private def box30328_28_gram174_run0 : Option (Grid 12) := box30328_28_gram174_run0Rows.map Grid.ofRows
private theorem box30328_28_gram174_run0_eq : (box30328_28_gram173_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250)) = box30328_28_gram174_run0 := by decide +kernel

private theorem box30328_28_gram174_run : box30328_28_gram173_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250) = box30328_28_gram174_run0 :=
  box30328_28_gram174_run0_eq

def box30328_28_gram174 : Tree 12 := .close 5 0xa075a072a052a2707250
private theorem box30328_28_gram174_checked : box30328_28_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram173_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram174_run (by decide +kernel)

private def box30328_28_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram173_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230))).map Grid.toRows)
private def box30328_28_gram175_run0 : Option (Grid 12) := box30328_28_gram175_run0Rows.map Grid.ofRows
private theorem box30328_28_gram175_run0_eq : (box30328_28_gram173_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230)) = box30328_28_gram175_run0 := by decide +kernel

private theorem box30328_28_gram175_run : box30328_28_gram173_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230) = box30328_28_gram175_run0 :=
  box30328_28_gram175_run0_eq

def box30328_28_gram175 : Tree 12 := .close 6 0x70a5a075a073a07272507230
private theorem box30328_28_gram175_checked : box30328_28_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram173_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram175_run (by decide +kernel)

def box30328_28_gram173 : Tree 12 := .split 0 0x0 0 7 (130234429369519) box30328_28_gram174 box30328_28_gram175
private theorem box30328_28_gram173_checked : box30328_28_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram172_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram173_run box30328_28_gram173_left_eq box30328_28_gram173_right_eq box30328_28_gram174_checked box30328_28_gram175_checked

private theorem box30328_28_gram176_run : box30328_28_gram172_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram172_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram172_right

private def box30328_28_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram172_right 0 0 0 7 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram176_left : Option (Grid 12) := box30328_28_gram176_leftRows.map Grid.ofRows
private theorem box30328_28_gram176_left_eq : splitChild? row30328Orientation.signs box30328_28_gram172_right 0 0 0 7 (130234429369519) false = box30328_28_gram176_left := by decide +kernel

private def box30328_28_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram172_right 0 0 0 7 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram176_right : Option (Grid 12) := box30328_28_gram176_rightRows.map Grid.ofRows
private theorem box30328_28_gram176_right_eq : splitChild? row30328Orientation.signs box30328_28_gram172_right 0 0 0 7 (130234429369519) true = box30328_28_gram176_right := by decide +kernel

private def box30328_28_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram176_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727250))).map Grid.toRows)
private def box30328_28_gram177_run0 : Option (Grid 12) := box30328_28_gram177_run0Rows.map Grid.ofRows
private theorem box30328_28_gram177_run0_eq : (box30328_28_gram176_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727250)) = box30328_28_gram177_run0 := by decide +kernel

private theorem box30328_28_gram177_run : box30328_28_gram176_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727250) = box30328_28_gram177_run0 :=
  box30328_28_gram177_run0_eq

def box30328_28_gram177 : Tree 12 := .close 4 0x70a5a075a0727250
private theorem box30328_28_gram177_checked : box30328_28_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram176_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram177_run (by decide +kernel)

private def box30328_28_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram176_right.bind (run row30328Orientation.signs 14 0xb0a5b075a075b073b3a2a07232a0a370a270b2a7a073a07272507230))).map Grid.toRows)
private def box30328_28_gram178_run0 : Option (Grid 12) := box30328_28_gram178_run0Rows.map Grid.ofRows
private theorem box30328_28_gram178_run0_eq : (box30328_28_gram176_right.bind (run row30328Orientation.signs 14 0xb0a5b075a075b073b3a2a07232a0a370a270b2a7a073a07272507230)) = box30328_28_gram178_run0 := by decide +kernel

private theorem box30328_28_gram178_run : box30328_28_gram176_right.bind (run row30328Orientation.signs 14 0xb0a5b075a075b073b3a2a07232a0a370a270b2a7a073a07272507230) = box30328_28_gram178_run0 :=
  box30328_28_gram178_run0_eq

def box30328_28_gram178 : Tree 12 := .close 14 0xb0a5b075a075b073b3a2a07232a0a370a270b2a7a073a07272507230
private theorem box30328_28_gram178_checked : box30328_28_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram176_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram178_run (by decide +kernel)

def box30328_28_gram176 : Tree 12 := .split 0 0x0 0 7 (130234429369519) box30328_28_gram177 box30328_28_gram178
private theorem box30328_28_gram176_checked : box30328_28_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram172_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram176_run box30328_28_gram176_left_eq box30328_28_gram176_right_eq box30328_28_gram177_checked box30328_28_gram178_checked

def box30328_28_gram172 : Tree 12 := .split 1 0xba75 0 5 (85142843986937) box30328_28_gram173 box30328_28_gram176
private theorem box30328_28_gram172_checked : box30328_28_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram171_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram172_run box30328_28_gram172_left_eq box30328_28_gram172_right_eq box30328_28_gram173_checked box30328_28_gram176_checked

private def box30328_28_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram171_right.bind (run row30328Orientation.signs 18 0x705353705320321053b731b7b3a5b1a571a5a175a3b7a1b7b3a571a5a3b7a1b7b3a5ba75))).map Grid.toRows)
private def box30328_28_gram179_run0 : Option (Grid 12) := box30328_28_gram179_run0Rows.map Grid.ofRows
private theorem box30328_28_gram179_run0_eq : (box30328_28_gram171_right.bind (run row30328Orientation.signs 18 0x705353705320321053b731b7b3a5b1a571a5a175a3b7a1b7b3a571a5a3b7a1b7b3a5ba75)) = box30328_28_gram179_run0 := by decide +kernel

private theorem box30328_28_gram179_run : box30328_28_gram171_right.bind (run row30328Orientation.signs 18 0x705353705320321053b731b7b3a5b1a571a5a175a3b7a1b7b3a571a5a3b7a1b7b3a5ba75) = box30328_28_gram179_run0 :=
  box30328_28_gram179_run0_eq

def box30328_28_gram179 : Tree 12 := .close 18 0x705353705320321053b731b7b3a5b1a571a5a175a3b7a1b7b3a571a5a3b7a1b7b3a5ba75
private theorem box30328_28_gram179_checked : box30328_28_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram171_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram179_run (by decide +kernel)

def box30328_28_gram171 : Tree 12 := .split 6 0x5320312053a7a37232707120 5 7 (-148820689048518) box30328_28_gram172 box30328_28_gram179
private theorem box30328_28_gram171_checked : box30328_28_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram170_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram171_run box30328_28_gram171_left_eq box30328_28_gram171_right_eq box30328_28_gram172_checked box30328_28_gram179_checked

private def box30328_28_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram170_right.bind (run row30328Orientation.signs 19 0xa0728650532080536072a132327053207120312053a76572a37272a6a0738073a67232707230))).map Grid.toRows)
private def box30328_28_gram180_run0 : Option (Grid 12) := box30328_28_gram180_run0Rows.map Grid.ofRows
private theorem box30328_28_gram180_run0_eq : (box30328_28_gram170_right.bind (run row30328Orientation.signs 19 0xa0728650532080536072a132327053207120312053a76572a37272a6a0738073a67232707230)) = box30328_28_gram180_run0 := by decide +kernel

private theorem box30328_28_gram180_run : box30328_28_gram170_right.bind (run row30328Orientation.signs 19 0xa0728650532080536072a132327053207120312053a76572a37272a6a0738073a67232707230) = box30328_28_gram180_run0 :=
  box30328_28_gram180_run0_eq

private def box30328_28_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram180_run0 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram180_left : Option (Grid 12) := box30328_28_gram180_leftRows.map Grid.ofRows
private theorem box30328_28_gram180_left_eq : splitChild? row30328Orientation.signs box30328_28_gram180_run0 0 0 5 7 (-148820689048518) false = box30328_28_gram180_left := by decide +kernel

private def box30328_28_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram180_run0 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram180_right : Option (Grid 12) := box30328_28_gram180_rightRows.map Grid.ofRows
private theorem box30328_28_gram180_right_eq : splitChild? row30328Orientation.signs box30328_28_gram180_run0 0 0 5 7 (-148820689048518) true = box30328_28_gram180_right := by decide +kernel

private def box30328_28_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram180_left.bind (run row30328Orientation.signs 22 0x706360727260762063b8607386b08650652063b8b0736073865380536372b05263b853b7b2a7b2a6b3a5ba75))).map Grid.toRows)
private def box30328_28_gram181_run0 : Option (Grid 12) := box30328_28_gram181_run0Rows.map Grid.ofRows
private theorem box30328_28_gram181_run0_eq : (box30328_28_gram180_left.bind (run row30328Orientation.signs 22 0x706360727260762063b8607386b08650652063b8b0736073865380536372b05263b853b7b2a7b2a6b3a5ba75)) = box30328_28_gram181_run0 := by decide +kernel

private theorem box30328_28_gram181_run : box30328_28_gram180_left.bind (run row30328Orientation.signs 22 0x706360727260762063b8607386b08650652063b8b0736073865380536372b05263b853b7b2a7b2a6b3a5ba75) = box30328_28_gram181_run0 :=
  box30328_28_gram181_run0_eq

def box30328_28_gram181 : Tree 12 := .close 22 0x706360727260762063b8607386b08650652063b8b0736073865380536372b05263b853b7b2a7b2a6b3a5ba75
private theorem box30328_28_gram181_checked : box30328_28_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram180_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram181_run (by decide +kernel)

private def box30328_28_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram180_right.bind (run row30328Orientation.signs 23 0x5086857686758765657360738753765380537053653263a032505320321063b8a3b753b731b7b3a7b3a571a5ba75))).map Grid.toRows)
private def box30328_28_gram182_run0 : Option (Grid 12) := box30328_28_gram182_run0Rows.map Grid.ofRows
private theorem box30328_28_gram182_run0_eq : (box30328_28_gram180_right.bind (run row30328Orientation.signs 23 0x5086857686758765657360738753765380537053653263a032505320321063b8a3b753b731b7b3a7b3a571a5ba75)) = box30328_28_gram182_run0 := by decide +kernel

private theorem box30328_28_gram182_run : box30328_28_gram180_right.bind (run row30328Orientation.signs 23 0x5086857686758765657360738753765380537053653263a032505320321063b8a3b753b731b7b3a7b3a571a5ba75) = box30328_28_gram182_run0 :=
  box30328_28_gram182_run0_eq

def box30328_28_gram182 : Tree 12 := .close 23 0x5086857686758765657360738753765380537053653263a032505320321063b8a3b753b731b7b3a7b3a571a5ba75
private theorem box30328_28_gram182_checked : box30328_28_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram180_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram182_run (by decide +kernel)

def box30328_28_gram180 : Tree 12 := .split 19 0xa0728650532080536072a132327053207120312053a76572a37272a6a0738073a67232707230 5 7 (-148820689048518) box30328_28_gram181 box30328_28_gram182
private theorem box30328_28_gram180_checked : box30328_28_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram170_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram180_run box30328_28_gram180_left_eq box30328_28_gram180_right_eq box30328_28_gram181_checked box30328_28_gram182_checked

def box30328_28_gram170 : Tree 12 := .split 1 0x2150 0 7 (141507325715165) box30328_28_gram171 box30328_28_gram180
private theorem box30328_28_gram170_checked : box30328_28_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram169_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram170_run box30328_28_gram170_left_eq box30328_28_gram170_right_eq box30328_28_gram171_checked box30328_28_gram180_checked

private def box30328_28_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram169_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_28_gram183_run0 : Option (Grid 12) := box30328_28_gram183_run0Rows.map Grid.ofRows
private theorem box30328_28_gram183_run0_eq : (box30328_28_gram169_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_28_gram183_run0 := by decide +kernel

private theorem box30328_28_gram183_run : box30328_28_gram169_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_28_gram183_run0 :=
  box30328_28_gram183_run0_eq

private def box30328_28_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram183_run0 0 0 0 7 (141507325715165) false).map Grid.toRows)
private def box30328_28_gram183_left : Option (Grid 12) := box30328_28_gram183_leftRows.map Grid.ofRows
private theorem box30328_28_gram183_left_eq : splitChild? row30328Orientation.signs box30328_28_gram183_run0 0 0 0 7 (141507325715165) false = box30328_28_gram183_left := by decide +kernel

private def box30328_28_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram183_run0 0 0 0 7 (141507325715165) true).map Grid.toRows)
private def box30328_28_gram183_right : Option (Grid 12) := box30328_28_gram183_rightRows.map Grid.ofRows
private theorem box30328_28_gram183_right_eq : splitChild? row30328Orientation.signs box30328_28_gram183_run0 0 0 0 7 (141507325715165) true = box30328_28_gram183_right := by decide +kernel

private def box30328_28_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram183_left.bind (run row30328Orientation.signs 3 0xa37232707120))).map Grid.toRows)
private def box30328_28_gram184_run0 : Option (Grid 12) := box30328_28_gram184_run0Rows.map Grid.ofRows
private theorem box30328_28_gram184_run0_eq : (box30328_28_gram183_left.bind (run row30328Orientation.signs 3 0xa37232707120)) = box30328_28_gram184_run0 := by decide +kernel

private theorem box30328_28_gram184_run : box30328_28_gram183_left.bind (run row30328Orientation.signs 3 0xa37232707120) = box30328_28_gram184_run0 :=
  box30328_28_gram184_run0_eq

private def box30328_28_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram184_run0 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram184_left : Option (Grid 12) := box30328_28_gram184_leftRows.map Grid.ofRows
private theorem box30328_28_gram184_left_eq : splitChild? row30328Orientation.signs box30328_28_gram184_run0 0 0 5 7 (-148820689048518) false = box30328_28_gram184_left := by decide +kernel

private def box30328_28_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram184_run0 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram184_right : Option (Grid 12) := box30328_28_gram184_rightRows.map Grid.ofRows
private theorem box30328_28_gram184_right_eq : splitChild? row30328Orientation.signs box30328_28_gram184_run0 0 0 5 7 (-148820689048518) true = box30328_28_gram184_right := by decide +kernel

private def box30328_28_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram184_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram185_run0 : Option (Grid 12) := box30328_28_gram185_run0Rows.map Grid.ofRows
private theorem box30328_28_gram185_run0_eq : (box30328_28_gram184_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_28_gram185_run0 := by decide +kernel

private theorem box30328_28_gram185_run : box30328_28_gram184_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_28_gram185_run0 :=
  box30328_28_gram185_run0_eq

private def box30328_28_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram185_run0 0 0 0 5 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram185_left : Option (Grid 12) := box30328_28_gram185_leftRows.map Grid.ofRows
private theorem box30328_28_gram185_left_eq : splitChild? row30328Orientation.signs box30328_28_gram185_run0 0 0 0 5 (107688636678228) false = box30328_28_gram185_left := by decide +kernel

private def box30328_28_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram185_run0 0 0 0 5 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram185_right : Option (Grid 12) := box30328_28_gram185_rightRows.map Grid.ofRows
private theorem box30328_28_gram185_right_eq : splitChild? row30328Orientation.signs box30328_28_gram185_run0 0 0 0 5 (107688636678228) true = box30328_28_gram185_right := by decide +kernel

private def box30328_28_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram185_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_28_gram186_run0 : Option (Grid 12) := box30328_28_gram186_run0Rows.map Grid.ofRows
private theorem box30328_28_gram186_run0_eq : (box30328_28_gram185_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_28_gram186_run0 := by decide +kernel

private theorem box30328_28_gram186_run : box30328_28_gram185_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_28_gram186_run0 :=
  box30328_28_gram186_run0_eq

private def box30328_28_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram186_run0 0 0 0 7 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram186_left : Option (Grid 12) := box30328_28_gram186_leftRows.map Grid.ofRows
private theorem box30328_28_gram186_left_eq : splitChild? row30328Orientation.signs box30328_28_gram186_run0 0 0 0 7 (130234429369519) false = box30328_28_gram186_left := by decide +kernel

private def box30328_28_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram186_run0 0 0 0 7 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram186_right : Option (Grid 12) := box30328_28_gram186_rightRows.map Grid.ofRows
private theorem box30328_28_gram186_right_eq : splitChild? row30328Orientation.signs box30328_28_gram186_run0 0 0 0 7 (130234429369519) true = box30328_28_gram186_right := by decide +kernel

private def box30328_28_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram186_left.bind (run row30328Orientation.signs 16 0x70b5b075b073b3a2b052b271a270327072507210b1a571a5a175725171507120))).map Grid.toRows)
private def box30328_28_gram187_run0 : Option (Grid 12) := box30328_28_gram187_run0Rows.map Grid.ofRows
private theorem box30328_28_gram187_run0_eq : (box30328_28_gram186_left.bind (run row30328Orientation.signs 16 0x70b5b075b073b3a2b052b271a270327072507210b1a571a5a175725171507120)) = box30328_28_gram187_run0 := by decide +kernel

private theorem box30328_28_gram187_run : box30328_28_gram186_left.bind (run row30328Orientation.signs 16 0x70b5b075b073b3a2b052b271a270327072507210b1a571a5a175725171507120) = box30328_28_gram187_run0 :=
  box30328_28_gram187_run0_eq

def box30328_28_gram187 : Tree 12 := .close 16 0x70b5b075b073b3a2b052b271a270327072507210b1a571a5a175725171507120
private theorem box30328_28_gram187_checked : box30328_28_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram186_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram187_run (by decide +kernel)

private def box30328_28_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram186_right.bind (run row30328Orientation.signs 32 0x7632321063b8b37586536372315053203120321063b853b731b7b3a5b1a571a5a175a372a17272a086505320712053a7a07380736572a372a0726072327072507230))).map Grid.toRows)
private def box30328_28_gram188_run0 : Option (Grid 12) := box30328_28_gram188_run0Rows.map Grid.ofRows
private theorem box30328_28_gram188_run0_eq : (box30328_28_gram186_right.bind (run row30328Orientation.signs 32 0x7632321063b8b37586536372315053203120321063b853b731b7b3a5b1a571a5a175a372a17272a086505320712053a7a07380736572a372a0726072327072507230)) = box30328_28_gram188_run0 := by decide +kernel

private def box30328_28_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram188_run0.bind (run row30328Orientation.signs 1 0x7632))).map Grid.toRows)
private def box30328_28_gram188_run32 : Option (Grid 12) := box30328_28_gram188_run32Rows.map Grid.ofRows
private theorem box30328_28_gram188_run32_eq : (box30328_28_gram188_run0.bind (run row30328Orientation.signs 1 0x7632)) = box30328_28_gram188_run32 := by decide +kernel

private theorem box30328_28_gram188_run : box30328_28_gram186_right.bind (run row30328Orientation.signs 33 0x7632321063b8b37586536372315053203120321063b853b731b7b3a5b1a571a5a175a372a17272a086505320712053a7a07380736572a372a0726072327072507230) = box30328_28_gram188_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x7632321063b8b37586536372315053203120321063b853b731b7b3a5b1a571a5a175a372a17272a086505320712053a7a07380736572a372a0726072327072507230 box30328_28_gram188_run0_eq (box30328_28_gram188_run32_eq)

def box30328_28_gram188 : Tree 12 := .close 33 0x7632321063b8b37586536372315053203120321063b853b731b7b3a5b1a571a5a175a372a17272a086505320712053a7a07380736572a372a0726072327072507230
private theorem box30328_28_gram188_checked : box30328_28_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram186_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram188_run (by decide +kernel)

def box30328_28_gram186 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (130234429369519) box30328_28_gram187 box30328_28_gram188
private theorem box30328_28_gram186_checked : box30328_28_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram185_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram186_run box30328_28_gram186_left_eq box30328_28_gram186_right_eq box30328_28_gram187_checked box30328_28_gram188_checked

private def box30328_28_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram185_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_28_gram189_run0 : Option (Grid 12) := box30328_28_gram189_run0Rows.map Grid.ofRows
private theorem box30328_28_gram189_run0_eq : (box30328_28_gram185_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_28_gram189_run0 := by decide +kernel

private theorem box30328_28_gram189_run : box30328_28_gram185_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_28_gram189_run0 :=
  box30328_28_gram189_run0_eq

private def box30328_28_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram189_run0 0 0 0 7 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram189_left : Option (Grid 12) := box30328_28_gram189_leftRows.map Grid.ofRows
private theorem box30328_28_gram189_left_eq : splitChild? row30328Orientation.signs box30328_28_gram189_run0 0 0 0 7 (130234429369519) false = box30328_28_gram189_left := by decide +kernel

private def box30328_28_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram189_run0 0 0 0 7 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram189_right : Option (Grid 12) := box30328_28_gram189_rightRows.map Grid.ofRows
private theorem box30328_28_gram189_right_eq : splitChild? row30328Orientation.signs box30328_28_gram189_run0 0 0 0 7 (130234429369519) true = box30328_28_gram189_right := by decide +kernel

private def box30328_28_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram189_left.bind (run row30328Orientation.signs 32 0x827676b572b58765b265658387538253637286b065b086505320b2103210b073805365b0315053b731b7b3a5b073a372b3a082305320321053a7b0736572a3723172a0726072b052b27132707210b3a771a5a1b77120))).map Grid.toRows)
private def box30328_28_gram190_run0 : Option (Grid 12) := box30328_28_gram190_run0Rows.map Grid.ofRows
private theorem box30328_28_gram190_run0_eq : (box30328_28_gram189_left.bind (run row30328Orientation.signs 32 0x827676b572b58765b265658387538253637286b065b086505320b2103210b073805365b0315053b731b7b3a5b073a372b3a082305320321053a7b0736572a3723172a0726072b052b27132707210b3a771a5a1b77120)) = box30328_28_gram190_run0 := by decide +kernel

private def box30328_28_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram190_run0.bind (run row30328Orientation.signs 11 0x827676b572b58765b265658387538253637286b065b0))).map Grid.toRows)
private def box30328_28_gram190_run32 : Option (Grid 12) := box30328_28_gram190_run32Rows.map Grid.ofRows
private theorem box30328_28_gram190_run32_eq : (box30328_28_gram190_run0.bind (run row30328Orientation.signs 11 0x827676b572b58765b265658387538253637286b065b0)) = box30328_28_gram190_run32 := by decide +kernel

private theorem box30328_28_gram190_run : box30328_28_gram189_left.bind (run row30328Orientation.signs 43 0x827676b572b58765b265658387538253637286b065b086505320b2103210b073805365b0315053b731b7b3a5b073a372b3a082305320321053a7b0736572a3723172a0726072b052b27132707210b3a771a5a1b77120) = box30328_28_gram190_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x827676b572b58765b265658387538253637286b065b086505320b2103210b073805365b0315053b731b7b3a5b073a372b3a082305320321053a7b0736572a3723172a0726072b052b27132707210b3a771a5a1b77120 box30328_28_gram190_run0_eq (box30328_28_gram190_run32_eq)

def box30328_28_gram190 : Tree 12 := .close 43 0x827676b572b58765b265658387538253637286b065b086505320b2103210b073805365b0315053b731b7b3a5b073a372b3a082305320321053a7b0736572a3723172a0726072b052b27132707210b3a771a5a1b77120
private theorem box30328_28_gram190_checked : box30328_28_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram189_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram190_run (by decide +kernel)

private def box30328_28_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram189_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637231505320321063b853b731b7b3a08650b1a571a5a175b073b3a26572a372a172a0726072b05272a07120b2a7a0738073a072327072507230))).map Grid.toRows)
private def box30328_28_gram191_run0 : Option (Grid 12) := box30328_28_gram191_run0Rows.map Grid.ofRows
private theorem box30328_28_gram191_run0_eq : (box30328_28_gram189_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637231505320321063b853b731b7b3a08650b1a571a5a175b073b3a26572a372a172a0726072b05272a07120b2a7a0738073a072327072507230)) = box30328_28_gram191_run0 := by decide +kernel

private def box30328_28_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram191_run0.bind (run row30328Orientation.signs 1 0x7632))).map Grid.toRows)
private def box30328_28_gram191_run32 : Option (Grid 12) := box30328_28_gram191_run32Rows.map Grid.ofRows
private theorem box30328_28_gram191_run32_eq : (box30328_28_gram191_run0.bind (run row30328Orientation.signs 1 0x7632)) = box30328_28_gram191_run32 := by decide +kernel

private theorem box30328_28_gram191_run : box30328_28_gram189_right.bind (run row30328Orientation.signs 33 0x7632321063b88653637231505320321063b853b731b7b3a08650b1a571a5a175b073b3a26572a372a172a0726072b05272a07120b2a7a0738073a072327072507230) = box30328_28_gram191_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x7632321063b88653637231505320321063b853b731b7b3a08650b1a571a5a175b073b3a26572a372a172a0726072b05272a07120b2a7a0738073a072327072507230 box30328_28_gram191_run0_eq (box30328_28_gram191_run32_eq)

def box30328_28_gram191 : Tree 12 := .close 33 0x7632321063b88653637231505320321063b853b731b7b3a08650b1a571a5a175b073b3a26572a372a172a0726072b05272a07120b2a7a0738073a072327072507230
private theorem box30328_28_gram191_checked : box30328_28_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram189_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram191_run (by decide +kernel)

def box30328_28_gram189 : Tree 12 := .split 1 0x2150 0 7 (130234429369519) box30328_28_gram190 box30328_28_gram191
private theorem box30328_28_gram189_checked : box30328_28_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram185_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram189_run box30328_28_gram189_left_eq box30328_28_gram189_right_eq box30328_28_gram190_checked box30328_28_gram191_checked

def box30328_28_gram185 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (107688636678228) box30328_28_gram186 box30328_28_gram189
private theorem box30328_28_gram185_checked : box30328_28_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram184_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram185_run box30328_28_gram185_left_eq box30328_28_gram185_right_eq box30328_28_gram186_checked box30328_28_gram189_checked

private def box30328_28_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram184_right.bind (run row30328Orientation.signs 7 0x71a58073a1b7b3a753a787b5ba75))).map Grid.toRows)
private def box30328_28_gram192_run0 : Option (Grid 12) := box30328_28_gram192_run0Rows.map Grid.ofRows
private theorem box30328_28_gram192_run0_eq : (box30328_28_gram184_right.bind (run row30328Orientation.signs 7 0x71a58073a1b7b3a753a787b5ba75)) = box30328_28_gram192_run0 := by decide +kernel

private theorem box30328_28_gram192_run : box30328_28_gram184_right.bind (run row30328Orientation.signs 7 0x71a58073a1b7b3a753a787b5ba75) = box30328_28_gram192_run0 :=
  box30328_28_gram192_run0_eq

private def box30328_28_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram192_run0 0 0 0 5 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram192_left : Option (Grid 12) := box30328_28_gram192_leftRows.map Grid.ofRows
private theorem box30328_28_gram192_left_eq : splitChild? row30328Orientation.signs box30328_28_gram192_run0 0 0 0 5 (107688636678228) false = box30328_28_gram192_left := by decide +kernel

private def box30328_28_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram192_run0 0 0 0 5 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram192_right : Option (Grid 12) := box30328_28_gram192_rightRows.map Grid.ofRows
private theorem box30328_28_gram192_right_eq : splitChild? row30328Orientation.signs box30328_28_gram192_run0 0 0 0 5 (107688636678228) true = box30328_28_gram192_right := by decide +kernel

private def box30328_28_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram192_left.bind (run row30328Orientation.signs 23 0x30a5a375a075a0735073a053705353705320321053b731b7b3a5a37232707210b1a571a5a175a1b7712021505320))).map Grid.toRows)
private def box30328_28_gram193_run0 : Option (Grid 12) := box30328_28_gram193_run0Rows.map Grid.ofRows
private theorem box30328_28_gram193_run0_eq : (box30328_28_gram192_left.bind (run row30328Orientation.signs 23 0x30a5a375a075a0735073a053705353705320321053b731b7b3a5a37232707210b1a571a5a175a1b7712021505320)) = box30328_28_gram193_run0 := by decide +kernel

private theorem box30328_28_gram193_run : box30328_28_gram192_left.bind (run row30328Orientation.signs 23 0x30a5a375a075a0735073a053705353705320321053b731b7b3a5a37232707210b1a571a5a175a1b7712021505320) = box30328_28_gram193_run0 :=
  box30328_28_gram193_run0_eq

def box30328_28_gram193 : Tree 12 := .close 23 0x30a5a375a075a0735073a053705353705320321053b731b7b3a5a37232707210b1a571a5a175a1b7712021505320
private theorem box30328_28_gram193_checked : box30328_28_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram192_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram193_run (by decide +kernel)

private def box30328_28_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram192_right.bind (run row30328Orientation.signs 32 0x50b7b08780b660b5b0756583b07350738753865370536372b352537086505320b210321053b731b7b3a5b073805353203210a3b753b731b7b3a5a3725320321031b7b3a5a3725320321031723210317232103172321065723172607232707210b1a571a5a175a1b771202150))).map Grid.toRows)
private def box30328_28_gram194_run0 : Option (Grid 12) := box30328_28_gram194_run0Rows.map Grid.ofRows
private theorem box30328_28_gram194_run0_eq : (box30328_28_gram192_right.bind (run row30328Orientation.signs 32 0x50b7b08780b660b5b0756583b07350738753865370536372b352537086505320b210321053b731b7b3a5b073805353203210a3b753b731b7b3a5a3725320321031b7b3a5a3725320321031723210317232103172321065723172607232707210b1a571a5a175a1b771202150)) = box30328_28_gram194_run0 := by decide +kernel

private def box30328_28_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram194_run0.bind (run row30328Orientation.signs 22 0x50b7b08780b660b5b0756583b07350738753865370536372b352537086505320b210321053b731b7b3a5b073))).map Grid.toRows)
private def box30328_28_gram194_run32 : Option (Grid 12) := box30328_28_gram194_run32Rows.map Grid.ofRows
private theorem box30328_28_gram194_run32_eq : (box30328_28_gram194_run0.bind (run row30328Orientation.signs 22 0x50b7b08780b660b5b0756583b07350738753865370536372b352537086505320b210321053b731b7b3a5b073)) = box30328_28_gram194_run32 := by decide +kernel

private theorem box30328_28_gram194_run : box30328_28_gram192_right.bind (run row30328Orientation.signs 54 0x50b7b08780b660b5b0756583b07350738753865370536372b352537086505320b210321053b731b7b3a5b073805353203210a3b753b731b7b3a5a3725320321031b7b3a5a3725320321031723210317232103172321065723172607232707210b1a571a5a175a1b771202150) = box30328_28_gram194_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x50b7b08780b660b5b0756583b07350738753865370536372b352537086505320b210321053b731b7b3a5b073805353203210a3b753b731b7b3a5a3725320321031b7b3a5a3725320321031723210317232103172321065723172607232707210b1a571a5a175a1b771202150 box30328_28_gram194_run0_eq (box30328_28_gram194_run32_eq)

def box30328_28_gram194 : Tree 12 := .close 54 0x50b7b08780b660b5b0756583b07350738753865370536372b352537086505320b210321053b731b7b3a5b073805353203210a3b753b731b7b3a5a3725320321031b7b3a5a3725320321031723210317232103172321065723172607232707210b1a571a5a175a1b771202150
private theorem box30328_28_gram194_checked : box30328_28_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram192_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram194_run (by decide +kernel)

def box30328_28_gram192 : Tree 12 := .split 7 0x71a58073a1b7b3a753a787b5ba75 0 5 (107688636678228) box30328_28_gram193 box30328_28_gram194
private theorem box30328_28_gram192_checked : box30328_28_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram184_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram192_run box30328_28_gram192_left_eq box30328_28_gram192_right_eq box30328_28_gram193_checked box30328_28_gram194_checked

def box30328_28_gram184 : Tree 12 := .split 3 0xa37232707120 5 7 (-148820689048518) box30328_28_gram185 box30328_28_gram192
private theorem box30328_28_gram184_checked : box30328_28_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram183_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram184_run box30328_28_gram184_left_eq box30328_28_gram184_right_eq box30328_28_gram185_checked box30328_28_gram192_checked

private def box30328_28_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram183_right.bind (run row30328Orientation.signs 19 0x532053a7a3726372a0723270712072a6a672607272a6a672657272a660a2a0738073a6727230))).map Grid.toRows)
private def box30328_28_gram195_run0 : Option (Grid 12) := box30328_28_gram195_run0Rows.map Grid.ofRows
private theorem box30328_28_gram195_run0_eq : (box30328_28_gram183_right.bind (run row30328Orientation.signs 19 0x532053a7a3726372a0723270712072a6a672607272a6a672657272a660a2a0738073a6727230)) = box30328_28_gram195_run0 := by decide +kernel

private theorem box30328_28_gram195_run : box30328_28_gram183_right.bind (run row30328Orientation.signs 19 0x532053a7a3726372a0723270712072a6a672607272a6a672657272a660a2a0738073a6727230) = box30328_28_gram195_run0 :=
  box30328_28_gram195_run0_eq

private def box30328_28_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram195_run0 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram195_left : Option (Grid 12) := box30328_28_gram195_leftRows.map Grid.ofRows
private theorem box30328_28_gram195_left_eq : splitChild? row30328Orientation.signs box30328_28_gram195_run0 0 0 5 7 (-148820689048518) false = box30328_28_gram195_left := by decide +kernel

private def box30328_28_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram195_run0 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram195_right : Option (Grid 12) := box30328_28_gram195_rightRows.map Grid.ofRows
private theorem box30328_28_gram195_right_eq : splitChild? row30328Orientation.signs box30328_28_gram195_run0 0 0 5 7 (-148820689048518) true = box30328_28_gram195_right := by decide +kernel

private def box30328_28_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram195_left.bind (run row30328Orientation.signs 32 0x5320321053b7b3763276317663726172615232707260716076306520612063b8607386b0b3a08650652063b880b6607386538053b052b21063b853b7b073b3a063708650b073b3a2b0526052b2a7b2a6ba756572))).map Grid.toRows)
private def box30328_28_gram196_run0 : Option (Grid 12) := box30328_28_gram196_run0Rows.map Grid.ofRows
private theorem box30328_28_gram196_run0_eq : (box30328_28_gram195_left.bind (run row30328Orientation.signs 32 0x5320321053b7b3763276317663726172615232707260716076306520612063b8607386b0b3a08650652063b880b6607386538053b052b21063b853b7b073b3a063708650b073b3a2b0526052b2a7b2a6ba756572)) = box30328_28_gram196_run0 := by decide +kernel

private def box30328_28_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram196_run0.bind (run row30328Orientation.signs 10 0x5320321053b7b376327631766372617261523270))).map Grid.toRows)
private def box30328_28_gram196_run32 : Option (Grid 12) := box30328_28_gram196_run32Rows.map Grid.ofRows
private theorem box30328_28_gram196_run32_eq : (box30328_28_gram196_run0.bind (run row30328Orientation.signs 10 0x5320321053b7b376327631766372617261523270)) = box30328_28_gram196_run32 := by decide +kernel

private theorem box30328_28_gram196_run : box30328_28_gram195_left.bind (run row30328Orientation.signs 42 0x5320321053b7b3763276317663726172615232707260716076306520612063b8607386b0b3a08650652063b880b6607386538053b052b21063b853b7b073b3a063708650b073b3a2b0526052b2a7b2a6ba756572) = box30328_28_gram196_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x5320321053b7b3763276317663726172615232707260716076306520612063b8607386b0b3a08650652063b880b6607386538053b052b21063b853b7b073b3a063708650b073b3a2b0526052b2a7b2a6ba756572 box30328_28_gram196_run0_eq (box30328_28_gram196_run32_eq)

def box30328_28_gram196 : Tree 12 := .close 42 0x5320321053b7b3763276317663726172615232707260716076306520612063b8607386b0b3a08650652063b880b6607386538053b052b21063b853b7b073b3a063708650b073b3a2b0526052b2a7b2a6ba756572
private theorem box30328_28_gram196_checked : box30328_28_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram195_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram196_run (by decide +kernel)

private def box30328_28_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram195_right.bind (run row30328Orientation.signs 26 0x5320321053b73276b3a5726331527632321063b8a3b753b7b3a58653315263a063b8a3b753b7b3a58650a3b765a7b3a7b3a5ba75))).map Grid.toRows)
private def box30328_28_gram197_run0 : Option (Grid 12) := box30328_28_gram197_run0Rows.map Grid.ofRows
private theorem box30328_28_gram197_run0_eq : (box30328_28_gram195_right.bind (run row30328Orientation.signs 26 0x5320321053b73276b3a5726331527632321063b8a3b753b7b3a58653315263a063b8a3b753b7b3a58650a3b765a7b3a7b3a5ba75)) = box30328_28_gram197_run0 := by decide +kernel

private theorem box30328_28_gram197_run : box30328_28_gram195_right.bind (run row30328Orientation.signs 26 0x5320321053b73276b3a5726331527632321063b8a3b753b7b3a58653315263a063b8a3b753b7b3a58650a3b765a7b3a7b3a5ba75) = box30328_28_gram197_run0 :=
  box30328_28_gram197_run0_eq

def box30328_28_gram197 : Tree 12 := .close 26 0x5320321053b73276b3a5726331527632321063b8a3b753b7b3a58653315263a063b8a3b753b7b3a58650a3b765a7b3a7b3a5ba75
private theorem box30328_28_gram197_checked : box30328_28_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram195_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram197_run (by decide +kernel)

def box30328_28_gram195 : Tree 12 := .split 19 0x532053a7a3726372a0723270712072a6a672607272a6a672657272a660a2a0738073a6727230 5 7 (-148820689048518) box30328_28_gram196 box30328_28_gram197
private theorem box30328_28_gram195_checked : box30328_28_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram183_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram195_run box30328_28_gram195_left_eq box30328_28_gram195_right_eq box30328_28_gram196_checked box30328_28_gram197_checked

def box30328_28_gram183 : Tree 12 := .split 2 0x31202150 0 7 (141507325715165) box30328_28_gram184 box30328_28_gram195
private theorem box30328_28_gram183_checked : box30328_28_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram169_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram183_run box30328_28_gram183_left_eq box30328_28_gram183_right_eq box30328_28_gram184_checked box30328_28_gram195_checked

def box30328_28_gram169 : Tree 12 := .split 1 0x65a7 0 5 (96415740332583) box30328_28_gram170 box30328_28_gram183
theorem box30328_28_gram169_checked : box30328_28_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram145_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram169_run box30328_28_gram169_left_eq box30328_28_gram169_right_eq box30328_28_gram170_checked box30328_28_gram183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
