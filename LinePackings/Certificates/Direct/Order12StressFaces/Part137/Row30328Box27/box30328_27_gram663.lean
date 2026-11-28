module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_27_gram663_run : box30328_27_gram641_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram641_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram641_right

private def box30328_27_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram641_right 0 0 0 7 (141186272924059) false).map Grid.toRows)
private def box30328_27_gram663_left : Option (Grid 12) := box30328_27_gram663_leftRows.map Grid.ofRows
private theorem box30328_27_gram663_left_eq : splitChild? row30328Orientation.signs box30328_27_gram641_right 0 0 0 7 (141186272924059) false = box30328_27_gram663_left := by decide +kernel

private def box30328_27_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram641_right 0 0 0 7 (141186272924059) true).map Grid.toRows)
private def box30328_27_gram663_right : Option (Grid 12) := box30328_27_gram663_rightRows.map Grid.ofRows
private theorem box30328_27_gram663_right_eq : splitChild? row30328Orientation.signs box30328_27_gram641_right 0 0 0 7 (141186272924059) true = box30328_27_gram663_right := by decide +kernel

private def box30328_27_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram663_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_27_gram664_run0 : Option (Grid 12) := box30328_27_gram664_run0Rows.map Grid.ofRows
private theorem box30328_27_gram664_run0_eq : (box30328_27_gram663_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_27_gram664_run0 := by decide +kernel

private theorem box30328_27_gram664_run : box30328_27_gram663_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_27_gram664_run0 :=
  box30328_27_gram664_run0_eq

private def box30328_27_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram664_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram664_left : Option (Grid 12) := box30328_27_gram664_leftRows.map Grid.ofRows
private theorem box30328_27_gram664_left_eq : splitChild? row30328Orientation.signs box30328_27_gram664_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram664_left := by decide +kernel

private def box30328_27_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram664_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram664_right : Option (Grid 12) := box30328_27_gram664_rightRows.map Grid.ofRows
private theorem box30328_27_gram664_right_eq : splitChild? row30328Orientation.signs box30328_27_gram664_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram664_right := by decide +kernel

private def box30328_27_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram664_left.bind (run row30328Orientation.signs 12 0xb2a0a0b5b052b2a0a0b56572b052b2a0a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_27_gram665_run0 : Option (Grid 12) := box30328_27_gram665_run0Rows.map Grid.ofRows
private theorem box30328_27_gram665_run0_eq : (box30328_27_gram664_left.bind (run row30328Orientation.signs 12 0xb2a0a0b5b052b2a0a0b56572b052b2a0a0b5b0a5ba75b075)) = box30328_27_gram665_run0 := by decide +kernel

private theorem box30328_27_gram665_run : box30328_27_gram664_left.bind (run row30328Orientation.signs 12 0xb2a0a0b5b052b2a0a0b56572b052b2a0a0b5b0a5ba75b075) = box30328_27_gram665_run0 :=
  box30328_27_gram665_run0_eq

private def box30328_27_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram665_run0 0 0 0 5 (152481891742644) false).map Grid.toRows)
private def box30328_27_gram665_left : Option (Grid 12) := box30328_27_gram665_leftRows.map Grid.ofRows
private theorem box30328_27_gram665_left_eq : splitChild? row30328Orientation.signs box30328_27_gram665_run0 0 0 0 5 (152481891742644) false = box30328_27_gram665_left := by decide +kernel

private def box30328_27_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram665_run0 0 0 0 5 (152481891742644) true).map Grid.toRows)
private def box30328_27_gram665_right : Option (Grid 12) := box30328_27_gram665_rightRows.map Grid.ofRows
private theorem box30328_27_gram665_right_eq : splitChild? row30328Orientation.signs box30328_27_gram665_run0 0 0 0 5 (152481891742644) true = box30328_27_gram665_right := by decide +kernel

private def box30328_27_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram665_left.bind (run row30328Orientation.signs 12 0x605232a0a37232a071a5a372a1b072a03120a0b5b0522150))).map Grid.toRows)
private def box30328_27_gram666_run0 : Option (Grid 12) := box30328_27_gram666_run0Rows.map Grid.ofRows
private theorem box30328_27_gram666_run0_eq : (box30328_27_gram665_left.bind (run row30328Orientation.signs 12 0x605232a0a37232a071a5a372a1b072a03120a0b5b0522150)) = box30328_27_gram666_run0 := by decide +kernel

private theorem box30328_27_gram666_run : box30328_27_gram665_left.bind (run row30328Orientation.signs 12 0x605232a0a37232a071a5a372a1b072a03120a0b5b0522150) = box30328_27_gram666_run0 :=
  box30328_27_gram666_run0_eq

private def box30328_27_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram666_run0 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram666_left : Option (Grid 12) := box30328_27_gram666_leftRows.map Grid.ofRows
private theorem box30328_27_gram666_left_eq : splitChild? row30328Orientation.signs box30328_27_gram666_run0 0 0 0 7 (129890654105473) false = box30328_27_gram666_left := by decide +kernel

private def box30328_27_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram666_run0 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram666_right : Option (Grid 12) := box30328_27_gram666_rightRows.map Grid.ofRows
private theorem box30328_27_gram666_right_eq : splitChild? row30328Orientation.signs box30328_27_gram666_run0 0 0 0 7 (129890654105473) true = box30328_27_gram666_right := by decide +kernel

private def box30328_27_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram666_left.bind (run row30328Orientation.signs 20 0x531063b8317286a0a8b780738753a85332a0531053b7b37063706052b3a0a6726572a372317272a0))).map Grid.toRows)
private def box30328_27_gram667_run0 : Option (Grid 12) := box30328_27_gram667_run0Rows.map Grid.ofRows
private theorem box30328_27_gram667_run0_eq : (box30328_27_gram666_left.bind (run row30328Orientation.signs 20 0x531063b8317286a0a8b780738753a85332a0531053b7b37063706052b3a0a6726572a372317272a0)) = box30328_27_gram667_run0 := by decide +kernel

private theorem box30328_27_gram667_run : box30328_27_gram666_left.bind (run row30328Orientation.signs 20 0x531063b8317286a0a8b780738753a85332a0531053b7b37063706052b3a0a6726572a372317272a0) = box30328_27_gram667_run0 :=
  box30328_27_gram667_run0_eq

private def box30328_27_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram667_run0 0 0 5 7 (-158351945938245) false).map Grid.toRows)
private def box30328_27_gram667_left : Option (Grid 12) := box30328_27_gram667_leftRows.map Grid.ofRows
private theorem box30328_27_gram667_left_eq : splitChild? row30328Orientation.signs box30328_27_gram667_run0 0 0 5 7 (-158351945938245) false = box30328_27_gram667_left := by decide +kernel

private def box30328_27_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram667_run0 0 0 5 7 (-158351945938245) true).map Grid.toRows)
private def box30328_27_gram667_right : Option (Grid 12) := box30328_27_gram667_rightRows.map Grid.ofRows
private theorem box30328_27_gram667_right_eq : splitChild? row30328Orientation.signs box30328_27_gram667_run0 0 0 5 7 (-158351945938245) true = box30328_27_gram667_right := by decide +kernel

private def box30328_27_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram667_left.bind (run row30328Orientation.signs 7 0x6073605263b86583867387535370))).map Grid.toRows)
private def box30328_27_gram668_run0 : Option (Grid 12) := box30328_27_gram668_run0Rows.map Grid.ofRows
private theorem box30328_27_gram668_run0_eq : (box30328_27_gram667_left.bind (run row30328Orientation.signs 7 0x6073605263b86583867387535370)) = box30328_27_gram668_run0 := by decide +kernel

private theorem box30328_27_gram668_run : box30328_27_gram667_left.bind (run row30328Orientation.signs 7 0x6073605263b86583867387535370) = box30328_27_gram668_run0 :=
  box30328_27_gram668_run0_eq

def box30328_27_gram668 : Tree 12 := .close 7 0x6073605263b86583867387535370
private theorem box30328_27_gram668_checked : box30328_27_gram668.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram667_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram668_run (by decide +kernel)

private def box30328_27_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram667_right.bind (run row30328Orientation.signs 13 0x706363b88653653265a032a063b8a3b753b7b3a7a2b5a0b5ba75))).map Grid.toRows)
private def box30328_27_gram669_run0 : Option (Grid 12) := box30328_27_gram669_run0Rows.map Grid.ofRows
private theorem box30328_27_gram669_run0_eq : (box30328_27_gram667_right.bind (run row30328Orientation.signs 13 0x706363b88653653265a032a063b8a3b753b7b3a7a2b5a0b5ba75)) = box30328_27_gram669_run0 := by decide +kernel

private theorem box30328_27_gram669_run : box30328_27_gram667_right.bind (run row30328Orientation.signs 13 0x706363b88653653265a032a063b8a3b753b7b3a7a2b5a0b5ba75) = box30328_27_gram669_run0 :=
  box30328_27_gram669_run0_eq

def box30328_27_gram669 : Tree 12 := .close 13 0x706363b88653653265a032a063b8a3b753b7b3a7a2b5a0b5ba75
private theorem box30328_27_gram669_checked : box30328_27_gram669.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram667_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram669_run (by decide +kernel)

def box30328_27_gram667 : Tree 12 := .split 20 0x531063b8317286a0a8b780738753a85332a0531053b7b37063706052b3a0a6726572a372317272a0 5 7 (-158351945938245) box30328_27_gram668 box30328_27_gram669
private theorem box30328_27_gram667_checked : box30328_27_gram667.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram666_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram667_run box30328_27_gram667_left_eq box30328_27_gram667_right_eq box30328_27_gram668_checked box30328_27_gram669_checked

private def box30328_27_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram666_right.bind (run row30328Orientation.signs 18 0x60b880b68073b052605287b086a0b210a8b7b2a7b0a5a0738073a8538753657253707230))).map Grid.toRows)
private def box30328_27_gram670_run0 : Option (Grid 12) := box30328_27_gram670_run0Rows.map Grid.ofRows
private theorem box30328_27_gram670_run0_eq : (box30328_27_gram666_right.bind (run row30328Orientation.signs 18 0x60b880b68073b052605287b086a0b210a8b7b2a7b0a5a0738073a8538753657253707230)) = box30328_27_gram670_run0 := by decide +kernel

private theorem box30328_27_gram670_run : box30328_27_gram666_right.bind (run row30328Orientation.signs 18 0x60b880b68073b052605287b086a0b210a8b7b2a7b0a5a0738073a8538753657253707230) = box30328_27_gram670_run0 :=
  box30328_27_gram670_run0_eq

def box30328_27_gram670 : Tree 12 := .close 18 0x60b880b68073b052605287b086a0b210a8b7b2a7b0a5a0738073a8538753657253707230
private theorem box30328_27_gram670_checked : box30328_27_gram670.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram666_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram670_run (by decide +kernel)

def box30328_27_gram666 : Tree 12 := .split 12 0x605232a0a37232a071a5a372a1b072a03120a0b5b0522150 0 7 (129890654105473) box30328_27_gram667 box30328_27_gram670
private theorem box30328_27_gram666_checked : box30328_27_gram666.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram665_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram666_run box30328_27_gram666_left_eq box30328_27_gram666_right_eq box30328_27_gram667_checked box30328_27_gram670_checked

private def box30328_27_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram665_right.bind (run row30328Orientation.signs 30 0x80b6b0868073607387b086b086a063b880b68073b052605287b086a065a0b3a0b2a06370a8b7a0b5b0a58073a8538753a6726572a372605253707250))).map Grid.toRows)
private def box30328_27_gram671_run0 : Option (Grid 12) := box30328_27_gram671_run0Rows.map Grid.ofRows
private theorem box30328_27_gram671_run0_eq : (box30328_27_gram665_right.bind (run row30328Orientation.signs 30 0x80b6b0868073607387b086b086a063b880b68073b052605287b086a065a0b3a0b2a06370a8b7a0b5b0a58073a8538753a6726572a372605253707250)) = box30328_27_gram671_run0 := by decide +kernel

private theorem box30328_27_gram671_run : box30328_27_gram665_right.bind (run row30328Orientation.signs 30 0x80b6b0868073607387b086b086a063b880b68073b052605287b086a065a0b3a0b2a06370a8b7a0b5b0a58073a8538753a6726572a372605253707250) = box30328_27_gram671_run0 :=
  box30328_27_gram671_run0_eq

def box30328_27_gram671 : Tree 12 := .close 30 0x80b6b0868073607387b086b086a063b880b68073b052605287b086a065a0b3a0b2a06370a8b7a0b5b0a58073a8538753a6726572a372605253707250
private theorem box30328_27_gram671_checked : box30328_27_gram671.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram665_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram671_run (by decide +kernel)

def box30328_27_gram665 : Tree 12 := .split 12 0xb2a0a0b5b052b2a0a0b56572b052b2a0a0b5b0a5ba75b075 0 5 (152481891742644) box30328_27_gram666 box30328_27_gram671
private theorem box30328_27_gram665_checked : box30328_27_gram665.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram664_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram665_run box30328_27_gram665_left_eq box30328_27_gram665_right_eq box30328_27_gram666_checked box30328_27_gram671_checked

private def box30328_27_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram664_right.bind (run row30328Orientation.signs 6 0x65a7b3a7b2a687b5a0b5ba75))).map Grid.toRows)
private def box30328_27_gram672_run0 : Option (Grid 12) := box30328_27_gram672_run0Rows.map Grid.ofRows
private theorem box30328_27_gram672_run0_eq : (box30328_27_gram664_right.bind (run row30328Orientation.signs 6 0x65a7b3a7b2a687b5a0b5ba75)) = box30328_27_gram672_run0 := by decide +kernel

private theorem box30328_27_gram672_run : box30328_27_gram664_right.bind (run row30328Orientation.signs 6 0x65a7b3a7b2a687b5a0b5ba75) = box30328_27_gram672_run0 :=
  box30328_27_gram672_run0_eq

private def box30328_27_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram672_run0 0 0 0 5 (152481891742644) false).map Grid.toRows)
private def box30328_27_gram672_left : Option (Grid 12) := box30328_27_gram672_leftRows.map Grid.ofRows
private theorem box30328_27_gram672_left_eq : splitChild? row30328Orientation.signs box30328_27_gram672_run0 0 0 0 5 (152481891742644) false = box30328_27_gram672_left := by decide +kernel

private def box30328_27_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram672_run0 0 0 0 5 (152481891742644) true).map Grid.toRows)
private def box30328_27_gram672_right : Option (Grid 12) := box30328_27_gram672_rightRows.map Grid.ofRows
private theorem box30328_27_gram672_right_eq : splitChild? row30328Orientation.signs box30328_27_gram672_run0 0 0 0 5 (152481891742644) true = box30328_27_gram672_right := by decide +kernel

private def box30328_27_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram672_left.bind (run row30328Orientation.signs 10 0xa0b5b0a5b05272a0b2a6a0b5b0a5a672b0522150))).map Grid.toRows)
private def box30328_27_gram673_run0 : Option (Grid 12) := box30328_27_gram673_run0Rows.map Grid.ofRows
private theorem box30328_27_gram673_run0_eq : (box30328_27_gram672_left.bind (run row30328Orientation.signs 10 0xa0b5b0a5b05272a0b2a6a0b5b0a5a672b0522150)) = box30328_27_gram673_run0 := by decide +kernel

private theorem box30328_27_gram673_run : box30328_27_gram672_left.bind (run row30328Orientation.signs 10 0xa0b5b0a5b05272a0b2a6a0b5b0a5a672b0522150) = box30328_27_gram673_run0 :=
  box30328_27_gram673_run0_eq

private def box30328_27_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram673_run0 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram673_left : Option (Grid 12) := box30328_27_gram673_leftRows.map Grid.ofRows
private theorem box30328_27_gram673_left_eq : splitChild? row30328Orientation.signs box30328_27_gram673_run0 0 0 0 7 (129890654105473) false = box30328_27_gram673_left := by decide +kernel

private def box30328_27_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram673_run0 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram673_right : Option (Grid 12) := box30328_27_gram673_rightRows.map Grid.ofRows
private theorem box30328_27_gram673_right_eq : splitChild? row30328Orientation.signs box30328_27_gram673_run0 0 0 0 7 (129890654105473) true = box30328_27_gram673_right := by decide +kernel

private def box30328_27_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram673_left.bind (run row30328Orientation.signs 32 0x76535362653263b86583865365726372653272a0b37063b853b7a2b586738753b310b21063b853b7b3a5b1a58675a175b073a3726372a072b352b052b27172a071305310321053b7a2b5b271b3a031707130b1a571a5a372a172317272a032a0713071a56572a372a1723172a07272a032a071a5a372a172a07272a0327071203120))).map Grid.toRows)
private def box30328_27_gram674_run0 : Option (Grid 12) := box30328_27_gram674_run0Rows.map Grid.ofRows
private theorem box30328_27_gram674_run0_eq : (box30328_27_gram673_left.bind (run row30328Orientation.signs 32 0x76535362653263b86583865365726372653272a0b37063b853b7a2b586738753b310b21063b853b7b3a5b1a58675a175b073a3726372a072b352b052b27172a071305310321053b7a2b5b271b3a031707130b1a571a5a372a172317272a032a0713071a56572a372a1723172a07272a032a071a5a372a172a07272a0327071203120)) = box30328_27_gram674_run0 := by decide +kernel

private def box30328_27_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram674_run0.bind (run row30328Orientation.signs 32 0x76535362653263b86583865365726372653272a0b37063b853b7a2b586738753b310b21063b853b7b3a5b1a58675a175b073a3726372a072b352b052b27172a07130))).map Grid.toRows)
private def box30328_27_gram674_run32 : Option (Grid 12) := box30328_27_gram674_run32Rows.map Grid.ofRows
private theorem box30328_27_gram674_run32_eq : (box30328_27_gram674_run0.bind (run row30328Orientation.signs 32 0x76535362653263b86583865365726372653272a0b37063b853b7a2b586738753b310b21063b853b7b3a5b1a58675a175b073a3726372a072b352b052b27172a07130)) = box30328_27_gram674_run32 := by decide +kernel

private def box30328_27_gram674_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram674_run32.bind (run row30328Orientation.signs 1 0x7653))).map Grid.toRows)
private def box30328_27_gram674_run64 : Option (Grid 12) := box30328_27_gram674_run64Rows.map Grid.ofRows
private theorem box30328_27_gram674_run64_eq : (box30328_27_gram674_run32.bind (run row30328Orientation.signs 1 0x7653)) = box30328_27_gram674_run64 := by decide +kernel

private theorem box30328_27_gram674_run : box30328_27_gram673_left.bind (run row30328Orientation.signs 65 0x76535362653263b86583865365726372653272a0b37063b853b7a2b586738753b310b21063b853b7b3a5b1a58675a175b073a3726372a072b352b052b27172a071305310321053b7a2b5b271b3a031707130b1a571a5a372a172317272a032a0713071a56572a372a1723172a07272a032a071a5a372a172a07272a0327071203120) = box30328_27_gram674_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x76535362653263b86583865365726372653272a0b37063b853b7a2b586738753b310b21063b853b7b3a5b1a58675a175b073a3726372a072b352b052b27172a071305310321053b7a2b5b271b3a031707130b1a571a5a372a172317272a032a0713071a56572a372a1723172a07272a032a071a5a372a172a07272a0327071203120 box30328_27_gram674_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x76535362653263b86583865365726372653272a0b37063b853b7a2b586738753b310b21063b853b7b3a5b1a58675a175b073a3726372a072b352b052b27172a07130 box30328_27_gram674_run32_eq (box30328_27_gram674_run64_eq))

def box30328_27_gram674 : Tree 12 := .close 65 0x76535362653263b86583865365726372653272a0b37063b853b7a2b586738753b310b21063b853b7b3a5b1a58675a175b073a3726372a072b352b052b27172a071305310321053b7a2b5b271b3a031707130b1a571a5a372a172317272a032a0713071a56572a372a1723172a07272a032a071a5a372a172a07272a0327071203120
private theorem box30328_27_gram674_checked : box30328_27_gram674.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram673_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram674_run (by decide +kernel)

private def box30328_27_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram673_right.bind (run row30328Orientation.signs 32 0x817671a576858675876581946583876398726372a1729172617287327632653272a032a08250873082307130531063b853b782b680b697a692a6a2b571a5b275b0738073a672a372a1723172a072b052605287b086a0b3a0b2a072a032a07130a8b7b2a771a5b0a58073a6726572a372a1723172a072b0526052a8b087b0b2a072a0a1207120b2a7a0b5b0a5a07380736572327072303120))).map Grid.toRows)
private def box30328_27_gram675_run0 : Option (Grid 12) := box30328_27_gram675_run0Rows.map Grid.ofRows
private theorem box30328_27_gram675_run0_eq : (box30328_27_gram673_right.bind (run row30328Orientation.signs 32 0x817671a576858675876581946583876398726372a1729172617287327632653272a032a08250873082307130531063b853b782b680b697a692a6a2b571a5b275b0738073a672a372a1723172a072b052605287b086a0b3a0b2a072a032a07130a8b7b2a771a5b0a58073a6726572a372a1723172a072b0526052a8b087b0b2a072a0a1207120b2a7a0b5b0a5a07380736572327072303120)) = box30328_27_gram675_run0 := by decide +kernel

private def box30328_27_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram675_run0.bind (run row30328Orientation.signs 32 0x817671a576858675876581946583876398726372a1729172617287327632653272a032a08250873082307130531063b853b782b680b697a692a6a2b571a5b275b0738073a672a372a1723172a072b052605287b086a0b3a0))).map Grid.toRows)
private def box30328_27_gram675_run32 : Option (Grid 12) := box30328_27_gram675_run32Rows.map Grid.ofRows
private theorem box30328_27_gram675_run32_eq : (box30328_27_gram675_run0.bind (run row30328Orientation.signs 32 0x817671a576858675876581946583876398726372a1729172617287327632653272a032a08250873082307130531063b853b782b680b697a692a6a2b571a5b275b0738073a672a372a1723172a072b052605287b086a0b3a0)) = box30328_27_gram675_run32 := by decide +kernel

private def box30328_27_gram675_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram675_run32.bind (run row30328Orientation.signs 12 0x817671a576858675876581946583876398726372a1729172))).map Grid.toRows)
private def box30328_27_gram675_run64 : Option (Grid 12) := box30328_27_gram675_run64Rows.map Grid.ofRows
private theorem box30328_27_gram675_run64_eq : (box30328_27_gram675_run32.bind (run row30328Orientation.signs 12 0x817671a576858675876581946583876398726372a1729172)) = box30328_27_gram675_run64 := by decide +kernel

private theorem box30328_27_gram675_run : box30328_27_gram673_right.bind (run row30328Orientation.signs 76 0x817671a576858675876581946583876398726372a1729172617287327632653272a032a08250873082307130531063b853b782b680b697a692a6a2b571a5b275b0738073a672a372a1723172a072b052605287b086a0b3a0b2a072a032a07130a8b7b2a771a5b0a58073a6726572a372a1723172a072b0526052a8b087b0b2a072a0a1207120b2a7a0b5b0a5a07380736572327072303120) = box30328_27_gram675_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x817671a576858675876581946583876398726372a1729172617287327632653272a032a08250873082307130531063b853b782b680b697a692a6a2b571a5b275b0738073a672a372a1723172a072b052605287b086a0b3a0b2a072a032a07130a8b7b2a771a5b0a58073a6726572a372a1723172a072b0526052a8b087b0b2a072a0a1207120b2a7a0b5b0a5a07380736572327072303120 box30328_27_gram675_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x817671a576858675876581946583876398726372a1729172617287327632653272a032a08250873082307130531063b853b782b680b697a692a6a2b571a5b275b0738073a672a372a1723172a072b052605287b086a0b3a0 box30328_27_gram675_run32_eq (box30328_27_gram675_run64_eq))

def box30328_27_gram675 : Tree 12 := .close 76 0x817671a576858675876581946583876398726372a1729172617287327632653272a032a08250873082307130531063b853b782b680b697a692a6a2b571a5b275b0738073a672a372a1723172a072b052605287b086a0b3a0b2a072a032a07130a8b7b2a771a5b0a58073a6726572a372a1723172a072b0526052a8b087b0b2a072a0a1207120b2a7a0b5b0a5a07380736572327072303120
private theorem box30328_27_gram675_checked : box30328_27_gram675.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram673_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram675_run (by decide +kernel)

def box30328_27_gram673 : Tree 12 := .split 10 0xa0b5b0a5b05272a0b2a6a0b5b0a5a672b0522150 0 7 (129890654105473) box30328_27_gram674 box30328_27_gram675
private theorem box30328_27_gram673_checked : box30328_27_gram673.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram672_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram673_run box30328_27_gram673_left_eq box30328_27_gram673_right_eq box30328_27_gram674_checked box30328_27_gram675_checked

private def box30328_27_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram672_right.bind (run row30328Orientation.signs 32 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a05310a8b753b782b6a2b5a0b58073a67265723172b052805287b086a0b3a0b2a082a072a0a8b782b671a5b0a58073a853805287b0a1b086a053b782b6a2b5a0b5b1a58073a853a372605287b0a1b086a0b3a0b2a082a032a05310a8b753b7b0a58073a853a6726572a3723172b052605287b0b3a0b2a072a032a07130531053b7a2b5a0b5b1a571a5b0a580736572a3723172b05287b0a1b0b3a0b2a072a032a07130a2b5a0b5b1a571a5b0a58073a3723172b05287b0a1b0b2a072a032a082307130a2b5a0b5b1a571a5b0a58073a3723172b05287b0a1b0b2a072a032a0a2b5a0b571a5b0a58073a372b052a1b0b2a072a032a0a120a0b5b0a5a372b0522150))).map Grid.toRows)
private def box30328_27_gram676_run0 : Option (Grid 12) := box30328_27_gram676_run0Rows.map Grid.ofRows
private theorem box30328_27_gram676_run0_eq : (box30328_27_gram672_right.bind (run row30328Orientation.signs 32 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a05310a8b753b782b6a2b5a0b58073a67265723172b052805287b086a0b3a0b2a082a072a0a8b782b671a5b0a58073a853805287b0a1b086a053b782b6a2b5a0b5b1a58073a853a372605287b0a1b086a0b3a0b2a082a032a05310a8b753b7b0a58073a853a6726572a3723172b052605287b0b3a0b2a072a032a07130531053b7a2b5a0b5b1a571a5b0a580736572a3723172b05287b0a1b0b3a0b2a072a032a07130a2b5a0b5b1a571a5b0a58073a3723172b05287b0a1b0b2a072a032a082307130a2b5a0b5b1a571a5b0a58073a3723172b05287b0a1b0b2a072a032a0a2b5a0b571a5b0a58073a372b052a1b0b2a072a032a0a120a0b5b0a5a372b0522150)) = box30328_27_gram676_run0 := by decide +kernel

private def box30328_27_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram676_run0.bind (run row30328Orientation.signs 32 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a05310a8b753b782b6a2b5a0b58073a67265723172b052805287b086a0b3a0b2a082a072a0a8b782b671a5b0a58073a853805287b0a1b086a053b782b6a2b5a0b5b1a58073a853a372605287b0a1b086a0b3a0b2a082a032a05310a8b753b7b0a58073a853a6726572a3723172b052605287b0b3a0b2a072a032a07130531053b7a2b5a0b5b1a571a5b0a580736572a3723172b05287b0a1b0b3a0b2a072a032a07130a2b5a0b5b1a571a5b0a58073a3723172b05287b0a1b0b2a072a032a08230))).map Grid.toRows)
private def box30328_27_gram676_run32 : Option (Grid 12) := box30328_27_gram676_run32Rows.map Grid.ofRows
private theorem box30328_27_gram676_run32_eq : (box30328_27_gram676_run0.bind (run row30328Orientation.signs 32 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a05310a8b753b782b6a2b5a0b58073a67265723172b052805287b086a0b3a0b2a082a072a0a8b782b671a5b0a58073a853805287b0a1b086a053b782b6a2b5a0b5b1a58073a853a372605287b0a1b086a0b3a0b2a082a032a05310a8b753b7b0a58073a853a6726572a3723172b052605287b0b3a0b2a072a032a07130531053b7a2b5a0b5b1a571a5b0a580736572a3723172b05287b0a1b0b3a0b2a072a032a07130a2b5a0b5b1a571a5b0a58073a3723172b05287b0a1b0b2a072a032a08230)) = box30328_27_gram676_run32 := by decide +kernel

private def box30328_27_gram676_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram676_run32.bind (run row30328Orientation.signs 32 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a05310a8b753b782b6a2b5a0b58073a67265723172b052805287b086a0b3a0b2a082a072a0a8b782b671a5b0a58073a853805287b0a1b086a053b782b6a2b5a0b5b1a58073a853a372605287b0a1b086a0b3a0b2a082a032a05310a8b753b7b0a58073a853a6726572a3723172b052605287b0b3a0b2a072a032a07130531053b7))).map Grid.toRows)
private def box30328_27_gram676_run64 : Option (Grid 12) := box30328_27_gram676_run64Rows.map Grid.ofRows
private theorem box30328_27_gram676_run64_eq : (box30328_27_gram676_run32.bind (run row30328Orientation.signs 32 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a05310a8b753b782b6a2b5a0b58073a67265723172b052805287b086a0b3a0b2a082a072a0a8b782b671a5b0a58073a853805287b0a1b086a053b782b6a2b5a0b5b1a58073a853a372605287b0a1b086a0b3a0b2a082a032a05310a8b753b7b0a58073a853a6726572a3723172b052605287b0b3a0b2a072a032a07130531053b7)) = box30328_27_gram676_run64 := by decide +kernel

private def box30328_27_gram676_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram676_run64.bind (run row30328Orientation.signs 32 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a05310a8b753b782b6a2b5a0b58073a67265723172b052805287b086a0b3a0b2a082a072a0a8b782b671a5b0a58073a853805287b0a1b086a053b782b6a2b5a0b5))).map Grid.toRows)
private def box30328_27_gram676_run96 : Option (Grid 12) := box30328_27_gram676_run96Rows.map Grid.ofRows
private theorem box30328_27_gram676_run96_eq : (box30328_27_gram676_run64.bind (run row30328Orientation.signs 32 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a05310a8b753b782b6a2b5a0b58073a67265723172b052805287b086a0b3a0b2a082a072a0a8b782b671a5b0a58073a853805287b0a1b086a053b782b6a2b5a0b5)) = box30328_27_gram676_run96 := by decide +kernel

private def box30328_27_gram676_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram676_run96.bind (run row30328Orientation.signs 29 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a0))).map Grid.toRows)
private def box30328_27_gram676_run128 : Option (Grid 12) := box30328_27_gram676_run128Rows.map Grid.ofRows
private theorem box30328_27_gram676_run128_eq : (box30328_27_gram676_run96.bind (run row30328Orientation.signs 29 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a0)) = box30328_27_gram676_run128 := by decide +kernel

private theorem box30328_27_gram676_run : box30328_27_gram672_right.bind (run row30328Orientation.signs 157 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a05310a8b753b782b6a2b5a0b58073a67265723172b052805287b086a0b3a0b2a082a072a0a8b782b671a5b0a58073a853805287b0a1b086a053b782b6a2b5a0b5b1a58073a853a372605287b0a1b086a0b3a0b2a082a032a05310a8b753b7b0a58073a853a6726572a3723172b052605287b0b3a0b2a072a032a07130531053b7a2b5a0b5b1a571a5b0a580736572a3723172b05287b0a1b0b3a0b2a072a032a07130a2b5a0b5b1a571a5b0a58073a3723172b05287b0a1b0b2a072a032a082307130a2b5a0b5b1a571a5b0a58073a3723172b05287b0a1b0b2a072a032a0a2b5a0b571a5b0a58073a372b052a1b0b2a072a032a0a120a0b5b0a5a372b0522150) = box30328_27_gram676_run128 :=
  run_from_eq row30328Orientation.signs 32 125 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a05310a8b753b782b6a2b5a0b58073a67265723172b052805287b086a0b3a0b2a082a072a0a8b782b671a5b0a58073a853805287b0a1b086a053b782b6a2b5a0b5b1a58073a853a372605287b0a1b086a0b3a0b2a082a032a05310a8b753b7b0a58073a853a6726572a3723172b052605287b0b3a0b2a072a032a07130531053b7a2b5a0b5b1a571a5b0a580736572a3723172b05287b0a1b0b3a0b2a072a032a07130a2b5a0b5b1a571a5b0a58073a3723172b05287b0a1b0b2a072a032a082307130a2b5a0b5b1a571a5b0a58073a3723172b05287b0a1b0b2a072a032a0a2b5a0b571a5b0a58073a372b052a1b0b2a072a032a0a120a0b5b0a5a372b0522150 box30328_27_gram676_run0_eq (run_from_eq row30328Orientation.signs 32 93 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a05310a8b753b782b6a2b5a0b58073a67265723172b052805287b086a0b3a0b2a082a072a0a8b782b671a5b0a58073a853805287b0a1b086a053b782b6a2b5a0b5b1a58073a853a372605287b0a1b086a0b3a0b2a082a032a05310a8b753b7b0a58073a853a6726572a3723172b052605287b0b3a0b2a072a032a07130531053b7a2b5a0b5b1a571a5b0a580736572a3723172b05287b0a1b0b3a0b2a072a032a07130a2b5a0b5b1a571a5b0a58073a3723172b05287b0a1b0b2a072a032a08230 box30328_27_gram676_run32_eq (run_from_eq row30328Orientation.signs 32 61 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a05310a8b753b782b6a2b5a0b58073a67265723172b052805287b086a0b3a0b2a082a072a0a8b782b671a5b0a58073a853805287b0a1b086a053b782b6a2b5a0b5b1a58073a853a372605287b0a1b086a0b3a0b2a082a032a05310a8b753b7b0a58073a853a6726572a3723172b052605287b0b3a0b2a072a032a07130531053b7 box30328_27_gram676_run64_eq (run_from_eq row30328Orientation.signs 32 29 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a05310a8b753b782b6a2b5a0b58073a67265723172b052805287b086a0b3a0b2a082a072a0a8b782b671a5b0a58073a853805287b0a1b086a053b782b6a2b5a0b5 box30328_27_gram676_run96_eq (box30328_27_gram676_run128_eq))))

private def box30328_27_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram676_run128 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram676_left : Option (Grid 12) := box30328_27_gram676_leftRows.map Grid.ofRows
private theorem box30328_27_gram676_left_eq : splitChild? row30328Orientation.signs box30328_27_gram676_run128 0 0 0 7 (129890654105473) false = box30328_27_gram676_left := by decide +kernel

private def box30328_27_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram676_run128 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram676_right : Option (Grid 12) := box30328_27_gram676_rightRows.map Grid.ofRows
private theorem box30328_27_gram676_right_eq : splitChild? row30328Orientation.signs box30328_27_gram676_run128 0 0 0 7 (129890654105473) true = box30328_27_gram676_right := by decide +kernel

private def box30328_27_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram676_left.bind (run row30328Orientation.signs 32 0x76535382853232a0637076306520531063b865878276a2b5a0b58675b275876560738253a372b052605287326532b3a072a032a03170531063b853a782b6a2b571a58675b2756572a372a1723172b3a072a032a0873071306520))).map Grid.toRows)
private def box30328_27_gram677_run0 : Option (Grid 12) := box30328_27_gram677_run0Rows.map Grid.ofRows
private theorem box30328_27_gram677_run0_eq : (box30328_27_gram676_left.bind (run row30328Orientation.signs 32 0x76535382853232a0637076306520531063b865878276a2b5a0b58675b275876560738253a372b052605287326532b3a072a032a03170531063b853a782b6a2b571a58675b2756572a372a1723172b3a072a032a0873071306520)) = box30328_27_gram677_run0 := by decide +kernel

private def box30328_27_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram677_run0.bind (run row30328Orientation.signs 13 0x76535382853232a0637076306520531063b865878276a2b5a0b5))).map Grid.toRows)
private def box30328_27_gram677_run32 : Option (Grid 12) := box30328_27_gram677_run32Rows.map Grid.ofRows
private theorem box30328_27_gram677_run32_eq : (box30328_27_gram677_run0.bind (run row30328Orientation.signs 13 0x76535382853232a0637076306520531063b865878276a2b5a0b5)) = box30328_27_gram677_run32 := by decide +kernel

private theorem box30328_27_gram677_run : box30328_27_gram676_left.bind (run row30328Orientation.signs 45 0x76535382853232a0637076306520531063b865878276a2b5a0b58675b275876560738253a372b052605287326532b3a072a032a03170531063b853a782b6a2b571a58675b2756572a372a1723172b3a072a032a0873071306520) = box30328_27_gram677_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x76535382853232a0637076306520531063b865878276a2b5a0b58675b275876560738253a372b052605287326532b3a072a032a03170531063b853a782b6a2b571a58675b2756572a372a1723172b3a072a032a0873071306520 box30328_27_gram677_run0_eq (box30328_27_gram677_run32_eq)

def box30328_27_gram677 : Tree 12 := .close 45 0x76535382853232a0637076306520531063b865878276a2b5a0b58675b275876560738253a372b052605287326532b3a072a032a03170531063b853a782b6a2b571a58675b2756572a372a1723172b3a072a032a0873071306520
private theorem box30328_27_gram677_checked : box30328_27_gram677.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram676_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram677_run (by decide +kernel)

private def box30328_27_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram676_right.bind (run row30328Orientation.signs 14 0x8073805287b0825082b680b6b0a58673a0738073607387b063708730))).map Grid.toRows)
private def box30328_27_gram678_run0 : Option (Grid 12) := box30328_27_gram678_run0Rows.map Grid.ofRows
private theorem box30328_27_gram678_run0_eq : (box30328_27_gram676_right.bind (run row30328Orientation.signs 14 0x8073805287b0825082b680b6b0a58673a0738073607387b063708730)) = box30328_27_gram678_run0 := by decide +kernel

private theorem box30328_27_gram678_run : box30328_27_gram676_right.bind (run row30328Orientation.signs 14 0x8073805287b0825082b680b6b0a58673a0738073607387b063708730) = box30328_27_gram678_run0 :=
  box30328_27_gram678_run0_eq

def box30328_27_gram678 : Tree 12 := .close 14 0x8073805287b0825082b680b6b0a58673a0738073607387b063708730
private theorem box30328_27_gram678_checked : box30328_27_gram678.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram676_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram678_run (by decide +kernel)

def box30328_27_gram676 : Tree 12 := .split 157 0x80736073a372805287b032a06370825063b882b6a2b58073805287b086a0b3a08230a8b782b68073a853a372b0528052605287b086a0b2a082a05310a8b753b782b6a2b5a0b58073a67265723172b052805287b086a0b3a0b2a082a072a0a8b782b671a5b0a58073a853805287b0a1b086a053b782b6a2b5a0b5b1a58073a853a372605287b0a1b086a0b3a0b2a082a032a05310a8b753b7b0a58073a853a6726572a3723172b052605287b0b3a0b2a072a032a07130531053b7a2b5a0b5b1a571a5b0a580736572a3723172b05287b0a1b0b3a0b2a072a032a07130a2b5a0b5b1a571a5b0a58073a3723172b05287b0a1b0b2a072a032a082307130a2b5a0b5b1a571a5b0a58073a3723172b05287b0a1b0b2a072a032a0a2b5a0b571a5b0a58073a372b052a1b0b2a072a032a0a120a0b5b0a5a372b0522150 0 7 (129890654105473) box30328_27_gram677 box30328_27_gram678
private theorem box30328_27_gram676_checked : box30328_27_gram676.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram672_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram676_run box30328_27_gram676_left_eq box30328_27_gram676_right_eq box30328_27_gram677_checked box30328_27_gram678_checked

def box30328_27_gram672 : Tree 12 := .split 6 0x65a7b3a7b2a687b5a0b5ba75 0 5 (152481891742644) box30328_27_gram673 box30328_27_gram676
private theorem box30328_27_gram672_checked : box30328_27_gram672.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram664_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram672_run box30328_27_gram672_left_eq box30328_27_gram672_right_eq box30328_27_gram673_checked box30328_27_gram676_checked

def box30328_27_gram664 : Tree 12 := .split 2 0x63723270 5 7 (-148230337958779) box30328_27_gram665 box30328_27_gram672
private theorem box30328_27_gram664_checked : box30328_27_gram664.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram663_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram664_run box30328_27_gram664_left_eq box30328_27_gram664_right_eq box30328_27_gram665_checked box30328_27_gram672_checked

private def box30328_27_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram663_right.bind (run row30328Orientation.signs 9 0xa0726052a850b075a0738073a67265727230))).map Grid.toRows)
private def box30328_27_gram679_run0 : Option (Grid 12) := box30328_27_gram679_run0Rows.map Grid.ofRows
private theorem box30328_27_gram679_run0_eq : (box30328_27_gram663_right.bind (run row30328Orientation.signs 9 0xa0726052a850b075a0738073a67265727230)) = box30328_27_gram679_run0 := by decide +kernel

private theorem box30328_27_gram679_run : box30328_27_gram663_right.bind (run row30328Orientation.signs 9 0xa0726052a850b075a0738073a67265727230) = box30328_27_gram679_run0 :=
  box30328_27_gram679_run0_eq

private def box30328_27_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram679_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram679_left : Option (Grid 12) := box30328_27_gram679_leftRows.map Grid.ofRows
private theorem box30328_27_gram679_left_eq : splitChild? row30328Orientation.signs box30328_27_gram679_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram679_left := by decide +kernel

private def box30328_27_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram679_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram679_right : Option (Grid 12) := box30328_27_gram679_rightRows.map Grid.ofRows
private theorem box30328_27_gram679_right_eq : splitChild? row30328Orientation.signs box30328_27_gram679_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram679_right := by decide +kernel

private def box30328_27_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram679_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram680_run0 : Option (Grid 12) := box30328_27_gram680_run0Rows.map Grid.ofRows
private theorem box30328_27_gram680_run0_eq : (box30328_27_gram679_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram680_run0 := by decide +kernel

private theorem box30328_27_gram680_run : box30328_27_gram679_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram680_run0 :=
  box30328_27_gram680_run0_eq

def box30328_27_gram680 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram680_checked : box30328_27_gram680.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram679_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram680_run (by decide +kernel)

private def box30328_27_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram679_right.bind (run row30328Orientation.signs 14 0x60b880b6b0a58073b05287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_27_gram681_run0 : Option (Grid 12) := box30328_27_gram681_run0Rows.map Grid.ofRows
private theorem box30328_27_gram681_run0_eq : (box30328_27_gram679_right.bind (run row30328Orientation.signs 14 0x60b880b6b0a58073b05287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba75)) = box30328_27_gram681_run0 := by decide +kernel

private theorem box30328_27_gram681_run : box30328_27_gram679_right.bind (run row30328Orientation.signs 14 0x60b880b6b0a58073b05287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba75) = box30328_27_gram681_run0 :=
  box30328_27_gram681_run0_eq

def box30328_27_gram681 : Tree 12 := .close 14 0x60b880b6b0a58073b05287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba75
private theorem box30328_27_gram681_checked : box30328_27_gram681.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram679_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram681_run (by decide +kernel)

def box30328_27_gram679 : Tree 12 := .split 9 0xa0726052a850b075a0738073a67265727230 5 7 (-148230337958779) box30328_27_gram680 box30328_27_gram681
private theorem box30328_27_gram679_checked : box30328_27_gram679.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram663_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram679_run box30328_27_gram679_left_eq box30328_27_gram679_right_eq box30328_27_gram680_checked box30328_27_gram681_checked

def box30328_27_gram663 : Tree 12 := .split 0 0x0 0 7 (141186272924059) box30328_27_gram664 box30328_27_gram679
theorem box30328_27_gram663_checked : box30328_27_gram663.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram641_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram663_run box30328_27_gram663_left_eq box30328_27_gram663_right_eq box30328_27_gram664_checked box30328_27_gram679_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
