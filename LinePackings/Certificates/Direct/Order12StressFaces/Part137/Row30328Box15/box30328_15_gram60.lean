module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram59_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_15_gram60_run0 : Option (Grid 12) := box30328_15_gram60_run0Rows.map Grid.ofRows
private theorem box30328_15_gram60_run0_eq : (box30328_15_gram59_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_15_gram60_run0 := by decide +kernel

private theorem box30328_15_gram60_run : box30328_15_gram59_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_15_gram60_run0 :=
  box30328_15_gram60_run0_eq

private def box30328_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram60_run0 0 0 0 5 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram60_left : Option (Grid 12) := box30328_15_gram60_leftRows.map Grid.ofRows
private theorem box30328_15_gram60_left_eq : splitChild? row30328Orientation.signs box30328_15_gram60_run0 0 0 0 5 (91084123580941) false = box30328_15_gram60_left := by decide +kernel

private def box30328_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram60_run0 0 0 0 5 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram60_right : Option (Grid 12) := box30328_15_gram60_rightRows.map Grid.ofRows
private theorem box30328_15_gram60_right_eq : splitChild? row30328Orientation.signs box30328_15_gram60_run0 0 0 0 5 (91084123580941) true = box30328_15_gram60_right := by decide +kernel

private def box30328_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram60_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_15_gram61_run0 : Option (Grid 12) := box30328_15_gram61_run0Rows.map Grid.ofRows
private theorem box30328_15_gram61_run0_eq : (box30328_15_gram60_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_15_gram61_run0 := by decide +kernel

private theorem box30328_15_gram61_run : box30328_15_gram60_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_15_gram61_run0 :=
  box30328_15_gram61_run0_eq

private def box30328_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram61_run0 0 0 0 7 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram61_left : Option (Grid 12) := box30328_15_gram61_leftRows.map Grid.ofRows
private theorem box30328_15_gram61_left_eq : splitChild? row30328Orientation.signs box30328_15_gram61_run0 0 0 0 7 (137347822306155) false = box30328_15_gram61_left := by decide +kernel

private def box30328_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram61_run0 0 0 0 7 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram61_right : Option (Grid 12) := box30328_15_gram61_rightRows.map Grid.ofRows
private theorem box30328_15_gram61_right_eq : splitChild? row30328Orientation.signs box30328_15_gram61_run0 0 0 0 7 (137347822306155) true = box30328_15_gram61_right := by decide +kernel

private theorem box30328_15_gram62_run : box30328_15_gram61_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram61_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram61_left

private def box30328_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram61_left 0 0 5 7 (-185025801520688) false).map Grid.toRows)
private def box30328_15_gram62_left : Option (Grid 12) := box30328_15_gram62_leftRows.map Grid.ofRows
private theorem box30328_15_gram62_left_eq : splitChild? row30328Orientation.signs box30328_15_gram61_left 0 0 5 7 (-185025801520688) false = box30328_15_gram62_left := by decide +kernel

private def box30328_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram61_left 0 0 5 7 (-185025801520688) true).map Grid.toRows)
private def box30328_15_gram62_right : Option (Grid 12) := box30328_15_gram62_rightRows.map Grid.ofRows
private theorem box30328_15_gram62_right_eq : splitChild? row30328Orientation.signs box30328_15_gram61_left 0 0 5 7 (-185025801520688) true = box30328_15_gram62_right := by decide +kernel

private def box30328_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram62_left.bind (run row30328Orientation.signs 32 0x5086658360738653805363726072763265325320321063b853b772b531a58653a372637265b0a1b0b3a0b25053203120b210321063b853b731b772b571a5b073b052b3a08650a1203120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram63_run0 : Option (Grid 12) := box30328_15_gram63_run0Rows.map Grid.ofRows
private theorem box30328_15_gram63_run0_eq : (box30328_15_gram62_left.bind (run row30328Orientation.signs 32 0x5086658360738653805363726072763265325320321063b853b772b531a58653a372637265b0a1b0b3a0b25053203120b210321063b853b731b772b571a5b073b052b3a08650a1203120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75)) = box30328_15_gram63_run0 := by decide +kernel

private def box30328_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram63_run0.bind (run row30328Orientation.signs 18 0x5086658360738653805363726072763265325320321063b853b772b531a58653a3726372))).map Grid.toRows)
private def box30328_15_gram63_run32 : Option (Grid 12) := box30328_15_gram63_run32Rows.map Grid.ofRows
private theorem box30328_15_gram63_run32_eq : (box30328_15_gram63_run0.bind (run row30328Orientation.signs 18 0x5086658360738653805363726072763265325320321063b853b772b531a58653a3726372)) = box30328_15_gram63_run32 := by decide +kernel

private theorem box30328_15_gram63_run : box30328_15_gram62_left.bind (run row30328Orientation.signs 50 0x5086658360738653805363726072763265325320321063b853b772b531a58653a372637265b0a1b0b3a0b25053203120b210321063b853b731b772b571a5b073b052b3a08650a1203120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75) = box30328_15_gram63_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x5086658360738653805363726072763265325320321063b853b772b531a58653a372637265b0a1b0b3a0b25053203120b210321063b853b731b772b571a5b073b052b3a08650a1203120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75 box30328_15_gram63_run0_eq (box30328_15_gram63_run32_eq)

def box30328_15_gram63 : Tree 12 := .close 50 0x5086658360738653805363726072763265325320321063b853b772b531a58653a372637265b0a1b0b3a0b25053203120b210321063b853b731b772b571a5b073b052b3a08650a1203120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75
private theorem box30328_15_gram63_checked : box30328_15_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram62_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram63_run (by decide +kernel)

private def box30328_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram62_right.bind (run row30328Orientation.signs 8 0xb073b3a2a372a072327072b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram64_run0 : Option (Grid 12) := box30328_15_gram64_run0Rows.map Grid.ofRows
private theorem box30328_15_gram64_run0_eq : (box30328_15_gram62_right.bind (run row30328Orientation.signs 8 0xb073b3a2a372a072327072b5b2a5ba75)) = box30328_15_gram64_run0 := by decide +kernel

private theorem box30328_15_gram64_run : box30328_15_gram62_right.bind (run row30328Orientation.signs 8 0xb073b3a2a372a072327072b5b2a5ba75) = box30328_15_gram64_run0 :=
  box30328_15_gram64_run0_eq

private def box30328_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram64_run0 0 0 0 5 (79518198899637) false).map Grid.toRows)
private def box30328_15_gram64_left : Option (Grid 12) := box30328_15_gram64_leftRows.map Grid.ofRows
private theorem box30328_15_gram64_left_eq : splitChild? row30328Orientation.signs box30328_15_gram64_run0 0 0 0 5 (79518198899637) false = box30328_15_gram64_left := by decide +kernel

private def box30328_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram64_run0 0 0 0 5 (79518198899637) true).map Grid.toRows)
private def box30328_15_gram64_right : Option (Grid 12) := box30328_15_gram64_rightRows.map Grid.ofRows
private theorem box30328_15_gram64_right_eq : splitChild? row30328Orientation.signs box30328_15_gram64_run0 0 0 0 5 (79518198899637) true = box30328_15_gram64_right := by decide +kernel

private def box30328_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram64_left.bind (run row30328Orientation.signs 32 0x5031315053203120321053b731b7b3a571a5a372a132325053207120312053b772b5b3a2a37232505320b21053b7b3a0b073b3a0b073b3a0a372a072b052327072502150))).map Grid.toRows)
private def box30328_15_gram65_run0 : Option (Grid 12) := box30328_15_gram65_run0Rows.map Grid.ofRows
private theorem box30328_15_gram65_run0_eq : (box30328_15_gram64_left.bind (run row30328Orientation.signs 32 0x5031315053203120321053b731b7b3a571a5a372a132325053207120312053b772b5b3a2a37232505320b21053b7b3a0b073b3a0b073b3a0a372a072b052327072502150)) = box30328_15_gram65_run0 := by decide +kernel

private def box30328_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram65_run0.bind (run row30328Orientation.signs 2 0x50313150))).map Grid.toRows)
private def box30328_15_gram65_run32 : Option (Grid 12) := box30328_15_gram65_run32Rows.map Grid.ofRows
private theorem box30328_15_gram65_run32_eq : (box30328_15_gram65_run0.bind (run row30328Orientation.signs 2 0x50313150)) = box30328_15_gram65_run32 := by decide +kernel

private theorem box30328_15_gram65_run : box30328_15_gram64_left.bind (run row30328Orientation.signs 34 0x5031315053203120321053b731b7b3a571a5a372a132325053207120312053b772b5b3a2a37232505320b21053b7b3a0b073b3a0b073b3a0a372a072b052327072502150) = box30328_15_gram65_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x5031315053203120321053b731b7b3a571a5a372a132325053207120312053b772b5b3a2a37232505320b21053b7b3a0b073b3a0b073b3a0a372a072b052327072502150 box30328_15_gram65_run0_eq (box30328_15_gram65_run32_eq)

def box30328_15_gram65 : Tree 12 := .close 34 0x5031315053203120321053b731b7b3a571a5a372a132325053207120312053b772b5b3a2a37232505320b21053b7b3a0b073b3a0b073b3a0a372a072b052327072502150
private theorem box30328_15_gram65_checked : box30328_15_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram64_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram65_run (by decide +kernel)

private def box30328_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram64_right.bind (run row30328Orientation.signs 32 0x5320321053b7b35031505320b310321053b731b771a5b073a132b3a03250532071203120a372a072b05232505320b21053b772b5b073b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150))).map Grid.toRows)
private def box30328_15_gram66_run0 : Option (Grid 12) := box30328_15_gram66_run0Rows.map Grid.ofRows
private theorem box30328_15_gram66_run0_eq : (box30328_15_gram64_right.bind (run row30328Orientation.signs 32 0x5320321053b7b35031505320b310321053b731b771a5b073a132b3a03250532071203120a372a072b05232505320b21053b772b5b073b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150)) = box30328_15_gram66_run0 := by decide +kernel

private def box30328_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram66_run0.bind (run row30328Orientation.signs 8 0x5320321053b7b35031505320b3103210))).map Grid.toRows)
private def box30328_15_gram66_run32 : Option (Grid 12) := box30328_15_gram66_run32Rows.map Grid.ofRows
private theorem box30328_15_gram66_run32_eq : (box30328_15_gram66_run0.bind (run row30328Orientation.signs 8 0x5320321053b7b35031505320b3103210)) = box30328_15_gram66_run32 := by decide +kernel

private theorem box30328_15_gram66_run : box30328_15_gram64_right.bind (run row30328Orientation.signs 40 0x5320321053b7b35031505320b310321053b731b771a5b073a132b3a03250532071203120a372a072b05232505320b21053b772b5b073b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150) = box30328_15_gram66_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x5320321053b7b35031505320b310321053b731b771a5b073a132b3a03250532071203120a372a072b05232505320b21053b772b5b073b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150 box30328_15_gram66_run0_eq (box30328_15_gram66_run32_eq)

def box30328_15_gram66 : Tree 12 := .close 40 0x5320321053b7b35031505320b310321053b731b771a5b073a132b3a03250532071203120a372a072b05232505320b21053b772b5b073b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150
private theorem box30328_15_gram66_checked : box30328_15_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram66_run (by decide +kernel)

def box30328_15_gram64 : Tree 12 := .split 8 0xb073b3a2a372a072327072b5b2a5ba75 0 5 (79518198899637) box30328_15_gram65 box30328_15_gram66
private theorem box30328_15_gram64_checked : box30328_15_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram64_run box30328_15_gram64_left_eq box30328_15_gram64_right_eq box30328_15_gram65_checked box30328_15_gram66_checked

def box30328_15_gram62 : Tree 12 := .split 0 0x0 5 7 (-185025801520688) box30328_15_gram63 box30328_15_gram64
private theorem box30328_15_gram62_checked : box30328_15_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram62_run box30328_15_gram62_left_eq box30328_15_gram62_right_eq box30328_15_gram63_checked box30328_15_gram64_checked

private def box30328_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram61_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230))).map Grid.toRows)
private def box30328_15_gram67_run0 : Option (Grid 12) := box30328_15_gram67_run0Rows.map Grid.ofRows
private theorem box30328_15_gram67_run0_eq : (box30328_15_gram61_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230)) = box30328_15_gram67_run0 := by decide +kernel

private theorem box30328_15_gram67_run : box30328_15_gram61_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230) = box30328_15_gram67_run0 :=
  box30328_15_gram67_run0_eq

def box30328_15_gram67 : Tree 12 := .close 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230
private theorem box30328_15_gram67_checked : box30328_15_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram61_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram67_run (by decide +kernel)

def box30328_15_gram61 : Tree 12 := .split 1 0x2150 0 7 (137347822306155) box30328_15_gram62 box30328_15_gram67
private theorem box30328_15_gram61_checked : box30328_15_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram61_run box30328_15_gram61_left_eq box30328_15_gram61_right_eq box30328_15_gram62_checked box30328_15_gram67_checked

private def box30328_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram60_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_15_gram68_run0 : Option (Grid 12) := box30328_15_gram68_run0Rows.map Grid.ofRows
private theorem box30328_15_gram68_run0_eq : (box30328_15_gram60_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_15_gram68_run0 := by decide +kernel

private theorem box30328_15_gram68_run : box30328_15_gram60_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_15_gram68_run0 :=
  box30328_15_gram68_run0_eq

private def box30328_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram68_run0 0 0 0 7 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram68_left : Option (Grid 12) := box30328_15_gram68_leftRows.map Grid.ofRows
private theorem box30328_15_gram68_left_eq : splitChild? row30328Orientation.signs box30328_15_gram68_run0 0 0 0 7 (137347822306155) false = box30328_15_gram68_left := by decide +kernel

private def box30328_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram68_run0 0 0 0 7 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram68_right : Option (Grid 12) := box30328_15_gram68_rightRows.map Grid.ofRows
private theorem box30328_15_gram68_right_eq : splitChild? row30328Orientation.signs box30328_15_gram68_run0 0 0 0 7 (137347822306155) true = box30328_15_gram68_right := by decide +kernel

private theorem box30328_15_gram69_run : box30328_15_gram68_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram68_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram68_left

private def box30328_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram68_left 0 0 5 7 (-185025801520688) false).map Grid.toRows)
private def box30328_15_gram69_left : Option (Grid 12) := box30328_15_gram69_leftRows.map Grid.ofRows
private theorem box30328_15_gram69_left_eq : splitChild? row30328Orientation.signs box30328_15_gram68_left 0 0 5 7 (-185025801520688) false = box30328_15_gram69_left := by decide +kernel

private def box30328_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram68_left 0 0 5 7 (-185025801520688) true).map Grid.toRows)
private def box30328_15_gram69_right : Option (Grid 12) := box30328_15_gram69_rightRows.map Grid.ofRows
private theorem box30328_15_gram69_right_eq : splitChild? row30328Orientation.signs box30328_15_gram68_left 0 0 5 7 (-185025801520688) true = box30328_15_gram69_right := by decide +kernel

private def box30328_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram69_left.bind (run row30328Orientation.signs 32 0x706363726052763263b865838653637265b05320321063b831a565a2a372a6b086505320321031a56572a372a07260725320321072b531a5a051a1b05320b210321053b731b771a5b073a372b052b3a032a0a120b210b073b3a2a372a072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram70_run0 : Option (Grid 12) := box30328_15_gram70_run0Rows.map Grid.ofRows
private theorem box30328_15_gram70_run0_eq : (box30328_15_gram69_left.bind (run row30328Orientation.signs 32 0x706363726052763263b865838653637265b05320321063b831a565a2a372a6b086505320321031a56572a372a07260725320321072b531a5a051a1b05320b210321053b731b771a5b073a372b052b3a032a0a120b210b073b3a2a372a072b052327072b5b2a5ba75)) = box30328_15_gram70_run0 := by decide +kernel

private def box30328_15_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram70_run0.bind (run row30328Orientation.signs 20 0x706363726052763263b865838653637265b05320321063b831a565a2a372a6b086505320321031a5))).map Grid.toRows)
private def box30328_15_gram70_run32 : Option (Grid 12) := box30328_15_gram70_run32Rows.map Grid.ofRows
private theorem box30328_15_gram70_run32_eq : (box30328_15_gram70_run0.bind (run row30328Orientation.signs 20 0x706363726052763263b865838653637265b05320321063b831a565a2a372a6b086505320321031a5)) = box30328_15_gram70_run32 := by decide +kernel

private theorem box30328_15_gram70_run : box30328_15_gram69_left.bind (run row30328Orientation.signs 52 0x706363726052763263b865838653637265b05320321063b831a565a2a372a6b086505320321031a56572a372a07260725320321072b531a5a051a1b05320b210321053b731b771a5b073a372b052b3a032a0a120b210b073b3a2a372a072b052327072b5b2a5ba75) = box30328_15_gram70_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x706363726052763263b865838653637265b05320321063b831a565a2a372a6b086505320321031a56572a372a07260725320321072b531a5a051a1b05320b210321053b731b771a5b073a372b052b3a032a0a120b210b073b3a2a372a072b052327072b5b2a5ba75 box30328_15_gram70_run0_eq (box30328_15_gram70_run32_eq)

def box30328_15_gram70 : Tree 12 := .close 52 0x706363726052763263b865838653637265b05320321063b831a565a2a372a6b086505320321031a56572a372a07260725320321072b531a5a051a1b05320b210321053b731b771a5b073a372b052b3a032a0a120b210b073b3a2a372a072b052327072b5b2a5ba75
private theorem box30328_15_gram70_checked : box30328_15_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram69_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram70_run (by decide +kernel)

private def box30328_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram69_right.bind (run row30328Orientation.signs 32 0x72b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372b052b3a03270b210b073a372a072b3a072b5b052b210b073b3a0b073b3a0b073b3a0b073b3a2a372a072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram71_run0 : Option (Grid 12) := box30328_15_gram71_run0Rows.map Grid.ofRows
private theorem box30328_15_gram71_run0_eq : (box30328_15_gram69_right.bind (run row30328Orientation.signs 32 0x72b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372b052b3a03270b210b073a372a072b3a072b5b052b210b073b3a0b073b3a0b073b3a0b073b3a2a372a072b052327072b5b2a5ba75)) = box30328_15_gram71_run0 := by decide +kernel

private def box30328_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram71_run0.bind (run row30328Orientation.signs 27 0x72b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072))).map Grid.toRows)
private def box30328_15_gram71_run32 : Option (Grid 12) := box30328_15_gram71_run32Rows.map Grid.ofRows
private theorem box30328_15_gram71_run32_eq : (box30328_15_gram71_run0.bind (run row30328Orientation.signs 27 0x72b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072)) = box30328_15_gram71_run32 := by decide +kernel

private theorem box30328_15_gram71_run : box30328_15_gram69_right.bind (run row30328Orientation.signs 59 0x72b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372b052b3a03270b210b073a372a072b3a072b5b052b210b073b3a0b073b3a0b073b3a0b073b3a2a372a072b052327072b5b2a5ba75) = box30328_15_gram71_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x72b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372b052b3a03270b210b073a372a072b3a072b5b052b210b073b3a0b073b3a0b073b3a0b073b3a2a372a072b052327072b5b2a5ba75 box30328_15_gram71_run0_eq (box30328_15_gram71_run32_eq)

private def box30328_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram71_run32 0 0 0 5 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram71_left : Option (Grid 12) := box30328_15_gram71_leftRows.map Grid.ofRows
private theorem box30328_15_gram71_left_eq : splitChild? row30328Orientation.signs box30328_15_gram71_run32 0 0 0 5 (102650048262244) false = box30328_15_gram71_left := by decide +kernel

private def box30328_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram71_run32 0 0 0 5 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram71_right : Option (Grid 12) := box30328_15_gram71_rightRows.map Grid.ofRows
private theorem box30328_15_gram71_right_eq : splitChild? row30328Orientation.signs box30328_15_gram71_run32 0 0 0 5 (102650048262244) true = box30328_15_gram71_right := by decide +kernel

private def box30328_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram71_left.bind (run row30328Orientation.signs 32 0x6532321063b853b7658386536372b35265b031505320321063b853b772b5b3a531a5b073a372a1726072b3a08650b25053207120321053b731b772b571a5b0736572a3726072b052a051b3a0b25032505320a12071203120b21053b772b5b073a372a072b052b3a032702150b210))).map Grid.toRows)
private def box30328_15_gram72_run0 : Option (Grid 12) := box30328_15_gram72_run0Rows.map Grid.ofRows
private theorem box30328_15_gram72_run0_eq : (box30328_15_gram71_left.bind (run row30328Orientation.signs 32 0x6532321063b853b7658386536372b35265b031505320321063b853b772b5b3a531a5b073a372a1726072b3a08650b25053207120321053b731b772b571a5b0736572a3726072b052a051b3a0b25032505320a12071203120b21053b772b5b073a372a072b052b3a032702150b210)) = box30328_15_gram72_run0 := by decide +kernel

private def box30328_15_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram72_run0.bind (run row30328Orientation.signs 23 0x6532321063b853b7658386536372b35265b031505320321063b853b772b5b3a531a5b073a372a1726072b3a08650))).map Grid.toRows)
private def box30328_15_gram72_run32 : Option (Grid 12) := box30328_15_gram72_run32Rows.map Grid.ofRows
private theorem box30328_15_gram72_run32_eq : (box30328_15_gram72_run0.bind (run row30328Orientation.signs 23 0x6532321063b853b7658386536372b35265b031505320321063b853b772b5b3a531a5b073a372a1726072b3a08650)) = box30328_15_gram72_run32 := by decide +kernel

private theorem box30328_15_gram72_run : box30328_15_gram71_left.bind (run row30328Orientation.signs 55 0x6532321063b853b7658386536372b35265b031505320321063b853b772b5b3a531a5b073a372a1726072b3a08650b25053207120321053b731b772b571a5b0736572a3726072b052a051b3a0b25032505320a12071203120b21053b772b5b073a372a072b052b3a032702150b210) = box30328_15_gram72_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x6532321063b853b7658386536372b35265b031505320321063b853b772b5b3a531a5b073a372a1726072b3a08650b25053207120321053b731b772b571a5b0736572a3726072b052a051b3a0b25032505320a12071203120b21053b772b5b073a372a072b052b3a032702150b210 box30328_15_gram72_run0_eq (box30328_15_gram72_run32_eq)

def box30328_15_gram72 : Tree 12 := .close 55 0x6532321063b853b7658386536372b35265b031505320321063b853b772b5b3a531a5b073a372a1726072b3a08650b25053207120321053b731b772b571a5b0736572a3726072b052a051b3a0b25032505320a12071203120b21053b772b5b073a372a072b052b3a032702150b210
private theorem box30328_15_gram72_checked : box30328_15_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram72_run (by decide +kernel)

private def box30328_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram71_right.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b2505320321053b731b772b571a5a372a172a0726072b3a0b210321031b772b571a5b0736572a372b052a051b3a0a12071203120b21072b5b073a372a072b052b3a02150b210))).map Grid.toRows)
private def box30328_15_gram73_run0 : Option (Grid 12) := box30328_15_gram73_run0Rows.map Grid.ofRows
private theorem box30328_15_gram73_run0_eq : (box30328_15_gram71_right.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b2505320321053b731b772b571a5a372a172a0726072b3a0b210321031b772b571a5b0736572a372b052a051b3a0a12071203120b21072b5b073a372a072b052b3a02150b210)) = box30328_15_gram73_run0 := by decide +kernel

private def box30328_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram73_run0.bind (run row30328Orientation.signs 25 0x6532321063b865838653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b25053203210))).map Grid.toRows)
private def box30328_15_gram73_run32 : Option (Grid 12) := box30328_15_gram73_run32Rows.map Grid.ofRows
private theorem box30328_15_gram73_run32_eq : (box30328_15_gram73_run0.bind (run row30328Orientation.signs 25 0x6532321063b865838653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b25053203210)) = box30328_15_gram73_run32 := by decide +kernel

private theorem box30328_15_gram73_run : box30328_15_gram71_right.bind (run row30328Orientation.signs 57 0x6532321063b865838653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b2505320321053b731b772b571a5a372a172a0726072b3a0b210321031b772b571a5b0736572a372b052a051b3a0a12071203120b21072b5b073a372a072b052b3a02150b210) = box30328_15_gram73_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x6532321063b865838653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b2505320321053b731b772b571a5a372a172a0726072b3a0b210321031b772b571a5b0736572a372b052a051b3a0a12071203120b21072b5b073a372a072b052b3a02150b210 box30328_15_gram73_run0_eq (box30328_15_gram73_run32_eq)

def box30328_15_gram73 : Tree 12 := .close 57 0x6532321063b865838653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b2505320321053b731b772b571a5a372a172a0726072b3a0b210321031b772b571a5b0736572a372b052a051b3a0a12071203120b21072b5b073a372a072b052b3a02150b210
private theorem box30328_15_gram73_checked : box30328_15_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram73_run (by decide +kernel)

def box30328_15_gram71 : Tree 12 := .split 59 0x72b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372b052b3a03270b210b073a372a072b3a072b5b052b210b073b3a0b073b3a0b073b3a0b073b3a2a372a072b052327072b5b2a5ba75 0 5 (102650048262244) box30328_15_gram72 box30328_15_gram73
private theorem box30328_15_gram71_checked : box30328_15_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram71_run box30328_15_gram71_left_eq box30328_15_gram71_right_eq box30328_15_gram72_checked box30328_15_gram73_checked

def box30328_15_gram69 : Tree 12 := .split 0 0x0 5 7 (-185025801520688) box30328_15_gram70 box30328_15_gram71
private theorem box30328_15_gram69_checked : box30328_15_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram69_run box30328_15_gram69_left_eq box30328_15_gram69_right_eq box30328_15_gram70_checked box30328_15_gram71_checked

private def box30328_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram68_right.bind (run row30328Orientation.signs 26 0x763063b8b38786508730652080b66073b052b21063b8b073b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_15_gram74_run0 : Option (Grid 12) := box30328_15_gram74_run0Rows.map Grid.ofRows
private theorem box30328_15_gram74_run0_eq : (box30328_15_gram68_right.bind (run row30328Orientation.signs 26 0x763063b8b38786508730652080b66073b052b21063b8b073b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230)) = box30328_15_gram74_run0 := by decide +kernel

private theorem box30328_15_gram74_run : box30328_15_gram68_right.bind (run row30328Orientation.signs 26 0x763063b8b38786508730652080b66073b052b21063b8b073b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230) = box30328_15_gram74_run0 :=
  box30328_15_gram74_run0_eq

def box30328_15_gram74 : Tree 12 := .close 26 0x763063b8b38786508730652080b66073b052b21063b8b073b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230
private theorem box30328_15_gram74_checked : box30328_15_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram74_run (by decide +kernel)

def box30328_15_gram68 : Tree 12 := .split 2 0x31202150 0 7 (137347822306155) box30328_15_gram69 box30328_15_gram74
private theorem box30328_15_gram68_checked : box30328_15_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram68_run box30328_15_gram68_left_eq box30328_15_gram68_right_eq box30328_15_gram69_checked box30328_15_gram74_checked

def box30328_15_gram60 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (91084123580941) box30328_15_gram61 box30328_15_gram68
theorem box30328_15_gram60_checked : box30328_15_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram59_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram60_run box30328_15_gram60_left_eq box30328_15_gram60_right_eq box30328_15_gram61_checked box30328_15_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
