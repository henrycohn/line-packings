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
private def box30328_27_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram497_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_27_gram519_run0 : Option (Grid 12) := box30328_27_gram519_run0Rows.map Grid.ofRows
private theorem box30328_27_gram519_run0_eq : (box30328_27_gram497_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_27_gram519_run0 := by decide +kernel

private theorem box30328_27_gram519_run : box30328_27_gram497_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_27_gram519_run0 :=
  box30328_27_gram519_run0_eq

private def box30328_27_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram519_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram519_left : Option (Grid 12) := box30328_27_gram519_leftRows.map Grid.ofRows
private theorem box30328_27_gram519_left_eq : splitChild? row30328Orientation.signs box30328_27_gram519_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram519_left := by decide +kernel

private def box30328_27_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram519_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram519_right : Option (Grid 12) := box30328_27_gram519_rightRows.map Grid.ofRows
private theorem box30328_27_gram519_right_eq : splitChild? row30328Orientation.signs box30328_27_gram519_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram519_right := by decide +kernel

private def box30328_27_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram519_left.bind (run row30328Orientation.signs 6 0x72b5b2a0a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_27_gram520_run0 : Option (Grid 12) := box30328_27_gram520_run0Rows.map Grid.ofRows
private theorem box30328_27_gram520_run0_eq : (box30328_27_gram519_left.bind (run row30328Orientation.signs 6 0x72b5b2a0a0b5b0a5ba75b075)) = box30328_27_gram520_run0 := by decide +kernel

private theorem box30328_27_gram520_run : box30328_27_gram519_left.bind (run row30328Orientation.signs 6 0x72b5b2a0a0b5b0a5ba75b075) = box30328_27_gram520_run0 :=
  box30328_27_gram520_run0_eq

private def box30328_27_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram520_run0 0 0 0 5 (175073129379815) false).map Grid.toRows)
private def box30328_27_gram520_left : Option (Grid 12) := box30328_27_gram520_leftRows.map Grid.ofRows
private theorem box30328_27_gram520_left_eq : splitChild? row30328Orientation.signs box30328_27_gram520_run0 0 0 0 5 (175073129379815) false = box30328_27_gram520_left := by decide +kernel

private def box30328_27_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram520_run0 0 0 0 5 (175073129379815) true).map Grid.toRows)
private def box30328_27_gram520_right : Option (Grid 12) := box30328_27_gram520_rightRows.map Grid.ofRows
private theorem box30328_27_gram520_right_eq : splitChild? row30328Orientation.signs box30328_27_gram520_run0 0 0 0 5 (175073129379815) true = box30328_27_gram520_right := by decide +kernel

private def box30328_27_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram520_left.bind (run row30328Orientation.signs 21 0xa8b772b5b0a5b052a051a1b0b2a08230a0b58073b052a05187b0a1b0b2a0a0b56372b052327072502150))).map Grid.toRows)
private def box30328_27_gram521_run0 : Option (Grid 12) := box30328_27_gram521_run0Rows.map Grid.ofRows
private theorem box30328_27_gram521_run0_eq : (box30328_27_gram520_left.bind (run row30328Orientation.signs 21 0xa8b772b5b0a5b052a051a1b0b2a08230a0b58073b052a05187b0a1b0b2a0a0b56372b052327072502150)) = box30328_27_gram521_run0 := by decide +kernel

private theorem box30328_27_gram521_run : box30328_27_gram520_left.bind (run row30328Orientation.signs 21 0xa8b772b5b0a5b052a051a1b0b2a08230a0b58073b052a05187b0a1b0b2a0a0b56372b052327072502150) = box30328_27_gram521_run0 :=
  box30328_27_gram521_run0_eq

private def box30328_27_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram521_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram521_left : Option (Grid 12) := box30328_27_gram521_leftRows.map Grid.ofRows
private theorem box30328_27_gram521_left_eq : splitChild? row30328Orientation.signs box30328_27_gram521_run0 0 0 0 7 (107299416468302) false = box30328_27_gram521_left := by decide +kernel

private def box30328_27_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram521_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram521_right : Option (Grid 12) := box30328_27_gram521_rightRows.map Grid.ofRows
private theorem box30328_27_gram521_right_eq : splitChild? row30328Orientation.signs box30328_27_gram521_run0 0 0 0 7 (107299416468302) true = box30328_27_gram521_right := by decide +kernel

private def box30328_27_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram521_left.bind (run row30328Orientation.signs 11 0x82a0a8b7807387b063708073a853607287b072a05370))).map Grid.toRows)
private def box30328_27_gram522_run0 : Option (Grid 12) := box30328_27_gram522_run0Rows.map Grid.ofRows
private theorem box30328_27_gram522_run0_eq : (box30328_27_gram521_left.bind (run row30328Orientation.signs 11 0x82a0a8b7807387b063708073a853607287b072a05370)) = box30328_27_gram522_run0 := by decide +kernel

private theorem box30328_27_gram522_run : box30328_27_gram521_left.bind (run row30328Orientation.signs 11 0x82a0a8b7807387b063708073a853607287b072a05370) = box30328_27_gram522_run0 :=
  box30328_27_gram522_run0_eq

private def box30328_27_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram522_run0 0 0 5 7 (-158351945938245) false).map Grid.toRows)
private def box30328_27_gram522_left : Option (Grid 12) := box30328_27_gram522_leftRows.map Grid.ofRows
private theorem box30328_27_gram522_left_eq : splitChild? row30328Orientation.signs box30328_27_gram522_run0 0 0 5 7 (-158351945938245) false = box30328_27_gram522_left := by decide +kernel

private def box30328_27_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram522_run0 0 0 5 7 (-158351945938245) true).map Grid.toRows)
private def box30328_27_gram522_right : Option (Grid 12) := box30328_27_gram522_rightRows.map Grid.ofRows
private theorem box30328_27_gram522_right_eq : splitChild? row30328Orientation.signs box30328_27_gram522_run0 0 0 5 7 (-158351945938245) true = box30328_27_gram522_right := by decide +kernel

private def box30328_27_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram522_left.bind (run row30328Orientation.signs 32 0x20656583607386535382605285326532637076305310321063b860b882b6807386538253657260728762b0528052b3703270317063b831b782b672b5b3a571a5ba75b275b07565a3867387538253a372b352b052b2715370327072507150))).map Grid.toRows)
private def box30328_27_gram523_run0 : Option (Grid 12) := box30328_27_gram523_run0Rows.map Grid.ofRows
private theorem box30328_27_gram523_run0_eq : (box30328_27_gram522_left.bind (run row30328Orientation.signs 32 0x20656583607386535382605285326532637076305310321063b860b882b6807386538253657260728762b0528052b3703270317063b831b782b672b5b3a571a5ba75b275b07565a3867387538253a372b352b052b2715370327072507150)) = box30328_27_gram523_run0 := by decide +kernel

private def box30328_27_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram523_run0.bind (run row30328Orientation.signs 15 0x20656583607386535382605285326532637076305310321063b860b882b6))).map Grid.toRows)
private def box30328_27_gram523_run32 : Option (Grid 12) := box30328_27_gram523_run32Rows.map Grid.ofRows
private theorem box30328_27_gram523_run32_eq : (box30328_27_gram523_run0.bind (run row30328Orientation.signs 15 0x20656583607386535382605285326532637076305310321063b860b882b6)) = box30328_27_gram523_run32 := by decide +kernel

private theorem box30328_27_gram523_run : box30328_27_gram522_left.bind (run row30328Orientation.signs 47 0x20656583607386535382605285326532637076305310321063b860b882b6807386538253657260728762b0528052b3703270317063b831b782b672b5b3a571a5ba75b275b07565a3867387538253a372b352b052b2715370327072507150) = box30328_27_gram523_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x20656583607386535382605285326532637076305310321063b860b882b6807386538253657260728762b0528052b3703270317063b831b782b672b5b3a571a5ba75b275b07565a3867387538253a372b352b052b2715370327072507150 box30328_27_gram523_run0_eq (box30328_27_gram523_run32_eq)

def box30328_27_gram523 : Tree 12 := .close 47 0x20656583607386535382605285326532637076305310321063b860b882b6807386538253657260728762b0528052b3703270317063b831b782b672b5b3a571a5ba75b275b07565a3867387538253a372b352b052b2715370327072507150
private theorem box30328_27_gram523_checked : box30328_27_gram523.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram522_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram523_run (by decide +kernel)

private def box30328_27_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram522_right.bind (run row30328Orientation.signs 32 0x8073805282b6876586536572653263b8b3a586738753825365a2b3105310321063b886a082a063703170b310a0b5b1a58073a67231726072b052a05187b0a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75a875))).map Grid.toRows)
private def box30328_27_gram524_run0 : Option (Grid 12) := box30328_27_gram524_run0Rows.map Grid.ofRows
private theorem box30328_27_gram524_run0_eq : (box30328_27_gram522_right.bind (run row30328Orientation.signs 32 0x8073805282b6876586536572653263b8b3a586738753825365a2b3105310321063b886a082a063703170b310a0b5b1a58073a67231726072b052a05187b0a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75a875)) = box30328_27_gram524_run0 := by decide +kernel

private def box30328_27_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram524_run0.bind (run row30328Orientation.signs 13 0x8073805282b6876586536572653263b8b3a586738753825365a2))).map Grid.toRows)
private def box30328_27_gram524_run32 : Option (Grid 12) := box30328_27_gram524_run32Rows.map Grid.ofRows
private theorem box30328_27_gram524_run32_eq : (box30328_27_gram524_run0.bind (run row30328Orientation.signs 13 0x8073805282b6876586536572653263b8b3a586738753825365a2)) = box30328_27_gram524_run32 := by decide +kernel

private theorem box30328_27_gram524_run : box30328_27_gram522_right.bind (run row30328Orientation.signs 45 0x8073805282b6876586536572653263b8b3a586738753825365a2b3105310321063b886a082a063703170b310a0b5b1a58073a67231726072b052a05187b0a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75a875) = box30328_27_gram524_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x8073805282b6876586536572653263b8b3a586738753825365a2b3105310321063b886a082a063703170b310a0b5b1a58073a67231726072b052a05187b0a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75a875 box30328_27_gram524_run0_eq (box30328_27_gram524_run32_eq)

def box30328_27_gram524 : Tree 12 := .close 45 0x8073805282b6876586536572653263b8b3a586738753825365a2b3105310321063b886a082a063703170b310a0b5b1a58073a67231726072b052a05187b0a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75a875
private theorem box30328_27_gram524_checked : box30328_27_gram524.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram522_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram524_run (by decide +kernel)

def box30328_27_gram522 : Tree 12 := .split 11 0x82a0a8b7807387b063708073a853607287b072a05370 5 7 (-158351945938245) box30328_27_gram523 box30328_27_gram524
private theorem box30328_27_gram522_checked : box30328_27_gram522.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram521_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram522_run box30328_27_gram522_left_eq box30328_27_gram522_right_eq box30328_27_gram523_checked box30328_27_gram524_checked

private def box30328_27_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram521_right.bind (run row30328Orientation.signs 21 0x80738052857087508730805282b686a082508230a0738073a8538753a672a37260725370327072507230))).map Grid.toRows)
private def box30328_27_gram525_run0 : Option (Grid 12) := box30328_27_gram525_run0Rows.map Grid.ofRows
private theorem box30328_27_gram525_run0_eq : (box30328_27_gram521_right.bind (run row30328Orientation.signs 21 0x80738052857087508730805282b686a082508230a0738073a8538753a672a37260725370327072507230)) = box30328_27_gram525_run0 := by decide +kernel

private theorem box30328_27_gram525_run : box30328_27_gram521_right.bind (run row30328Orientation.signs 21 0x80738052857087508730805282b686a082508230a0738073a8538753a672a37260725370327072507230) = box30328_27_gram525_run0 :=
  box30328_27_gram525_run0_eq

def box30328_27_gram525 : Tree 12 := .close 21 0x80738052857087508730805282b686a082508230a0738073a8538753a672a37260725370327072507230
private theorem box30328_27_gram525_checked : box30328_27_gram525.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram521_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram525_run (by decide +kernel)

def box30328_27_gram521 : Tree 12 := .split 21 0xa8b772b5b0a5b052a051a1b0b2a08230a0b58073b052a05187b0a1b0b2a0a0b56372b052327072502150 0 7 (107299416468302) box30328_27_gram522 box30328_27_gram525
private theorem box30328_27_gram521_checked : box30328_27_gram521.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram520_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram521_run box30328_27_gram521_left_eq box30328_27_gram521_right_eq box30328_27_gram522_checked box30328_27_gram525_checked

private def box30328_27_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram520_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram526_run0 : Option (Grid 12) := box30328_27_gram526_run0Rows.map Grid.ofRows
private theorem box30328_27_gram526_run0_eq : (box30328_27_gram520_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram526_run0 := by decide +kernel

private theorem box30328_27_gram526_run : box30328_27_gram520_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram526_run0 :=
  box30328_27_gram526_run0_eq

def box30328_27_gram526 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram526_checked : box30328_27_gram526.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram520_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram526_run (by decide +kernel)

def box30328_27_gram520 : Tree 12 := .split 6 0x72b5b2a0a0b5b0a5ba75b075 0 5 (175073129379815) box30328_27_gram521 box30328_27_gram526
private theorem box30328_27_gram520_checked : box30328_27_gram520.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram519_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram520_run box30328_27_gram520_left_eq box30328_27_gram520_right_eq box30328_27_gram521_checked box30328_27_gram526_checked

private def box30328_27_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram519_right.bind (run row30328Orientation.signs 4 0x65a7a0b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram527_run0 : Option (Grid 12) := box30328_27_gram527_run0Rows.map Grid.ofRows
private theorem box30328_27_gram527_run0_eq : (box30328_27_gram519_right.bind (run row30328Orientation.signs 4 0x65a7a0b5b2a5ba75)) = box30328_27_gram527_run0 := by decide +kernel

private theorem box30328_27_gram527_run : box30328_27_gram519_right.bind (run row30328Orientation.signs 4 0x65a7a0b5b2a5ba75) = box30328_27_gram527_run0 :=
  box30328_27_gram527_run0_eq

private def box30328_27_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram527_run0 0 0 0 5 (175073129379815) false).map Grid.toRows)
private def box30328_27_gram527_left : Option (Grid 12) := box30328_27_gram527_leftRows.map Grid.ofRows
private theorem box30328_27_gram527_left_eq : splitChild? row30328Orientation.signs box30328_27_gram527_run0 0 0 0 5 (175073129379815) false = box30328_27_gram527_left := by decide +kernel

private def box30328_27_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram527_run0 0 0 0 5 (175073129379815) true).map Grid.toRows)
private def box30328_27_gram527_right : Option (Grid 12) := box30328_27_gram527_rightRows.map Grid.ofRows
private theorem box30328_27_gram527_right_eq : splitChild? row30328Orientation.signs box30328_27_gram527_run0 0 0 0 5 (175073129379815) true = box30328_27_gram527_right := by decide +kernel

private def box30328_27_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram527_left.bind (run row30328Orientation.signs 16 0x72b5a0b571a5b052a1b0b2a0b052b2a0a0b5b0a5b052b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_27_gram528_run0 : Option (Grid 12) := box30328_27_gram528_run0Rows.map Grid.ofRows
private theorem box30328_27_gram528_run0_eq : (box30328_27_gram527_left.bind (run row30328Orientation.signs 16 0x72b5a0b571a5b052a1b0b2a0b052b2a0a0b5b0a5b052b2a0a0b5b0a5b0522150)) = box30328_27_gram528_run0 := by decide +kernel

private theorem box30328_27_gram528_run : box30328_27_gram527_left.bind (run row30328Orientation.signs 16 0x72b5a0b571a5b052a1b0b2a0b052b2a0a0b5b0a5b052b2a0a0b5b0a5b0522150) = box30328_27_gram528_run0 :=
  box30328_27_gram528_run0_eq

private def box30328_27_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram528_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram528_left : Option (Grid 12) := box30328_27_gram528_leftRows.map Grid.ofRows
private theorem box30328_27_gram528_left_eq : splitChild? row30328Orientation.signs box30328_27_gram528_run0 0 0 0 7 (107299416468302) false = box30328_27_gram528_left := by decide +kernel

private def box30328_27_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram528_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram528_right : Option (Grid 12) := box30328_27_gram528_rightRows.map Grid.ofRows
private theorem box30328_27_gram528_right_eq : splitChild? row30328Orientation.signs box30328_27_gram528_run0 0 0 0 7 (107299416468302) true = box30328_27_gram528_right := by decide +kernel

private def box30328_27_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram528_left.bind (run row30328Orientation.signs 9 0xa1b0b2a0a0b5a6726372b052b2a032707210))).map Grid.toRows)
private def box30328_27_gram529_run0 : Option (Grid 12) := box30328_27_gram529_run0Rows.map Grid.ofRows
private theorem box30328_27_gram529_run0_eq : (box30328_27_gram528_left.bind (run row30328Orientation.signs 9 0xa1b0b2a0a0b5a6726372b052b2a032707210)) = box30328_27_gram529_run0 := by decide +kernel

private theorem box30328_27_gram529_run : box30328_27_gram528_left.bind (run row30328Orientation.signs 9 0xa1b0b2a0a0b5a6726372b052b2a032707210) = box30328_27_gram529_run0 :=
  box30328_27_gram529_run0_eq

private def box30328_27_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram529_run0 0 0 5 7 (-138108729979313) false).map Grid.toRows)
private def box30328_27_gram529_left : Option (Grid 12) := box30328_27_gram529_leftRows.map Grid.ofRows
private theorem box30328_27_gram529_left_eq : splitChild? row30328Orientation.signs box30328_27_gram529_run0 0 0 5 7 (-138108729979313) false = box30328_27_gram529_left := by decide +kernel

private def box30328_27_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram529_run0 0 0 5 7 (-138108729979313) true).map Grid.toRows)
private def box30328_27_gram529_right : Option (Grid 12) := box30328_27_gram529_rightRows.map Grid.ofRows
private theorem box30328_27_gram529_right_eq : splitChild? row30328Orientation.signs box30328_27_gram529_run0 0 0 5 7 (-138108729979313) true = box30328_27_gram529_right := by decide +kernel

private def box30328_27_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram529_left.bind (run row30328Orientation.signs 32 0x76535382652063b882b6607386538253653263b88673827387536370b3105310321063b8b1a5a17586736072b052b07187b071b0b2a072a063703170b31063b8a2b5b1a571a5b0a58675a1758073b3a26572a37231726072b052a05187b0a1b0b2a0327071207210b3a7a2b572b5a0b5b1a571a5b052a1b0b2a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_27_gram530_run0 : Option (Grid 12) := box30328_27_gram530_run0Rows.map Grid.ofRows
private theorem box30328_27_gram530_run0_eq : (box30328_27_gram529_left.bind (run row30328Orientation.signs 32 0x76535382652063b882b6607386538253653263b88673827387536370b3105310321063b8b1a5a17586736072b052b07187b071b0b2a072a063703170b31063b8a2b5b1a571a5b0a58675a1758073b3a26572a37231726072b052a05187b0a1b0b2a0327071207210b3a7a2b572b5a0b5b1a571a5b052a1b0b2a0a0b5b0a5ba75)) = box30328_27_gram530_run0 := by decide +kernel

private def box30328_27_gram530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram530_run0.bind (run row30328Orientation.signs 32 0x76535382652063b882b6607386538253653263b88673827387536370b3105310321063b8b1a5a17586736072b052b07187b071b0b2a072a063703170b31063b8))).map Grid.toRows)
private def box30328_27_gram530_run32 : Option (Grid 12) := box30328_27_gram530_run32Rows.map Grid.ofRows
private theorem box30328_27_gram530_run32_eq : (box30328_27_gram530_run0.bind (run row30328Orientation.signs 32 0x76535382652063b882b6607386538253653263b88673827387536370b3105310321063b8b1a5a17586736072b052b07187b071b0b2a072a063703170b31063b8)) = box30328_27_gram530_run32 := by decide +kernel

private theorem box30328_27_gram530_run : box30328_27_gram529_left.bind (run row30328Orientation.signs 64 0x76535382652063b882b6607386538253653263b88673827387536370b3105310321063b8b1a5a17586736072b052b07187b071b0b2a072a063703170b31063b8a2b5b1a571a5b0a58675a1758073b3a26572a37231726072b052a05187b0a1b0b2a0327071207210b3a7a2b572b5a0b5b1a571a5b052a1b0b2a0a0b5b0a5ba75) = box30328_27_gram530_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x76535382652063b882b6607386538253653263b88673827387536370b3105310321063b8b1a5a17586736072b052b07187b071b0b2a072a063703170b31063b8a2b5b1a571a5b0a58675a1758073b3a26572a37231726072b052a05187b0a1b0b2a0327071207210b3a7a2b572b5a0b5b1a571a5b052a1b0b2a0a0b5b0a5ba75 box30328_27_gram530_run0_eq (box30328_27_gram530_run32_eq)

def box30328_27_gram530 : Tree 12 := .close 64 0x76535382652063b882b6607386538253653263b88673827387536370b3105310321063b8b1a5a17586736072b052b07187b071b0b2a072a063703170b31063b8a2b5b1a571a5b0a58675a1758073b3a26572a37231726072b052a05187b0a1b0b2a0327071207210b3a7a2b572b5a0b5b1a571a5b052a1b0b2a0a0b5b0a5ba75
private theorem box30328_27_gram530_checked : box30328_27_gram530.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram529_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram530_run (by decide +kernel)

private def box30328_27_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram529_right.bind (run row30328Orientation.signs 32 0x632032a8a8b7a3b782b6a2b5b27587656073726386536532b370b3105310321063b88673b052b07171b063703170b31063b8b0a7b1a571a58675b275a1758765b3a26572a37231726072b052a051327071207210a1b7a2b572b5b1a571a5b275a17272a0712065b7b3a7b2a6a2b572b5a0b571a5ba75))).map Grid.toRows)
private def box30328_27_gram531_run0 : Option (Grid 12) := box30328_27_gram531_run0Rows.map Grid.ofRows
private theorem box30328_27_gram531_run0_eq : (box30328_27_gram529_right.bind (run row30328Orientation.signs 32 0x632032a8a8b7a3b782b6a2b5b27587656073726386536532b370b3105310321063b88673b052b07171b063703170b31063b8b0a7b1a571a58675b275a1758765b3a26572a37231726072b052a051327071207210a1b7a2b572b5b1a571a5b275a17272a0712065b7b3a7b2a6a2b572b5a0b571a5ba75)) = box30328_27_gram531_run0 := by decide +kernel

private def box30328_27_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram531_run0.bind (run row30328Orientation.signs 27 0x632032a8a8b7a3b782b6a2b5b27587656073726386536532b370b3105310321063b88673b052b07171b063703170b31063b8b0a7b1a5))).map Grid.toRows)
private def box30328_27_gram531_run32 : Option (Grid 12) := box30328_27_gram531_run32Rows.map Grid.ofRows
private theorem box30328_27_gram531_run32_eq : (box30328_27_gram531_run0.bind (run row30328Orientation.signs 27 0x632032a8a8b7a3b782b6a2b5b27587656073726386536532b370b3105310321063b88673b052b07171b063703170b31063b8b0a7b1a5)) = box30328_27_gram531_run32 := by decide +kernel

private theorem box30328_27_gram531_run : box30328_27_gram529_right.bind (run row30328Orientation.signs 59 0x632032a8a8b7a3b782b6a2b5b27587656073726386536532b370b3105310321063b88673b052b07171b063703170b31063b8b0a7b1a571a58675b275a1758765b3a26572a37231726072b052a051327071207210a1b7a2b572b5b1a571a5b275a17272a0712065b7b3a7b2a6a2b572b5a0b571a5ba75) = box30328_27_gram531_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x632032a8a8b7a3b782b6a2b5b27587656073726386536532b370b3105310321063b88673b052b07171b063703170b31063b8b0a7b1a571a58675b275a1758765b3a26572a37231726072b052a051327071207210a1b7a2b572b5b1a571a5b275a17272a0712065b7b3a7b2a6a2b572b5a0b571a5ba75 box30328_27_gram531_run0_eq (box30328_27_gram531_run32_eq)

def box30328_27_gram531 : Tree 12 := .close 59 0x632032a8a8b7a3b782b6a2b5b27587656073726386536532b370b3105310321063b88673b052b07171b063703170b31063b8b0a7b1a571a58675b275a1758765b3a26572a37231726072b052a051327071207210a1b7a2b572b5b1a571a5b275a17272a0712065b7b3a7b2a6a2b572b5a0b571a5ba75
private theorem box30328_27_gram531_checked : box30328_27_gram531.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram529_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram531_run (by decide +kernel)

def box30328_27_gram529 : Tree 12 := .split 9 0xa1b0b2a0a0b5a6726372b052b2a032707210 5 7 (-138108729979313) box30328_27_gram530 box30328_27_gram531
private theorem box30328_27_gram529_checked : box30328_27_gram529.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram528_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram529_run box30328_27_gram529_left_eq box30328_27_gram529_right_eq box30328_27_gram530_checked box30328_27_gram531_checked

private def box30328_27_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram528_right.bind (run row30328Orientation.signs 32 0x72a06370a2b5a0b571a563a2a672a37231726072b052a1b0b2a072a032a07130a2b5a0b5b1a571a5a3723172b052a1b0b2a072a032a0713071a5b0a5a372a2b572b5a0b53172b052a1b0b2a072a032a0a370a0b5b0a5a0736372327071507230))).map Grid.toRows)
private def box30328_27_gram532_run0 : Option (Grid 12) := box30328_27_gram532_run0Rows.map Grid.ofRows
private theorem box30328_27_gram532_run0_eq : (box30328_27_gram528_right.bind (run row30328Orientation.signs 32 0x72a06370a2b5a0b571a563a2a672a37231726072b052a1b0b2a072a032a07130a2b5a0b5b1a571a5a3723172b052a1b0b2a072a032a0713071a5b0a5a372a2b572b5a0b53172b052a1b0b2a072a032a0a370a0b5b0a5a0736372327071507230)) = box30328_27_gram532_run0 := by decide +kernel

private def box30328_27_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram532_run0.bind (run row30328Orientation.signs 16 0x72a06370a2b5a0b571a563a2a672a37231726072b052a1b0b2a072a032a07130))).map Grid.toRows)
private def box30328_27_gram532_run32 : Option (Grid 12) := box30328_27_gram532_run32Rows.map Grid.ofRows
private theorem box30328_27_gram532_run32_eq : (box30328_27_gram532_run0.bind (run row30328Orientation.signs 16 0x72a06370a2b5a0b571a563a2a672a37231726072b052a1b0b2a072a032a07130)) = box30328_27_gram532_run32 := by decide +kernel

private theorem box30328_27_gram532_run : box30328_27_gram528_right.bind (run row30328Orientation.signs 48 0x72a06370a2b5a0b571a563a2a672a37231726072b052a1b0b2a072a032a07130a2b5a0b5b1a571a5a3723172b052a1b0b2a072a032a0713071a5b0a5a372a2b572b5a0b53172b052a1b0b2a072a032a0a370a0b5b0a5a0736372327071507230) = box30328_27_gram532_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x72a06370a2b5a0b571a563a2a672a37231726072b052a1b0b2a072a032a07130a2b5a0b5b1a571a5a3723172b052a1b0b2a072a032a0713071a5b0a5a372a2b572b5a0b53172b052a1b0b2a072a032a0a370a0b5b0a5a0736372327071507230 box30328_27_gram532_run0_eq (box30328_27_gram532_run32_eq)

private def box30328_27_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram532_run32 0 0 5 7 (-138108729979313) false).map Grid.toRows)
private def box30328_27_gram532_left : Option (Grid 12) := box30328_27_gram532_leftRows.map Grid.ofRows
private theorem box30328_27_gram532_left_eq : splitChild? row30328Orientation.signs box30328_27_gram532_run32 0 0 5 7 (-138108729979313) false = box30328_27_gram532_left := by decide +kernel

private def box30328_27_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram532_run32 0 0 5 7 (-138108729979313) true).map Grid.toRows)
private def box30328_27_gram532_right : Option (Grid 12) := box30328_27_gram532_rightRows.map Grid.ofRows
private theorem box30328_27_gram532_right_eq : splitChild? row30328Orientation.signs box30328_27_gram532_run32 0 0 5 7 (-138108729979313) true = box30328_27_gram532_right := by decide +kernel

private def box30328_27_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram532_left.bind (run row30328Orientation.signs 32 0x652065878765607360528732653272a032a0873063b8a3b782b6a2b5867380738753825365728052b2a082a0b310531063b8a8b782b6a2b5b1a586738073b05287b0a1b031707130b31063b8b3a772b5a0b5b1a571a5b0a5ba75b2758673807387533172b3a032a053707130))).map Grid.toRows)
private def box30328_27_gram533_run0 : Option (Grid 12) := box30328_27_gram533_run0Rows.map Grid.ofRows
private theorem box30328_27_gram533_run0_eq : (box30328_27_gram532_left.bind (run row30328Orientation.signs 32 0x652065878765607360528732653272a032a0873063b8a3b782b6a2b5867380738753825365728052b2a082a0b310531063b8a8b782b6a2b5b1a586738073b05287b0a1b031707130b31063b8b3a772b5a0b5b1a571a5b0a5ba75b2758673807387533172b3a032a053707130)) = box30328_27_gram533_run0 := by decide +kernel

private def box30328_27_gram533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram533_run0.bind (run row30328Orientation.signs 22 0x652065878765607360528732653272a032a0873063b8a3b782b6a2b5867380738753825365728052b2a082a0))).map Grid.toRows)
private def box30328_27_gram533_run32 : Option (Grid 12) := box30328_27_gram533_run32Rows.map Grid.ofRows
private theorem box30328_27_gram533_run32_eq : (box30328_27_gram533_run0.bind (run row30328Orientation.signs 22 0x652065878765607360528732653272a032a0873063b8a3b782b6a2b5867380738753825365728052b2a082a0)) = box30328_27_gram533_run32 := by decide +kernel

private theorem box30328_27_gram533_run : box30328_27_gram532_left.bind (run row30328Orientation.signs 54 0x652065878765607360528732653272a032a0873063b8a3b782b6a2b5867380738753825365728052b2a082a0b310531063b8a8b782b6a2b5b1a586738073b05287b0a1b031707130b31063b8b3a772b5a0b5b1a571a5b0a5ba75b2758673807387533172b3a032a053707130) = box30328_27_gram533_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x652065878765607360528732653272a032a0873063b8a3b782b6a2b5867380738753825365728052b2a082a0b310531063b8a8b782b6a2b5b1a586738073b05287b0a1b031707130b31063b8b3a772b5a0b5b1a571a5b0a5ba75b2758673807387533172b3a032a053707130 box30328_27_gram533_run0_eq (box30328_27_gram533_run32_eq)

def box30328_27_gram533 : Tree 12 := .close 54 0x652065878765607360528732653272a032a0873063b8a3b782b6a2b5867380738753825365728052b2a082a0b310531063b8a8b782b6a2b5b1a586738073b05287b0a1b031707130b31063b8b3a772b5a0b5b1a571a5b0a5ba75b2758673807387533172b3a032a053707130
private theorem box30328_27_gram533_checked : box30328_27_gram533.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram532_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram533_run (by decide +kernel)

private def box30328_27_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram532_right.bind (run row30328Orientation.signs 32 0x8752873282a032707260763063b8a8b782b687658073607386536520b310531063b8876586736073657260723170b31063b8b3a772b5a0b5b1a571a5b0a5ba758675a175876565723172b3a032a07130))).map Grid.toRows)
private def box30328_27_gram534_run0 : Option (Grid 12) := box30328_27_gram534_run0Rows.map Grid.ofRows
private theorem box30328_27_gram534_run0_eq : (box30328_27_gram532_right.bind (run row30328Orientation.signs 32 0x8752873282a032707260763063b8a8b782b687658073607386536520b310531063b8876586736073657260723170b31063b8b3a772b5a0b5b1a571a5b0a5ba758675a175876565723172b3a032a07130)) = box30328_27_gram534_run0 := by decide +kernel

private def box30328_27_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram534_run0.bind (run row30328Orientation.signs 8 0x8752873282a032707260763063b8a8b7))).map Grid.toRows)
private def box30328_27_gram534_run32 : Option (Grid 12) := box30328_27_gram534_run32Rows.map Grid.ofRows
private theorem box30328_27_gram534_run32_eq : (box30328_27_gram534_run0.bind (run row30328Orientation.signs 8 0x8752873282a032707260763063b8a8b7)) = box30328_27_gram534_run32 := by decide +kernel

private theorem box30328_27_gram534_run : box30328_27_gram532_right.bind (run row30328Orientation.signs 40 0x8752873282a032707260763063b8a8b782b687658073607386536520b310531063b8876586736073657260723170b31063b8b3a772b5a0b5b1a571a5b0a5ba758675a175876565723172b3a032a07130) = box30328_27_gram534_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x8752873282a032707260763063b8a8b782b687658073607386536520b310531063b8876586736073657260723170b31063b8b3a772b5a0b5b1a571a5b0a5ba758675a175876565723172b3a032a07130 box30328_27_gram534_run0_eq (box30328_27_gram534_run32_eq)

def box30328_27_gram534 : Tree 12 := .close 40 0x8752873282a032707260763063b8a8b782b687658073607386536520b310531063b8876586736073657260723170b31063b8b3a772b5a0b5b1a571a5b0a5ba758675a175876565723172b3a032a07130
private theorem box30328_27_gram534_checked : box30328_27_gram534.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram532_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram534_run (by decide +kernel)

def box30328_27_gram532 : Tree 12 := .split 48 0x72a06370a2b5a0b571a563a2a672a37231726072b052a1b0b2a072a032a07130a2b5a0b5b1a571a5a3723172b052a1b0b2a072a032a0713071a5b0a5a372a2b572b5a0b53172b052a1b0b2a072a032a0a370a0b5b0a5a0736372327071507230 5 7 (-138108729979313) box30328_27_gram533 box30328_27_gram534
private theorem box30328_27_gram532_checked : box30328_27_gram532.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram528_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram532_run box30328_27_gram532_left_eq box30328_27_gram532_right_eq box30328_27_gram533_checked box30328_27_gram534_checked

def box30328_27_gram528 : Tree 12 := .split 16 0x72b5a0b571a5b052a1b0b2a0b052b2a0a0b5b0a5b052b2a0a0b5b0a5b0522150 0 7 (107299416468302) box30328_27_gram529 box30328_27_gram532
private theorem box30328_27_gram528_checked : box30328_27_gram528.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram527_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram528_run box30328_27_gram528_left_eq box30328_27_gram528_right_eq box30328_27_gram529_checked box30328_27_gram532_checked

private def box30328_27_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram527_right.bind (run row30328Orientation.signs 32 0xb1a563a2b052a1b0b2a0a2b5a0b5b1a571a5b0a58073b05287b0a1b0b2a0b3a7a2b5a0b5b1a5b0a56372b052a1b0b2a03270a2b572b5a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_27_gram535_run0 : Option (Grid 12) := box30328_27_gram535_run0Rows.map Grid.ofRows
private theorem box30328_27_gram535_run0_eq : (box30328_27_gram527_right.bind (run row30328Orientation.signs 32 0xb1a563a2b052a1b0b2a0a2b5a0b5b1a571a5b0a58073b05287b0a1b0b2a0b3a7a2b5a0b5b1a5b0a56372b052a1b0b2a03270a2b572b5a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b0522150)) = box30328_27_gram535_run0 := by decide +kernel

private def box30328_27_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram535_run0.bind (run row30328Orientation.signs 6 0xb1a563a2b052a1b0b2a0a2b5))).map Grid.toRows)
private def box30328_27_gram535_run32 : Option (Grid 12) := box30328_27_gram535_run32Rows.map Grid.ofRows
private theorem box30328_27_gram535_run32_eq : (box30328_27_gram535_run0.bind (run row30328Orientation.signs 6 0xb1a563a2b052a1b0b2a0a2b5)) = box30328_27_gram535_run32 := by decide +kernel

private theorem box30328_27_gram535_run : box30328_27_gram527_right.bind (run row30328Orientation.signs 38 0xb1a563a2b052a1b0b2a0a2b5a0b5b1a571a5b0a58073b05287b0a1b0b2a0b3a7a2b5a0b5b1a5b0a56372b052a1b0b2a03270a2b572b5a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b0522150) = box30328_27_gram535_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0xb1a563a2b052a1b0b2a0a2b5a0b5b1a571a5b0a58073b05287b0a1b0b2a0b3a7a2b5a0b5b1a5b0a56372b052a1b0b2a03270a2b572b5a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b0522150 box30328_27_gram535_run0_eq (box30328_27_gram535_run32_eq)

private def box30328_27_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram535_run32 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram535_left : Option (Grid 12) := box30328_27_gram535_leftRows.map Grid.ofRows
private theorem box30328_27_gram535_left_eq : splitChild? row30328Orientation.signs box30328_27_gram535_run32 0 0 0 7 (107299416468302) false = box30328_27_gram535_left := by decide +kernel

private def box30328_27_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram535_run32 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram535_right : Option (Grid 12) := box30328_27_gram535_rightRows.map Grid.ofRows
private theorem box30328_27_gram535_right_eq : splitChild? row30328Orientation.signs box30328_27_gram535_run32 0 0 0 7 (107299416468302) true = box30328_27_gram535_right := by decide +kernel

private def box30328_27_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram535_left.bind (run row30328Orientation.signs 16 0xb3103172713031727130317271303172713031727130317263703270607272a0))).map Grid.toRows)
private def box30328_27_gram536_run0 : Option (Grid 12) := box30328_27_gram536_run0Rows.map Grid.ofRows
private theorem box30328_27_gram536_run0_eq : (box30328_27_gram535_left.bind (run row30328Orientation.signs 16 0xb3103172713031727130317271303172713031727130317263703270607272a0)) = box30328_27_gram536_run0 := by decide +kernel

private theorem box30328_27_gram536_run : box30328_27_gram535_left.bind (run row30328Orientation.signs 16 0xb3103172713031727130317271303172713031727130317263703270607272a0) = box30328_27_gram536_run0 :=
  box30328_27_gram536_run0_eq

private def box30328_27_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram536_run0 0 0 5 7 (-138108729979313) false).map Grid.toRows)
private def box30328_27_gram536_left : Option (Grid 12) := box30328_27_gram536_leftRows.map Grid.ofRows
private theorem box30328_27_gram536_left_eq : splitChild? row30328Orientation.signs box30328_27_gram536_run0 0 0 5 7 (-138108729979313) false = box30328_27_gram536_left := by decide +kernel

private def box30328_27_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram536_run0 0 0 5 7 (-138108729979313) true).map Grid.toRows)
private def box30328_27_gram536_right : Option (Grid 12) := box30328_27_gram536_rightRows.map Grid.ofRows
private theorem box30328_27_gram536_right_eq : splitChild? row30328Orientation.signs box30328_27_gram536_run0 0 0 5 7 (-138108729979313) true = box30328_27_gram536_right := by decide +kernel

private def box30328_27_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram536_left.bind (run row30328Orientation.signs 32 0x20767685728586756073876372637063605263707630652063b86587b3a58675876560738732653282a072a08730b3105310321063b882b6a2b5a0b5b1a58673a8536572a3726072b0528052a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b571a5b0a5ba758673875353707150))).map Grid.toRows)
private def box30328_27_gram537_run0 : Option (Grid 12) := box30328_27_gram537_run0Rows.map Grid.ofRows
private theorem box30328_27_gram537_run0_eq : (box30328_27_gram536_left.bind (run row30328Orientation.signs 32 0x20767685728586756073876372637063605263707630652063b86587b3a58675876560738732653282a072a08730b3105310321063b882b6a2b5a0b5b1a58673a8536572a3726072b0528052a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b571a5b0a5ba758673875353707150)) = box30328_27_gram537_run0 := by decide +kernel

private def box30328_27_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram537_run0.bind (run row30328Orientation.signs 32 0x20767685728586756073876372637063605263707630652063b86587b3a58675876560738732653282a072a08730b3105310321063b882b6a2b5a0b5b1a58673a8536572a3726072b0528052a1b0b2a082a072a063703170))).map Grid.toRows)
private def box30328_27_gram537_run32 : Option (Grid 12) := box30328_27_gram537_run32Rows.map Grid.ofRows
private theorem box30328_27_gram537_run32_eq : (box30328_27_gram537_run0.bind (run row30328Orientation.signs 32 0x20767685728586756073876372637063605263707630652063b86587b3a58675876560738732653282a072a08730b3105310321063b882b6a2b5a0b5b1a58673a8536572a3726072b0528052a1b0b2a082a072a063703170)) = box30328_27_gram537_run32 := by decide +kernel

private def box30328_27_gram537_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram537_run32.bind (run row30328Orientation.signs 12 0x207676857285867560738763726370636052637076306520))).map Grid.toRows)
private def box30328_27_gram537_run64 : Option (Grid 12) := box30328_27_gram537_run64Rows.map Grid.ofRows
private theorem box30328_27_gram537_run64_eq : (box30328_27_gram537_run32.bind (run row30328Orientation.signs 12 0x207676857285867560738763726370636052637076306520)) = box30328_27_gram537_run64 := by decide +kernel

private theorem box30328_27_gram537_run : box30328_27_gram536_left.bind (run row30328Orientation.signs 76 0x20767685728586756073876372637063605263707630652063b86587b3a58675876560738732653282a072a08730b3105310321063b882b6a2b5a0b5b1a58673a8536572a3726072b0528052a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b571a5b0a5ba758673875353707150) = box30328_27_gram537_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x20767685728586756073876372637063605263707630652063b86587b3a58675876560738732653282a072a08730b3105310321063b882b6a2b5a0b5b1a58673a8536572a3726072b0528052a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b571a5b0a5ba758673875353707150 box30328_27_gram537_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x20767685728586756073876372637063605263707630652063b86587b3a58675876560738732653282a072a08730b3105310321063b882b6a2b5a0b5b1a58673a8536572a3726072b0528052a1b0b2a082a072a063703170 box30328_27_gram537_run32_eq (box30328_27_gram537_run64_eq))

def box30328_27_gram537 : Tree 12 := .close 76 0x20767685728586756073876372637063605263707630652063b86587b3a58675876560738732653282a072a08730b3105310321063b882b6a2b5a0b5b1a58673a8536572a3726072b0528052a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b571a5b0a5ba758673875353707150
private theorem box30328_27_gram537_checked : box30328_27_gram537.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram536_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram537_run (by decide +kernel)

private def box30328_27_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram536_right.bind (run row30328Orientation.signs 32 0x853282a0327072607620a8b782b680736073a8538753865365325310321063b8867363703170b31063b8b3a2a37231726072b05287b072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba758675b275a1756572))).map Grid.toRows)
private def box30328_27_gram538_run0 : Option (Grid 12) := box30328_27_gram538_run0Rows.map Grid.ofRows
private theorem box30328_27_gram538_run0_eq : (box30328_27_gram536_right.bind (run row30328Orientation.signs 32 0x853282a0327072607620a8b782b680736073a8538753865365325310321063b8867363703170b31063b8b3a2a37231726072b05287b072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba758675b275a1756572)) = box30328_27_gram538_run0 := by decide +kernel

private def box30328_27_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram538_run0.bind (run row30328Orientation.signs 9 0x853282a0327072607620a8b782b680736073))).map Grid.toRows)
private def box30328_27_gram538_run32 : Option (Grid 12) := box30328_27_gram538_run32Rows.map Grid.ofRows
private theorem box30328_27_gram538_run32_eq : (box30328_27_gram538_run0.bind (run row30328Orientation.signs 9 0x853282a0327072607620a8b782b680736073)) = box30328_27_gram538_run32 := by decide +kernel

private theorem box30328_27_gram538_run : box30328_27_gram536_right.bind (run row30328Orientation.signs 41 0x853282a0327072607620a8b782b680736073a8538753865365325310321063b8867363703170b31063b8b3a2a37231726072b05287b072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba758675b275a1756572) = box30328_27_gram538_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x853282a0327072607620a8b782b680736073a8538753865365325310321063b8867363703170b31063b8b3a2a37231726072b05287b072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba758675b275a1756572 box30328_27_gram538_run0_eq (box30328_27_gram538_run32_eq)

def box30328_27_gram538 : Tree 12 := .close 41 0x853282a0327072607620a8b782b680736073a8538753865365325310321063b8867363703170b31063b8b3a2a37231726072b05287b072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba758675b275a1756572
private theorem box30328_27_gram538_checked : box30328_27_gram538.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram536_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram538_run (by decide +kernel)

def box30328_27_gram536 : Tree 12 := .split 16 0xb3103172713031727130317271303172713031727130317263703270607272a0 5 7 (-138108729979313) box30328_27_gram537 box30328_27_gram538
private theorem box30328_27_gram536_checked : box30328_27_gram536.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram535_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram536_run box30328_27_gram536_left_eq box30328_27_gram536_right_eq box30328_27_gram537_checked box30328_27_gram538_checked

private def box30328_27_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram535_right.bind (run row30328Orientation.signs 32 0x6320328760877286827676857285867587658073653287b082a072a032a06370873063b882b6a2b5a0b5b3a5867380736073a853a372b052805287b0b2a082a072a032a06370b310531063b882b6a2b5a0b5b1a56572a3726072b0528052a1b086a0b2a082a072a032a031707130b310a8b782b6a2b5a0b5b1a58073a853a672a37231726072b05287b0a1b086a0b2a072a032a0a370a8b7b0a5a0738073a853a672a372607287b0537072507150))).map Grid.toRows)
private def box30328_27_gram539_run0 : Option (Grid 12) := box30328_27_gram539_run0Rows.map Grid.ofRows
private theorem box30328_27_gram539_run0_eq : (box30328_27_gram535_right.bind (run row30328Orientation.signs 32 0x6320328760877286827676857285867587658073653287b082a072a032a06370873063b882b6a2b5a0b5b3a5867380736073a853a372b052805287b0b2a082a072a032a06370b310531063b882b6a2b5a0b5b1a56572a3726072b0528052a1b086a0b2a082a072a032a031707130b310a8b782b6a2b5a0b5b1a58073a853a672a37231726072b05287b0a1b086a0b2a072a032a0a370a8b7b0a5a0738073a853a672a372607287b0537072507150)) = box30328_27_gram539_run0 := by decide +kernel

private def box30328_27_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram539_run0.bind (run row30328Orientation.signs 32 0x6320328760877286827676857285867587658073653287b082a072a032a06370873063b882b6a2b5a0b5b3a5867380736073a853a372b052805287b0b2a082a072a032a06370b310531063b882b6a2b5a0b5b1a56572a3726072b0528052a1b086a0b2a082a072a032a031707130))).map Grid.toRows)
private def box30328_27_gram539_run32 : Option (Grid 12) := box30328_27_gram539_run32Rows.map Grid.ofRows
private theorem box30328_27_gram539_run32_eq : (box30328_27_gram539_run0.bind (run row30328Orientation.signs 32 0x6320328760877286827676857285867587658073653287b082a072a032a06370873063b882b6a2b5a0b5b3a5867380736073a853a372b052805287b0b2a082a072a032a06370b310531063b882b6a2b5a0b5b1a56572a3726072b0528052a1b086a0b2a082a072a032a031707130)) = box30328_27_gram539_run32 := by decide +kernel

private def box30328_27_gram539_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram539_run32.bind (run row30328Orientation.signs 23 0x6320328760877286827676857285867587658073653287b082a072a032a06370873063b882b6a2b5a0b5b3a58673))).map Grid.toRows)
private def box30328_27_gram539_run64 : Option (Grid 12) := box30328_27_gram539_run64Rows.map Grid.ofRows
private theorem box30328_27_gram539_run64_eq : (box30328_27_gram539_run32.bind (run row30328Orientation.signs 23 0x6320328760877286827676857285867587658073653287b082a072a032a06370873063b882b6a2b5a0b5b3a58673)) = box30328_27_gram539_run64 := by decide +kernel

private theorem box30328_27_gram539_run : box30328_27_gram535_right.bind (run row30328Orientation.signs 87 0x6320328760877286827676857285867587658073653287b082a072a032a06370873063b882b6a2b5a0b5b3a5867380736073a853a372b052805287b0b2a082a072a032a06370b310531063b882b6a2b5a0b5b1a56572a3726072b0528052a1b086a0b2a082a072a032a031707130b310a8b782b6a2b5a0b5b1a58073a853a672a37231726072b05287b0a1b086a0b2a072a032a0a370a8b7b0a5a0738073a853a672a372607287b0537072507150) = box30328_27_gram539_run64 :=
  run_from_eq row30328Orientation.signs 32 55 0x6320328760877286827676857285867587658073653287b082a072a032a06370873063b882b6a2b5a0b5b3a5867380736073a853a372b052805287b0b2a082a072a032a06370b310531063b882b6a2b5a0b5b1a56572a3726072b0528052a1b086a0b2a082a072a032a031707130b310a8b782b6a2b5a0b5b1a58073a853a672a37231726072b05287b0a1b086a0b2a072a032a0a370a8b7b0a5a0738073a853a672a372607287b0537072507150 box30328_27_gram539_run0_eq (run_from_eq row30328Orientation.signs 32 23 0x6320328760877286827676857285867587658073653287b082a072a032a06370873063b882b6a2b5a0b5b3a5867380736073a853a372b052805287b0b2a082a072a032a06370b310531063b882b6a2b5a0b5b1a56572a3726072b0528052a1b086a0b2a082a072a032a031707130 box30328_27_gram539_run32_eq (box30328_27_gram539_run64_eq))

def box30328_27_gram539 : Tree 12 := .close 87 0x6320328760877286827676857285867587658073653287b082a072a032a06370873063b882b6a2b5a0b5b3a5867380736073a853a372b052805287b0b2a082a072a032a06370b310531063b882b6a2b5a0b5b1a56572a3726072b0528052a1b086a0b2a082a072a032a031707130b310a8b782b6a2b5a0b5b1a58073a853a672a37231726072b05287b0a1b086a0b2a072a032a0a370a8b7b0a5a0738073a853a672a372607287b0537072507150
private theorem box30328_27_gram539_checked : box30328_27_gram539.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram535_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram539_run (by decide +kernel)

def box30328_27_gram535 : Tree 12 := .split 38 0xb1a563a2b052a1b0b2a0a2b5a0b5b1a571a5b0a58073b05287b0a1b0b2a0b3a7a2b5a0b5b1a5b0a56372b052a1b0b2a03270a2b572b5a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b0522150 0 7 (107299416468302) box30328_27_gram536 box30328_27_gram539
private theorem box30328_27_gram535_checked : box30328_27_gram535.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram527_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram535_run box30328_27_gram535_left_eq box30328_27_gram535_right_eq box30328_27_gram536_checked box30328_27_gram539_checked

def box30328_27_gram527 : Tree 12 := .split 4 0x65a7a0b5b2a5ba75 0 5 (175073129379815) box30328_27_gram528 box30328_27_gram535
private theorem box30328_27_gram527_checked : box30328_27_gram527.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram519_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram527_run box30328_27_gram527_left_eq box30328_27_gram527_right_eq box30328_27_gram528_checked box30328_27_gram535_checked

def box30328_27_gram519 : Tree 12 := .split 1 0xa073 5 7 (-148230337958779) box30328_27_gram520 box30328_27_gram527
theorem box30328_27_gram519_checked : box30328_27_gram519.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram497_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram519_run box30328_27_gram519_left_eq box30328_27_gram519_right_eq box30328_27_gram520_checked box30328_27_gram527_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
