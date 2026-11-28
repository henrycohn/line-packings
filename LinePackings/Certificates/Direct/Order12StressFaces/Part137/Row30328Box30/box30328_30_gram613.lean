module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_30_gram613_run : box30328_30_gram612_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram612_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram612_left

private def box30328_30_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram612_left 0 0 0 5 (187059418728175) false).map Grid.toRows)
private def box30328_30_gram613_left : Option (Grid 12) := box30328_30_gram613_leftRows.map Grid.ofRows
private theorem box30328_30_gram613_left_eq : splitChild? row30328Orientation.signs box30328_30_gram612_left 0 0 0 5 (187059418728175) false = box30328_30_gram613_left := by decide +kernel

private def box30328_30_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram612_left 0 0 0 5 (187059418728175) true).map Grid.toRows)
private def box30328_30_gram613_right : Option (Grid 12) := box30328_30_gram613_rightRows.map Grid.ofRows
private theorem box30328_30_gram613_right_eq : splitChild? row30328Orientation.signs box30328_30_gram612_left 0 0 0 5 (187059418728175) true = box30328_30_gram613_right := by decide +kernel

private theorem box30328_30_gram614_run : box30328_30_gram613_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram613_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram613_left

private def box30328_30_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram613_left 0 0 0 7 (97240534856990) false).map Grid.toRows)
private def box30328_30_gram614_left : Option (Grid 12) := box30328_30_gram614_leftRows.map Grid.ofRows
private theorem box30328_30_gram614_left_eq : splitChild? row30328Orientation.signs box30328_30_gram613_left 0 0 0 7 (97240534856990) false = box30328_30_gram614_left := by decide +kernel

private def box30328_30_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram613_left 0 0 0 7 (97240534856990) true).map Grid.toRows)
private def box30328_30_gram614_right : Option (Grid 12) := box30328_30_gram614_rightRows.map Grid.ofRows
private theorem box30328_30_gram614_right_eq : splitChild? row30328Orientation.signs box30328_30_gram613_left 0 0 0 7 (97240534856990) true = box30328_30_gram614_right := by decide +kernel

private theorem box30328_30_gram615_run : box30328_30_gram614_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram614_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram614_left

private def box30328_30_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram614_left 0 0 5 7 (-189682446628139) false).map Grid.toRows)
private def box30328_30_gram615_left : Option (Grid 12) := box30328_30_gram615_leftRows.map Grid.ofRows
private theorem box30328_30_gram615_left_eq : splitChild? row30328Orientation.signs box30328_30_gram614_left 0 0 5 7 (-189682446628139) false = box30328_30_gram615_left := by decide +kernel

private def box30328_30_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram614_left 0 0 5 7 (-189682446628139) true).map Grid.toRows)
private def box30328_30_gram615_right : Option (Grid 12) := box30328_30_gram615_rightRows.map Grid.ofRows
private theorem box30328_30_gram615_right_eq : splitChild? row30328Orientation.signs box30328_30_gram614_left 0 0 5 7 (-189682446628139) true = box30328_30_gram615_right := by decide +kernel

private def box30328_30_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram615_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram616_run0 : Option (Grid 12) := box30328_30_gram616_run0Rows.map Grid.ofRows
private theorem box30328_30_gram616_run0_eq : (box30328_30_gram615_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram616_run0 := by decide +kernel

private theorem box30328_30_gram616_run : box30328_30_gram615_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram616_run0 :=
  box30328_30_gram616_run0_eq

def box30328_30_gram616 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram616_checked : box30328_30_gram616.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram615_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram616_run (by decide +kernel)

private def box30328_30_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram615_right.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_30_gram617_run0 : Option (Grid 12) := box30328_30_gram617_run0Rows.map Grid.ofRows
private theorem box30328_30_gram617_run0_eq : (box30328_30_gram615_right.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_30_gram617_run0 := by decide +kernel

private theorem box30328_30_gram617_run : box30328_30_gram615_right.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_30_gram617_run0 :=
  box30328_30_gram617_run0_eq

private def box30328_30_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram617_run0 0 0 0 5 (175832058244277) false).map Grid.toRows)
private def box30328_30_gram617_left : Option (Grid 12) := box30328_30_gram617_leftRows.map Grid.ofRows
private theorem box30328_30_gram617_left_eq : splitChild? row30328Orientation.signs box30328_30_gram617_run0 0 0 0 5 (175832058244277) false = box30328_30_gram617_left := by decide +kernel

private def box30328_30_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram617_run0 0 0 0 5 (175832058244277) true).map Grid.toRows)
private def box30328_30_gram617_right : Option (Grid 12) := box30328_30_gram617_rightRows.map Grid.ofRows
private theorem box30328_30_gram617_right_eq : splitChild? row30328Orientation.signs box30328_30_gram617_run0 0 0 0 5 (175832058244277) true = box30328_30_gram617_right := by decide +kernel

private def box30328_30_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram617_left.bind (run row30328Orientation.signs 27 0x6372b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_30_gram618_run0 : Option (Grid 12) := box30328_30_gram618_run0Rows.map Grid.ofRows
private theorem box30328_30_gram618_run0_eq : (box30328_30_gram617_left.bind (run row30328Orientation.signs 27 0x6372b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b0522150)) = box30328_30_gram618_run0 := by decide +kernel

private theorem box30328_30_gram618_run : box30328_30_gram617_left.bind (run row30328Orientation.signs 27 0x6372b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b0522150) = box30328_30_gram618_run0 :=
  box30328_30_gram618_run0_eq

private def box30328_30_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram618_run0 0 0 0 7 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram618_left : Option (Grid 12) := box30328_30_gram618_leftRows.map Grid.ofRows
private theorem box30328_30_gram618_left_eq : splitChild? row30328Orientation.signs box30328_30_gram618_run0 0 0 0 7 (86013174373092) false = box30328_30_gram618_left := by decide +kernel

private def box30328_30_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram618_run0 0 0 0 7 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram618_right : Option (Grid 12) := box30328_30_gram618_rightRows.map Grid.ofRows
private theorem box30328_30_gram618_right_eq : splitChild? row30328Orientation.signs box30328_30_gram618_run0 0 0 0 7 (86013174373092) true = box30328_30_gram618_right := by decide +kernel

private def box30328_30_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram618_left.bind (run row30328Orientation.signs 4 0x6370607272a0a370))).map Grid.toRows)
private def box30328_30_gram619_run0 : Option (Grid 12) := box30328_30_gram619_run0Rows.map Grid.ofRows
private theorem box30328_30_gram619_run0_eq : (box30328_30_gram618_left.bind (run row30328Orientation.signs 4 0x6370607272a0a370)) = box30328_30_gram619_run0 := by decide +kernel

private theorem box30328_30_gram619_run : box30328_30_gram618_left.bind (run row30328Orientation.signs 4 0x6370607272a0a370) = box30328_30_gram619_run0 :=
  box30328_30_gram619_run0_eq

private def box30328_30_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram619_run0 0 0 5 7 (-179766600094222) false).map Grid.toRows)
private def box30328_30_gram619_left : Option (Grid 12) := box30328_30_gram619_leftRows.map Grid.ofRows
private theorem box30328_30_gram619_left_eq : splitChild? row30328Orientation.signs box30328_30_gram619_run0 0 0 5 7 (-179766600094222) false = box30328_30_gram619_left := by decide +kernel

private def box30328_30_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram619_run0 0 0 5 7 (-179766600094222) true).map Grid.toRows)
private def box30328_30_gram619_right : Option (Grid 12) := box30328_30_gram619_rightRows.map Grid.ofRows
private theorem box30328_30_gram619_right_eq : splitChild? row30328Orientation.signs box30328_30_gram619_run0 0 0 5 7 (-179766600094222) true = box30328_30_gram619_right := by decide +kernel

private def box30328_30_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram619_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram620_run0 : Option (Grid 12) := box30328_30_gram620_run0Rows.map Grid.ofRows
private theorem box30328_30_gram620_run0_eq : (box30328_30_gram619_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram620_run0 := by decide +kernel

private theorem box30328_30_gram620_run : box30328_30_gram619_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram620_run0 :=
  box30328_30_gram620_run0_eq

def box30328_30_gram620 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram620_checked : box30328_30_gram620.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram619_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram620_run (by decide +kernel)

private def box30328_30_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram619_right.bind (run row30328Orientation.signs 32 0x85635382853263707630652063b882b6607386538253657260728532653272a0b3706370321063b853b782b6a2b5b3a5867387536072b052b2a072a0b370637031708730b310531063b8b3a78052a051a1b071b0b370a370317082b6a2b5a0b5b1a5b0a58673825331726072b052a051a1b071b0b2a082a072a0327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370))).map Grid.toRows)
private def box30328_30_gram621_run0 : Option (Grid 12) := box30328_30_gram621_run0Rows.map Grid.ofRows
private theorem box30328_30_gram621_run0_eq : (box30328_30_gram619_right.bind (run row30328Orientation.signs 32 0x85635382853263707630652063b882b6607386538253657260728532653272a0b3706370321063b853b782b6a2b5b3a5867387536072b052b2a072a0b370637031708730b310531063b8b3a78052a051a1b071b0b370a370317082b6a2b5a0b5b1a5b0a58673825331726072b052a051a1b071b0b2a082a072a0327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370)) = box30328_30_gram621_run0 := by decide +kernel

private def box30328_30_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram621_run0.bind (run row30328Orientation.signs 32 0x85635382853263707630652063b882b6607386538253657260728532653272a0b3706370321063b853b782b6a2b5b3a5867387536072b052b2a072a0b370637031708730b310531063b8b3a78052a051a1b071b0b370a370317082b6))).map Grid.toRows)
private def box30328_30_gram621_run32 : Option (Grid 12) := box30328_30_gram621_run32Rows.map Grid.ofRows
private theorem box30328_30_gram621_run32_eq : (box30328_30_gram621_run0.bind (run row30328Orientation.signs 32 0x85635382853263707630652063b882b6607386538253657260728532653272a0b3706370321063b853b782b6a2b5b3a5867387536072b052b2a072a0b370637031708730b310531063b8b3a78052a051a1b071b0b370a370317082b6)) = box30328_30_gram621_run32 := by decide +kernel

private def box30328_30_gram621_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram621_run32.bind (run row30328Orientation.signs 14 0x85635382853263707630652063b882b6607386538253657260728532))).map Grid.toRows)
private def box30328_30_gram621_run64 : Option (Grid 12) := box30328_30_gram621_run64Rows.map Grid.ofRows
private theorem box30328_30_gram621_run64_eq : (box30328_30_gram621_run32.bind (run row30328Orientation.signs 14 0x85635382853263707630652063b882b6607386538253657260728532)) = box30328_30_gram621_run64 := by decide +kernel

private theorem box30328_30_gram621_run : box30328_30_gram619_right.bind (run row30328Orientation.signs 78 0x85635382853263707630652063b882b6607386538253657260728532653272a0b3706370321063b853b782b6a2b5b3a5867387536072b052b2a072a0b370637031708730b310531063b8b3a78052a051a1b071b0b370a370317082b6a2b5a0b5b1a5b0a58673825331726072b052a051a1b071b0b2a082a072a0327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370) = box30328_30_gram621_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x85635382853263707630652063b882b6607386538253657260728532653272a0b3706370321063b853b782b6a2b5b3a5867387536072b052b2a072a0b370637031708730b310531063b8b3a78052a051a1b071b0b370a370317082b6a2b5a0b5b1a5b0a58673825331726072b052a051a1b071b0b2a082a072a0327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370 box30328_30_gram621_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x85635382853263707630652063b882b6607386538253657260728532653272a0b3706370321063b853b782b6a2b5b3a5867387536072b052b2a072a0b370637031708730b310531063b8b3a78052a051a1b071b0b370a370317082b6 box30328_30_gram621_run32_eq (box30328_30_gram621_run64_eq))

def box30328_30_gram621 : Tree 12 := .close 78 0x85635382853263707630652063b882b6607386538253657260728532653272a0b3706370321063b853b782b6a2b5b3a5867387536072b052b2a072a0b370637031708730b310531063b8b3a78052a051a1b071b0b370a370317082b6a2b5a0b5b1a5b0a58673825331726072b052a051a1b071b0b2a082a072a0327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370
private theorem box30328_30_gram621_checked : box30328_30_gram621.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram619_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram621_run (by decide +kernel)

def box30328_30_gram619 : Tree 12 := .split 4 0x6370607272a0a370 5 7 (-179766600094222) box30328_30_gram620 box30328_30_gram621
private theorem box30328_30_gram619_checked : box30328_30_gram619.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram618_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram619_run box30328_30_gram619_left_eq box30328_30_gram619_right_eq box30328_30_gram620_checked box30328_30_gram621_checked

private def box30328_30_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram618_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram622_run0 : Option (Grid 12) := box30328_30_gram622_run0Rows.map Grid.ofRows
private theorem box30328_30_gram622_run0_eq : (box30328_30_gram618_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram622_run0 := by decide +kernel

private theorem box30328_30_gram622_run : box30328_30_gram618_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram622_run0 :=
  box30328_30_gram622_run0_eq

def box30328_30_gram622 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram622_checked : box30328_30_gram622.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram618_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram622_run (by decide +kernel)

def box30328_30_gram618 : Tree 12 := .split 27 0x6372b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b0522150 0 7 (86013174373092) box30328_30_gram619 box30328_30_gram622
private theorem box30328_30_gram618_checked : box30328_30_gram618.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram617_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram618_run box30328_30_gram618_left_eq box30328_30_gram618_right_eq box30328_30_gram619_checked box30328_30_gram622_checked

private def box30328_30_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram617_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram623_run0 : Option (Grid 12) := box30328_30_gram623_run0Rows.map Grid.ofRows
private theorem box30328_30_gram623_run0_eq : (box30328_30_gram617_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram623_run0 := by decide +kernel

private theorem box30328_30_gram623_run : box30328_30_gram617_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram623_run0 :=
  box30328_30_gram623_run0_eq

def box30328_30_gram623 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram623_checked : box30328_30_gram623.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram617_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram623_run (by decide +kernel)

def box30328_30_gram617 : Tree 12 := .split 2 0xb2a5ba75 0 5 (175832058244277) box30328_30_gram618 box30328_30_gram623
private theorem box30328_30_gram617_checked : box30328_30_gram617.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram615_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram617_run box30328_30_gram617_left_eq box30328_30_gram617_right_eq box30328_30_gram618_checked box30328_30_gram623_checked

def box30328_30_gram615 : Tree 12 := .split 0 0x0 5 7 (-189682446628139) box30328_30_gram616 box30328_30_gram617
private theorem box30328_30_gram615_checked : box30328_30_gram615.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram614_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram615_run box30328_30_gram615_left_eq box30328_30_gram615_right_eq box30328_30_gram616_checked box30328_30_gram617_checked

private def box30328_30_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram614_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram624_run0 : Option (Grid 12) := box30328_30_gram624_run0Rows.map Grid.ofRows
private theorem box30328_30_gram624_run0_eq : (box30328_30_gram614_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram624_run0 := by decide +kernel

private theorem box30328_30_gram624_run : box30328_30_gram614_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram624_run0 :=
  box30328_30_gram624_run0_eq

def box30328_30_gram624 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram624_checked : box30328_30_gram624.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram614_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram624_run (by decide +kernel)

def box30328_30_gram614 : Tree 12 := .split 0 0x0 0 7 (97240534856990) box30328_30_gram615 box30328_30_gram624
private theorem box30328_30_gram614_checked : box30328_30_gram614.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram613_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram614_run box30328_30_gram614_left_eq box30328_30_gram614_right_eq box30328_30_gram615_checked box30328_30_gram624_checked

private def box30328_30_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram613_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram625_run0 : Option (Grid 12) := box30328_30_gram625_run0Rows.map Grid.ofRows
private theorem box30328_30_gram625_run0_eq : (box30328_30_gram613_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram625_run0 := by decide +kernel

private theorem box30328_30_gram625_run : box30328_30_gram613_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram625_run0 :=
  box30328_30_gram625_run0_eq

def box30328_30_gram625 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram625_checked : box30328_30_gram625.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram613_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram625_run (by decide +kernel)

def box30328_30_gram613 : Tree 12 := .split 0 0x0 0 5 (187059418728175) box30328_30_gram614 box30328_30_gram625
theorem box30328_30_gram613_checked : box30328_30_gram613.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram612_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram613_run box30328_30_gram613_left_eq box30328_30_gram613_right_eq box30328_30_gram614_checked box30328_30_gram625_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
