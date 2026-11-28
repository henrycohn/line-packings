module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_10_gram617_run : box36647_10_gram616_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram616_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram616_left

private def box36647_10_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram616_left 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram617_left : Option (Grid 11) := box36647_10_gram617_leftRows.map Grid.ofRows
private theorem box36647_10_gram617_left_eq : splitChild? row36647Orientation.signs box36647_10_gram616_left 0 0 4 6 (-173895602054987) false = box36647_10_gram617_left := by decide +kernel

private def box36647_10_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram616_left 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram617_right : Option (Grid 11) := box36647_10_gram617_rightRows.map Grid.ofRows
private theorem box36647_10_gram617_right_eq : splitChild? row36647Orientation.signs box36647_10_gram616_left 0 0 4 6 (-173895602054987) true = box36647_10_gram617_right := by decide +kernel

private def box36647_10_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram617_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_10_gram618_run0 : Option (Grid 11) := box36647_10_gram618_run0Rows.map Grid.ofRows
private theorem box36647_10_gram618_run0_eq : (box36647_10_gram617_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_10_gram618_run0 := by decide +kernel

private theorem box36647_10_gram618_run : box36647_10_gram617_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_10_gram618_run0 :=
  box36647_10_gram618_run0_eq

private def box36647_10_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram618_run0 0 0 5 6 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram618_left : Option (Grid 11) := box36647_10_gram618_leftRows.map Grid.ofRows
private theorem box36647_10_gram618_left_eq : splitChild? row36647Orientation.signs box36647_10_gram618_run0 0 0 5 6 (86218335450390) false = box36647_10_gram618_left := by decide +kernel

private def box36647_10_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram618_run0 0 0 5 6 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram618_right : Option (Grid 11) := box36647_10_gram618_rightRows.map Grid.ofRows
private theorem box36647_10_gram618_right_eq : splitChild? row36647Orientation.signs box36647_10_gram618_run0 0 0 5 6 (86218335450390) true = box36647_10_gram618_right := by decide +kernel

private def box36647_10_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram618_left.bind (run row36647Orientation.signs 5 0x92a6a96442a6a465a265))).map Grid.toRows)
private def box36647_10_gram619_run0 : Option (Grid 11) := box36647_10_gram619_run0Rows.map Grid.ofRows
private theorem box36647_10_gram619_run0_eq : (box36647_10_gram618_left.bind (run row36647Orientation.signs 5 0x92a6a96442a6a465a265)) = box36647_10_gram619_run0 := by decide +kernel

private theorem box36647_10_gram619_run : box36647_10_gram618_left.bind (run row36647Orientation.signs 5 0x92a6a96442a6a465a265) = box36647_10_gram619_run0 :=
  box36647_10_gram619_run0_eq

private def box36647_10_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram619_run0 0 0 4 5 (111268983051703) false).map Grid.toRows)
private def box36647_10_gram619_left : Option (Grid 11) := box36647_10_gram619_leftRows.map Grid.ofRows
private theorem box36647_10_gram619_left_eq : splitChild? row36647Orientation.signs box36647_10_gram619_run0 0 0 4 5 (111268983051703) false = box36647_10_gram619_left := by decide +kernel

private def box36647_10_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram619_run0 0 0 4 5 (111268983051703) true).map Grid.toRows)
private def box36647_10_gram619_right : Option (Grid 11) := box36647_10_gram619_rightRows.map Grid.ofRows
private theorem box36647_10_gram619_right_eq : splitChild? row36647Orientation.signs box36647_10_gram619_run0 0 0 4 5 (111268983051703) true = box36647_10_gram619_right := by decide +kernel

private def box36647_10_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram619_left.bind (run row36647Orientation.signs 8 0x615282542154425121a661949154615221a9426595649154))).map Grid.toRows)
private def box36647_10_gram620_run0 : Option (Grid 11) := box36647_10_gram620_run0Rows.map Grid.ofRows
private theorem box36647_10_gram620_run0_eq : (box36647_10_gram619_left.bind (run row36647Orientation.signs 8 0x615282542154425121a661949154615221a9426595649154)) = box36647_10_gram620_run0 := by decide +kernel

private def box36647_10_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram620_run0.bind (run row36647Orientation.signs 4 0x6152825421544251))).map Grid.toRows)
private def box36647_10_gram620_run8 : Option (Grid 11) := box36647_10_gram620_run8Rows.map Grid.ofRows
private theorem box36647_10_gram620_run8_eq : (box36647_10_gram620_run0.bind (run row36647Orientation.signs 4 0x6152825421544251)) = box36647_10_gram620_run8 := by decide +kernel

private theorem box36647_10_gram620_run : box36647_10_gram619_left.bind (run row36647Orientation.signs 12 0x615282542154425121a661949154615221a9426595649154) = box36647_10_gram620_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x615282542154425121a661949154615221a9426595649154 box36647_10_gram620_run0_eq (box36647_10_gram620_run8_eq)

private def box36647_10_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram620_run8 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram620_left : Option (Grid 11) := box36647_10_gram620_leftRows.map Grid.ofRows
private theorem box36647_10_gram620_left_eq : splitChild? row36647Orientation.signs box36647_10_gram620_run8 0 0 4 6 (-186420925855644) false = box36647_10_gram620_left := by decide +kernel

private def box36647_10_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram620_run8 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram620_right : Option (Grid 11) := box36647_10_gram620_rightRows.map Grid.ofRows
private theorem box36647_10_gram620_right_eq : splitChild? row36647Orientation.signs box36647_10_gram620_run8 0 0 4 6 (-186420925855644) true = box36647_10_gram620_right := by decide +kernel

private def box36647_10_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram620_left.bind (run row36647Orientation.signs 8 0x742040a8a08470838073874270427492749672a5a7657691804181a992a676a5a042a791a961405171959154a062605250424051502182a642a6a465a16521659864956486546154))).map Grid.toRows)
private def box36647_10_gram621_run0 : Option (Grid 11) := box36647_10_gram621_run0Rows.map Grid.ofRows
private theorem box36647_10_gram621_run0_eq : (box36647_10_gram620_left.bind (run row36647Orientation.signs 8 0x742040a8a08470838073874270427492749672a5a7657691804181a992a676a5a042a791a961405171959154a062605250424051502182a642a6a465a16521659864956486546154)) = box36647_10_gram621_run0 := by decide +kernel

private def box36647_10_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram621_run0.bind (run row36647Orientation.signs 8 0x742040a8a08470838073874270427492749672a5a7657691804181a992a676a5a042a791a961405171959154a062605250424051502182a6))).map Grid.toRows)
private def box36647_10_gram621_run8 : Option (Grid 11) := box36647_10_gram621_run8Rows.map Grid.ofRows
private theorem box36647_10_gram621_run8_eq : (box36647_10_gram621_run0.bind (run row36647Orientation.signs 8 0x742040a8a08470838073874270427492749672a5a7657691804181a992a676a5a042a791a961405171959154a062605250424051502182a6)) = box36647_10_gram621_run8 := by decide +kernel

private def box36647_10_gram621_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram621_run8.bind (run row36647Orientation.signs 8 0x742040a8a08470838073874270427492749672a5a7657691804181a992a676a5a042a791a9614051))).map Grid.toRows)
private def box36647_10_gram621_run16 : Option (Grid 11) := box36647_10_gram621_run16Rows.map Grid.ofRows
private theorem box36647_10_gram621_run16_eq : (box36647_10_gram621_run8.bind (run row36647Orientation.signs 8 0x742040a8a08470838073874270427492749672a5a7657691804181a992a676a5a042a791a9614051)) = box36647_10_gram621_run16 := by decide +kernel

private def box36647_10_gram621_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram621_run16.bind (run row36647Orientation.signs 8 0x742040a8a08470838073874270427492749672a5a7657691))).map Grid.toRows)
private def box36647_10_gram621_run24 : Option (Grid 11) := box36647_10_gram621_run24Rows.map Grid.ofRows
private theorem box36647_10_gram621_run24_eq : (box36647_10_gram621_run16.bind (run row36647Orientation.signs 8 0x742040a8a08470838073874270427492749672a5a7657691)) = box36647_10_gram621_run24 := by decide +kernel

private def box36647_10_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram621_run24.bind (run row36647Orientation.signs 4 0x742040a8a0847083))).map Grid.toRows)
private def box36647_10_gram621_run32 : Option (Grid 11) := box36647_10_gram621_run32Rows.map Grid.ofRows
private theorem box36647_10_gram621_run32_eq : (box36647_10_gram621_run24.bind (run row36647Orientation.signs 4 0x742040a8a0847083)) = box36647_10_gram621_run32 := by decide +kernel

private theorem box36647_10_gram621_run : box36647_10_gram620_left.bind (run row36647Orientation.signs 36 0x742040a8a08470838073874270427492749672a5a7657691804181a992a676a5a042a791a961405171959154a062605250424051502182a642a6a465a16521659864956486546154) = box36647_10_gram621_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x742040a8a08470838073874270427492749672a5a7657691804181a992a676a5a042a791a961405171959154a062605250424051502182a642a6a465a16521659864956486546154 box36647_10_gram621_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x742040a8a08470838073874270427492749672a5a7657691804181a992a676a5a042a791a961405171959154a062605250424051502182a6 box36647_10_gram621_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x742040a8a08470838073874270427492749672a5a7657691804181a992a676a5a042a791a9614051 box36647_10_gram621_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x742040a8a08470838073874270427492749672a5a7657691 box36647_10_gram621_run24_eq (box36647_10_gram621_run32_eq))))

def box36647_10_gram621 : Tree 11 := .close 36 0x742040a8a08470838073874270427492749672a5a7657691804181a992a676a5a042a791a961405171959154a062605250424051502182a642a6a465a16521659864956486546154
private theorem box36647_10_gram621_checked : box36647_10_gram621.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram620_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram621_run (by decide +kernel)

private def box36647_10_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram620_right.bind (run row36647Orientation.signs 4 0x5164615461526542))).map Grid.toRows)
private def box36647_10_gram622_run0 : Option (Grid 11) := box36647_10_gram622_run0Rows.map Grid.ofRows
private theorem box36647_10_gram622_run0_eq : (box36647_10_gram620_right.bind (run row36647Orientation.signs 4 0x5164615461526542)) = box36647_10_gram622_run0 := by decide +kernel

private theorem box36647_10_gram622_run : box36647_10_gram620_right.bind (run row36647Orientation.signs 4 0x5164615461526542) = box36647_10_gram622_run0 :=
  box36647_10_gram622_run0_eq

def box36647_10_gram622 : Tree 11 := .close 4 0x5164615461526542
private theorem box36647_10_gram622_checked : box36647_10_gram622.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram620_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram622_run (by decide +kernel)

def box36647_10_gram620 : Tree 11 := .split 12 0x615282542154425121a661949154615221a9426595649154 4 6 (-186420925855644) box36647_10_gram621 box36647_10_gram622
private theorem box36647_10_gram620_checked : box36647_10_gram620.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram619_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram620_run box36647_10_gram620_left_eq box36647_10_gram620_right_eq box36647_10_gram621_checked box36647_10_gram622_checked

private def box36647_10_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram619_right.bind (run row36647Orientation.signs 8 0x6152425161842154425181a921a9a9649154a465986495648654))).map Grid.toRows)
private def box36647_10_gram623_run0 : Option (Grid 11) := box36647_10_gram623_run0Rows.map Grid.ofRows
private theorem box36647_10_gram623_run0_eq : (box36647_10_gram619_right.bind (run row36647Orientation.signs 8 0x6152425161842154425181a921a9a9649154a465986495648654)) = box36647_10_gram623_run0 := by decide +kernel

private def box36647_10_gram623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram623_run0.bind (run row36647Orientation.signs 5 0x61524251618421544251))).map Grid.toRows)
private def box36647_10_gram623_run8 : Option (Grid 11) := box36647_10_gram623_run8Rows.map Grid.ofRows
private theorem box36647_10_gram623_run8_eq : (box36647_10_gram623_run0.bind (run row36647Orientation.signs 5 0x61524251618421544251)) = box36647_10_gram623_run8 := by decide +kernel

private theorem box36647_10_gram623_run : box36647_10_gram619_right.bind (run row36647Orientation.signs 13 0x6152425161842154425181a921a9a9649154a465986495648654) = box36647_10_gram623_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x6152425161842154425181a921a9a9649154a465986495648654 box36647_10_gram623_run0_eq (box36647_10_gram623_run8_eq)

private def box36647_10_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram623_run8 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram623_left : Option (Grid 11) := box36647_10_gram623_leftRows.map Grid.ofRows
private theorem box36647_10_gram623_left_eq : splitChild? row36647Orientation.signs box36647_10_gram623_run8 0 0 4 6 (-186420925855644) false = box36647_10_gram623_left := by decide +kernel

private def box36647_10_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram623_run8 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram623_right : Option (Grid 11) := box36647_10_gram623_rightRows.map Grid.ofRows
private theorem box36647_10_gram623_right_eq : splitChild? row36647Orientation.signs box36647_10_gram623_run8 0 0 4 6 (-186420925855644) true = box36647_10_gram623_right := by decide +kernel

private def box36647_10_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram623_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405174925042405172a5a7655042a7917691715474967691a961405192a682a67694915471546154a0525042a96142a6a496a4657465618495648654))).map Grid.toRows)
private def box36647_10_gram624_run0 : Option (Grid 11) := box36647_10_gram624_run0Rows.map Grid.ofRows
private theorem box36647_10_gram624_run0_eq : (box36647_10_gram623_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405174925042405172a5a7655042a7917691715474967691a961405192a682a67694915471546154a0525042a96142a6a496a4657465618495648654)) = box36647_10_gram624_run0 := by decide +kernel

private def box36647_10_gram624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram624_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405174925042405172a5a7655042a7917691715474967691a961405192a682a67694915471546154a0525042))).map Grid.toRows)
private def box36647_10_gram624_run8 : Option (Grid 11) := box36647_10_gram624_run8Rows.map Grid.ofRows
private theorem box36647_10_gram624_run8_eq : (box36647_10_gram624_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405174925042405172a5a7655042a7917691715474967691a961405192a682a67694915471546154a0525042)) = box36647_10_gram624_run8 := by decide +kernel

private def box36647_10_gram624_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram624_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405174925042405172a5a7655042a7917691715474967691a9614051))).map Grid.toRows)
private def box36647_10_gram624_run16 : Option (Grid 11) := box36647_10_gram624_run16Rows.map Grid.ofRows
private theorem box36647_10_gram624_run16_eq : (box36647_10_gram624_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405174925042405172a5a7655042a7917691715474967691a9614051)) = box36647_10_gram624_run16 := by decide +kernel

private def box36647_10_gram624_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram624_run16.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405174925042405172a5a765))).map Grid.toRows)
private def box36647_10_gram624_run24 : Option (Grid 11) := box36647_10_gram624_run24Rows.map Grid.ofRows
private theorem box36647_10_gram624_run24_eq : (box36647_10_gram624_run16.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405174925042405172a5a765)) = box36647_10_gram624_run24 := by decide +kernel

private def box36647_10_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram624_run24.bind (run row36647Orientation.signs 4 0x40a8a08480738742))).map Grid.toRows)
private def box36647_10_gram624_run32 : Option (Grid 11) := box36647_10_gram624_run32Rows.map Grid.ofRows
private theorem box36647_10_gram624_run32_eq : (box36647_10_gram624_run24.bind (run row36647Orientation.signs 4 0x40a8a08480738742)) = box36647_10_gram624_run32 := by decide +kernel

private theorem box36647_10_gram624_run : box36647_10_gram623_left.bind (run row36647Orientation.signs 36 0x40a8a08480738742a0427042405174925042405172a5a7655042a7917691715474967691a961405192a682a67694915471546154a0525042a96142a6a496a4657465618495648654) = box36647_10_gram624_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x40a8a08480738742a0427042405174925042405172a5a7655042a7917691715474967691a961405192a682a67694915471546154a0525042a96142a6a496a4657465618495648654 box36647_10_gram624_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x40a8a08480738742a0427042405174925042405172a5a7655042a7917691715474967691a961405192a682a67694915471546154a0525042 box36647_10_gram624_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8a08480738742a0427042405174925042405172a5a7655042a7917691715474967691a9614051 box36647_10_gram624_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a08480738742a0427042405174925042405172a5a765 box36647_10_gram624_run24_eq (box36647_10_gram624_run32_eq))))

def box36647_10_gram624 : Tree 11 := .close 36 0x40a8a08480738742a0427042405174925042405172a5a7655042a7917691715474967691a961405192a682a67694915471546154a0525042a96142a6a496a4657465618495648654
private theorem box36647_10_gram624_checked : box36647_10_gram624.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram623_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram624_run (by decide +kernel)

private def box36647_10_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram623_right.bind (run row36647Orientation.signs 8 0x73616351534131206310321063a843a8539731977165216586a46372a4626052654293a17691a391a9615021312042a67195a465a1652165956491646154))).map Grid.toRows)
private def box36647_10_gram625_run0 : Option (Grid 11) := box36647_10_gram625_run0Rows.map Grid.ofRows
private theorem box36647_10_gram625_run0_eq : (box36647_10_gram623_right.bind (run row36647Orientation.signs 8 0x73616351534131206310321063a843a8539731977165216586a46372a4626052654293a17691a391a9615021312042a67195a465a1652165956491646154)) = box36647_10_gram625_run0 := by decide +kernel

private def box36647_10_gram625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram625_run0.bind (run row36647Orientation.signs 8 0x73616351534131206310321063a843a8539731977165216586a46372a4626052654293a17691a391a96150213120))).map Grid.toRows)
private def box36647_10_gram625_run8 : Option (Grid 11) := box36647_10_gram625_run8Rows.map Grid.ofRows
private theorem box36647_10_gram625_run8_eq : (box36647_10_gram625_run0.bind (run row36647Orientation.signs 8 0x73616351534131206310321063a843a8539731977165216586a46372a4626052654293a17691a391a96150213120)) = box36647_10_gram625_run8 := by decide +kernel

private def box36647_10_gram625_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram625_run8.bind (run row36647Orientation.signs 8 0x73616351534131206310321063a843a8539731977165216586a46372a462))).map Grid.toRows)
private def box36647_10_gram625_run16 : Option (Grid 11) := box36647_10_gram625_run16Rows.map Grid.ofRows
private theorem box36647_10_gram625_run16_eq : (box36647_10_gram625_run8.bind (run row36647Orientation.signs 8 0x73616351534131206310321063a843a8539731977165216586a46372a462)) = box36647_10_gram625_run16 := by decide +kernel

private def box36647_10_gram625_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram625_run16.bind (run row36647Orientation.signs 7 0x73616351534131206310321063a8))).map Grid.toRows)
private def box36647_10_gram625_run24 : Option (Grid 11) := box36647_10_gram625_run24Rows.map Grid.ofRows
private theorem box36647_10_gram625_run24_eq : (box36647_10_gram625_run16.bind (run row36647Orientation.signs 7 0x73616351534131206310321063a8)) = box36647_10_gram625_run24 := by decide +kernel

private theorem box36647_10_gram625_run : box36647_10_gram623_right.bind (run row36647Orientation.signs 31 0x73616351534131206310321063a843a8539731977165216586a46372a4626052654293a17691a391a9615021312042a67195a465a1652165956491646154) = box36647_10_gram625_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x73616351534131206310321063a843a8539731977165216586a46372a4626052654293a17691a391a9615021312042a67195a465a1652165956491646154 box36647_10_gram625_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x73616351534131206310321063a843a8539731977165216586a46372a4626052654293a17691a391a96150213120 box36647_10_gram625_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x73616351534131206310321063a843a8539731977165216586a46372a462 box36647_10_gram625_run16_eq (box36647_10_gram625_run24_eq)))

def box36647_10_gram625 : Tree 11 := .close 31 0x73616351534131206310321063a843a8539731977165216586a46372a4626052654293a17691a391a9615021312042a67195a465a1652165956491646154
private theorem box36647_10_gram625_checked : box36647_10_gram625.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram623_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram625_run (by decide +kernel)

def box36647_10_gram623 : Tree 11 := .split 13 0x6152425161842154425181a921a9a9649154a465986495648654 4 6 (-186420925855644) box36647_10_gram624 box36647_10_gram625
private theorem box36647_10_gram623_checked : box36647_10_gram623.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram619_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram623_run box36647_10_gram623_left_eq box36647_10_gram623_right_eq box36647_10_gram624_checked box36647_10_gram625_checked

def box36647_10_gram619 : Tree 11 := .split 5 0x92a6a96442a6a465a265 4 5 (111268983051703) box36647_10_gram620 box36647_10_gram623
private theorem box36647_10_gram619_checked : box36647_10_gram619.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram618_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram619_run box36647_10_gram619_left_eq box36647_10_gram619_right_eq box36647_10_gram620_checked box36647_10_gram623_checked

private def box36647_10_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram618_right.bind (run row36647Orientation.signs 8 0x21a9a964915442a69276a465a26595647652))).map Grid.toRows)
private def box36647_10_gram626_run0 : Option (Grid 11) := box36647_10_gram626_run0Rows.map Grid.ofRows
private theorem box36647_10_gram626_run0_eq : (box36647_10_gram618_right.bind (run row36647Orientation.signs 8 0x21a9a964915442a69276a465a26595647652)) = box36647_10_gram626_run0 := by decide +kernel

private def box36647_10_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram626_run0.bind (run row36647Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box36647_10_gram626_run8 : Option (Grid 11) := box36647_10_gram626_run8Rows.map Grid.ofRows
private theorem box36647_10_gram626_run8_eq : (box36647_10_gram626_run0.bind (run row36647Orientation.signs 1 0x21a9)) = box36647_10_gram626_run8 := by decide +kernel

private theorem box36647_10_gram626_run : box36647_10_gram618_right.bind (run row36647Orientation.signs 9 0x21a9a964915442a69276a465a26595647652) = box36647_10_gram626_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x21a9a964915442a69276a465a26595647652 box36647_10_gram626_run0_eq (box36647_10_gram626_run8_eq)

private def box36647_10_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram626_run8 0 0 4 5 (111268983051703) false).map Grid.toRows)
private def box36647_10_gram626_left : Option (Grid 11) := box36647_10_gram626_leftRows.map Grid.ofRows
private theorem box36647_10_gram626_left_eq : splitChild? row36647Orientation.signs box36647_10_gram626_run8 0 0 4 5 (111268983051703) false = box36647_10_gram626_left := by decide +kernel

private def box36647_10_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram626_run8 0 0 4 5 (111268983051703) true).map Grid.toRows)
private def box36647_10_gram626_right : Option (Grid 11) := box36647_10_gram626_rightRows.map Grid.ofRows
private theorem box36647_10_gram626_right_eq : splitChild? row36647Orientation.signs box36647_10_gram626_run8 0 0 4 5 (111268983051703) true = box36647_10_gram626_right := by decide +kernel

private def box36647_10_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram626_left.bind (run row36647Orientation.signs 8 0x81a99154a96182542154615242512154425121a99864956486549154))).map Grid.toRows)
private def box36647_10_gram627_run0 : Option (Grid 11) := box36647_10_gram627_run0Rows.map Grid.ofRows
private theorem box36647_10_gram627_run0_eq : (box36647_10_gram626_left.bind (run row36647Orientation.signs 8 0x81a99154a96182542154615242512154425121a99864956486549154)) = box36647_10_gram627_run0 := by decide +kernel

private def box36647_10_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram627_run0.bind (run row36647Orientation.signs 6 0x81a99154a961825421546152))).map Grid.toRows)
private def box36647_10_gram627_run8 : Option (Grid 11) := box36647_10_gram627_run8Rows.map Grid.ofRows
private theorem box36647_10_gram627_run8_eq : (box36647_10_gram627_run0.bind (run row36647Orientation.signs 6 0x81a99154a961825421546152)) = box36647_10_gram627_run8 := by decide +kernel

private theorem box36647_10_gram627_run : box36647_10_gram626_left.bind (run row36647Orientation.signs 14 0x81a99154a96182542154615242512154425121a99864956486549154) = box36647_10_gram627_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x81a99154a96182542154615242512154425121a99864956486549154 box36647_10_gram627_run0_eq (box36647_10_gram627_run8_eq)

private def box36647_10_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram627_run8 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram627_left : Option (Grid 11) := box36647_10_gram627_leftRows.map Grid.ofRows
private theorem box36647_10_gram627_left_eq : splitChild? row36647Orientation.signs box36647_10_gram627_run8 0 0 4 6 (-186420925855644) false = box36647_10_gram627_left := by decide +kernel

private def box36647_10_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram627_run8 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram627_right : Option (Grid 11) := box36647_10_gram627_rightRows.map Grid.ofRows
private theorem box36647_10_gram627_right_eq : splitChild? row36647Orientation.signs box36647_10_gram627_run8 0 0 4 6 (-186420925855644) true = box36647_10_gram627_right := by decide +kernel

private def box36647_10_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram627_left.bind (run row36647Orientation.signs 8 0x86a9986486a99864321086a998643120321086a94372504292a1a9614051502131209276a1652165769491547154615442a6a49674656184986495648654))).map Grid.toRows)
private def box36647_10_gram628_run0 : Option (Grid 11) := box36647_10_gram628_run0Rows.map Grid.ofRows
private theorem box36647_10_gram628_run0_eq : (box36647_10_gram627_left.bind (run row36647Orientation.signs 8 0x86a9986486a99864321086a998643120321086a94372504292a1a9614051502131209276a1652165769491547154615442a6a49674656184986495648654)) = box36647_10_gram628_run0 := by decide +kernel

private def box36647_10_gram628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram628_run0.bind (run row36647Orientation.signs 8 0x86a9986486a99864321086a998643120321086a94372504292a1a9614051502131209276a1652165769491547154))).map Grid.toRows)
private def box36647_10_gram628_run8 : Option (Grid 11) := box36647_10_gram628_run8Rows.map Grid.ofRows
private theorem box36647_10_gram628_run8_eq : (box36647_10_gram628_run0.bind (run row36647Orientation.signs 8 0x86a9986486a99864321086a998643120321086a94372504292a1a9614051502131209276a1652165769491547154)) = box36647_10_gram628_run8 := by decide +kernel

private def box36647_10_gram628_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram628_run8.bind (run row36647Orientation.signs 8 0x86a9986486a99864321086a998643120321086a94372504292a1a9614051))).map Grid.toRows)
private def box36647_10_gram628_run16 : Option (Grid 11) := box36647_10_gram628_run16Rows.map Grid.ofRows
private theorem box36647_10_gram628_run16_eq : (box36647_10_gram628_run8.bind (run row36647Orientation.signs 8 0x86a9986486a99864321086a998643120321086a94372504292a1a9614051)) = box36647_10_gram628_run16 := by decide +kernel

private def box36647_10_gram628_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram628_run16.bind (run row36647Orientation.signs 7 0x86a9986486a99864321086a99864))).map Grid.toRows)
private def box36647_10_gram628_run24 : Option (Grid 11) := box36647_10_gram628_run24Rows.map Grid.ofRows
private theorem box36647_10_gram628_run24_eq : (box36647_10_gram628_run16.bind (run row36647Orientation.signs 7 0x86a9986486a99864321086a99864)) = box36647_10_gram628_run24 := by decide +kernel

private theorem box36647_10_gram628_run : box36647_10_gram627_left.bind (run row36647Orientation.signs 31 0x86a9986486a99864321086a998643120321086a94372504292a1a9614051502131209276a1652165769491547154615442a6a49674656184986495648654) = box36647_10_gram628_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x86a9986486a99864321086a998643120321086a94372504292a1a9614051502131209276a1652165769491547154615442a6a49674656184986495648654 box36647_10_gram628_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x86a9986486a99864321086a998643120321086a94372504292a1a9614051502131209276a1652165769491547154 box36647_10_gram628_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x86a9986486a99864321086a998643120321086a94372504292a1a9614051 box36647_10_gram628_run16_eq (box36647_10_gram628_run24_eq)))

private def box36647_10_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram628_run24 0 0 5 6 (92480997350718) false).map Grid.toRows)
private def box36647_10_gram628_left : Option (Grid 11) := box36647_10_gram628_leftRows.map Grid.ofRows
private theorem box36647_10_gram628_left_eq : splitChild? row36647Orientation.signs box36647_10_gram628_run24 0 0 5 6 (92480997350718) false = box36647_10_gram628_left := by decide +kernel

private def box36647_10_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram628_run24 0 0 5 6 (92480997350718) true).map Grid.toRows)
private def box36647_10_gram628_right : Option (Grid 11) := box36647_10_gram628_rightRows.map Grid.ofRows
private theorem box36647_10_gram628_right_eq : splitChild? row36647Orientation.signs box36647_10_gram628_run24 0 0 5 6 (92480997350718) true = box36647_10_gram628_right := by decide +kernel

private def box36647_10_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram628_left.bind (run row36647Orientation.signs 8 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a853977496927672a5a7653184986491548742a34293a1a7917691a96195614051502186a982a981a942a67195a465a265a1652165986495649154615495626152))).map Grid.toRows)
private def box36647_10_gram629_run0 : Option (Grid 11) := box36647_10_gram629_run0Rows.map Grid.ofRows
private theorem box36647_10_gram629_run0_eq : (box36647_10_gram628_left.bind (run row36647Orientation.signs 8 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a853977496927672a5a7653184986491548742a34293a1a7917691a96195614051502186a982a981a942a67195a465a265a1652165986495649154615495626152)) = box36647_10_gram629_run0 := by decide +kernel

private def box36647_10_gram629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram629_run0.bind (run row36647Orientation.signs 8 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a853977496927672a5a7653184986491548742a34293a1a7917691a96195614051502186a982a981a942a67195a465a265))).map Grid.toRows)
private def box36647_10_gram629_run8 : Option (Grid 11) := box36647_10_gram629_run8Rows.map Grid.ofRows
private theorem box36647_10_gram629_run8_eq : (box36647_10_gram629_run0.bind (run row36647Orientation.signs 8 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a853977496927672a5a7653184986491548742a34293a1a7917691a96195614051502186a982a981a942a67195a465a265)) = box36647_10_gram629_run8 := by decide +kernel

private def box36647_10_gram629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram629_run8.bind (run row36647Orientation.signs 8 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a853977496927672a5a7653184986491548742a34293a1a7917691a96195614051))).map Grid.toRows)
private def box36647_10_gram629_run16 : Option (Grid 11) := box36647_10_gram629_run16Rows.map Grid.ofRows
private theorem box36647_10_gram629_run16_eq : (box36647_10_gram629_run8.bind (run row36647Orientation.signs 8 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a853977496927672a5a7653184986491548742a34293a1a7917691a96195614051)) = box36647_10_gram629_run16 := by decide +kernel

private def box36647_10_gram629_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram629_run16.bind (run row36647Orientation.signs 8 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a853977496927672a5a765318498649154))).map Grid.toRows)
private def box36647_10_gram629_run24 : Option (Grid 11) := box36647_10_gram629_run24Rows.map Grid.ofRows
private theorem box36647_10_gram629_run24_eq : (box36647_10_gram629_run16.bind (run row36647Orientation.signs 8 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a853977496927672a5a765318498649154)) = box36647_10_gram629_run24 := by decide +kernel

private def box36647_10_gram629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram629_run24.bind (run row36647Orientation.signs 8 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a8))).map Grid.toRows)
private def box36647_10_gram629_run32 : Option (Grid 11) := box36647_10_gram629_run32Rows.map Grid.ofRows
private theorem box36647_10_gram629_run32_eq : (box36647_10_gram629_run24.bind (run row36647Orientation.signs 8 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a8)) = box36647_10_gram629_run32 := by decide +kernel

private def box36647_10_gram629_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram629_run32.bind (run row36647Orientation.signs 8 0x32103197328782a6869487549354715474927482438298728732))).map Grid.toRows)
private def box36647_10_gram629_run40 : Option (Grid 11) := box36647_10_gram629_run40Rows.map Grid.ofRows
private theorem box36647_10_gram629_run40_eq : (box36647_10_gram629_run32.bind (run row36647Orientation.signs 8 0x32103197328782a6869487549354715474927482438298728732)) = box36647_10_gram629_run40 := by decide +kernel

private def box36647_10_gram629_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram629_run40.bind (run row36647Orientation.signs 5 0x32103197328782a68694))).map Grid.toRows)
private def box36647_10_gram629_run48 : Option (Grid 11) := box36647_10_gram629_run48Rows.map Grid.ofRows
private theorem box36647_10_gram629_run48_eq : (box36647_10_gram629_run40.bind (run row36647Orientation.signs 5 0x32103197328782a68694)) = box36647_10_gram629_run48 := by decide +kernel

private theorem box36647_10_gram629_run : box36647_10_gram628_left.bind (run row36647Orientation.signs 53 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a853977496927672a5a7653184986491548742a34293a1a7917691a96195614051502186a982a981a942a67195a465a265a1652165986495649154615495626152) = box36647_10_gram629_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a853977496927672a5a7653184986491548742a34293a1a7917691a96195614051502186a982a981a942a67195a465a265a1652165986495649154615495626152 box36647_10_gram629_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a853977496927672a5a7653184986491548742a34293a1a7917691a96195614051502186a982a981a942a67195a465a265 box36647_10_gram629_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a853977496927672a5a7653184986491548742a34293a1a7917691a96195614051 box36647_10_gram629_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a853977496927672a5a765318498649154 box36647_10_gram629_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a8 box36647_10_gram629_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x32103197328782a6869487549354715474927482438298728732 box36647_10_gram629_run40_eq (box36647_10_gram629_run48_eq))))))

def box36647_10_gram629 : Tree 11 := .close 53 0x32103197328782a6869487549354715474927482438298728732854132403120321086a982a981a943a853977496927672a5a7653184986491548742a34293a1a7917691a96195614051502186a982a981a942a67195a465a265a1652165986495649154615495626152
private theorem box36647_10_gram629_checked : box36647_10_gram629.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram628_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram629_run (by decide +kernel)

private def box36647_10_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram628_right.bind (run row36647Orientation.signs 8 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496927672a5769431849154a79295628742a34293a192a1a791a961956174514051502186a981a982a642a6a465a265a16571652165986486549154615461529561))).map Grid.toRows)
private def box36647_10_gram630_run0 : Option (Grid 11) := box36647_10_gram630_run0Rows.map Grid.ofRows
private theorem box36647_10_gram630_run0_eq : (box36647_10_gram628_right.bind (run row36647Orientation.signs 8 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496927672a5769431849154a79295628742a34293a192a1a791a961956174514051502186a981a982a642a6a465a265a16571652165986486549154615461529561)) = box36647_10_gram630_run0 := by decide +kernel

private def box36647_10_gram630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram630_run0.bind (run row36647Orientation.signs 8 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496927672a5769431849154a79295628742a34293a192a1a791a961956174514051502186a981a982a642a6a465a265a165))).map Grid.toRows)
private def box36647_10_gram630_run8 : Option (Grid 11) := box36647_10_gram630_run8Rows.map Grid.ofRows
private theorem box36647_10_gram630_run8_eq : (box36647_10_gram630_run0.bind (run row36647Orientation.signs 8 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496927672a5769431849154a79295628742a34293a192a1a791a961956174514051502186a981a982a642a6a465a265a165)) = box36647_10_gram630_run8 := by decide +kernel

private def box36647_10_gram630_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram630_run8.bind (run row36647Orientation.signs 8 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496927672a5769431849154a79295628742a34293a192a1a791a961956174514051))).map Grid.toRows)
private def box36647_10_gram630_run16 : Option (Grid 11) := box36647_10_gram630_run16Rows.map Grid.ofRows
private theorem box36647_10_gram630_run16_eq : (box36647_10_gram630_run8.bind (run row36647Orientation.signs 8 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496927672a5769431849154a79295628742a34293a192a1a791a961956174514051)) = box36647_10_gram630_run16 := by decide +kernel

private def box36647_10_gram630_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram630_run16.bind (run row36647Orientation.signs 8 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496927672a5769431849154a79295628742))).map Grid.toRows)
private def box36647_10_gram630_run24 : Option (Grid 11) := box36647_10_gram630_run24Rows.map Grid.ofRows
private theorem box36647_10_gram630_run24_eq : (box36647_10_gram630_run16.bind (run row36647Orientation.signs 8 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496927672a5769431849154a79295628742)) = box36647_10_gram630_run24 := by decide +kernel

private def box36647_10_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram630_run24.bind (run row36647Orientation.signs 8 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496))).map Grid.toRows)
private def box36647_10_gram630_run32 : Option (Grid 11) := box36647_10_gram630_run32Rows.map Grid.ofRows
private theorem box36647_10_gram630_run32_eq : (box36647_10_gram630_run24.bind (run row36647Orientation.signs 8 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496)) = box36647_10_gram630_run32 := by decide +kernel

private def box36647_10_gram630_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram630_run32.bind (run row36647Orientation.signs 8 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a9619561))).map Grid.toRows)
private def box36647_10_gram630_run40 : Option (Grid 11) := box36647_10_gram630_run40Rows.map Grid.ofRows
private theorem box36647_10_gram630_run40_eq : (box36647_10_gram630_run32.bind (run row36647Orientation.signs 8 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a9619561)) = box36647_10_gram630_run40 := by decide +kernel

private def box36647_10_gram630_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram630_run40.bind (run row36647Orientation.signs 8 0x874287323210319782a6749672a5a76532a47694935491547154))).map Grid.toRows)
private def box36647_10_gram630_run48 : Option (Grid 11) := box36647_10_gram630_run48Rows.map Grid.ofRows
private theorem box36647_10_gram630_run48_eq : (box36647_10_gram630_run40.bind (run row36647Orientation.signs 8 0x874287323210319782a6749672a5a76532a47694935491547154)) = box36647_10_gram630_run48 := by decide +kernel

private def box36647_10_gram630_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram630_run48.bind (run row36647Orientation.signs 5 0x874287323210319782a6))).map Grid.toRows)
private def box36647_10_gram630_run56 : Option (Grid 11) := box36647_10_gram630_run56Rows.map Grid.ofRows
private theorem box36647_10_gram630_run56_eq : (box36647_10_gram630_run48.bind (run row36647Orientation.signs 5 0x874287323210319782a6)) = box36647_10_gram630_run56 := by decide +kernel

private theorem box36647_10_gram630_run : box36647_10_gram628_right.bind (run row36647Orientation.signs 61 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496927672a5769431849154a79295628742a34293a192a1a791a961956174514051502186a981a982a642a6a465a265a16571652165986486549154615461529561) = box36647_10_gram630_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496927672a5769431849154a79295628742a34293a192a1a791a961956174514051502186a981a982a642a6a465a265a16571652165986486549154615461529561 box36647_10_gram630_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496927672a5769431849154a79295628742a34293a192a1a791a961956174514051502186a981a982a642a6a465a265a165 box36647_10_gram630_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496927672a5769431849154a79295628742a34293a192a1a791a961956174514051 box36647_10_gram630_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496927672a5769431849154a79295628742 box36647_10_gram630_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496 box36647_10_gram630_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a9619561 box36647_10_gram630_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x874287323210319782a6749672a5a76532a47694935491547154 box36647_10_gram630_run48_eq (box36647_10_gram630_run56_eq)))))))

def box36647_10_gram630 : Tree 11 := .close 61 0x874287323210319782a6749672a5a76532a476949354915471547492748243829562873292a1a961956132403120321086a943a8539782a67496927672a5769431849154a79295628742a34293a192a1a791a961956174514051502186a981a982a642a6a465a265a16571652165986486549154615461529561
private theorem box36647_10_gram630_checked : box36647_10_gram630.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram628_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram630_run (by decide +kernel)

def box36647_10_gram628 : Tree 11 := .split 31 0x86a9986486a99864321086a998643120321086a94372504292a1a9614051502131209276a1652165769491547154615442a6a49674656184986495648654 5 6 (92480997350718) box36647_10_gram629 box36647_10_gram630
private theorem box36647_10_gram628_checked : box36647_10_gram628.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram627_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram628_run box36647_10_gram628_left_eq box36647_10_gram628_right_eq box36647_10_gram629_checked box36647_10_gram630_checked

private def box36647_10_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram627_right.bind (run row36647Orientation.signs 7 0x5164615464526152654242a6a465))).map Grid.toRows)
private def box36647_10_gram631_run0 : Option (Grid 11) := box36647_10_gram631_run0Rows.map Grid.ofRows
private theorem box36647_10_gram631_run0_eq : (box36647_10_gram627_right.bind (run row36647Orientation.signs 7 0x5164615464526152654242a6a465)) = box36647_10_gram631_run0 := by decide +kernel

private theorem box36647_10_gram631_run : box36647_10_gram627_right.bind (run row36647Orientation.signs 7 0x5164615464526152654242a6a465) = box36647_10_gram631_run0 :=
  box36647_10_gram631_run0_eq

def box36647_10_gram631 : Tree 11 := .close 7 0x5164615464526152654242a6a465
private theorem box36647_10_gram631_checked : box36647_10_gram631.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram627_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram631_run (by decide +kernel)

def box36647_10_gram627 : Tree 11 := .split 14 0x81a99154a96182542154615242512154425121a99864956486549154 4 6 (-186420925855644) box36647_10_gram628 box36647_10_gram631
private theorem box36647_10_gram627_checked : box36647_10_gram627.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram626_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram627_run box36647_10_gram627_left_eq box36647_10_gram627_right_eq box36647_10_gram628_checked box36647_10_gram631_checked

private def box36647_10_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram626_right.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254915471549562a45261529561745142517165216592a46184915481546152a05285425042425181a921a982a69276a465a96498649564865476549154a4524251))).map Grid.toRows)
private def box36647_10_gram632_run0 : Option (Grid 11) := box36647_10_gram632_run0Rows.map Grid.ofRows
private theorem box36647_10_gram632_run0_eq : (box36647_10_gram626_right.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254915471549562a45261529561745142517165216592a46184915481546152a05285425042425181a921a982a69276a465a96498649564865476549154a4524251)) = box36647_10_gram632_run0 := by decide +kernel

private def box36647_10_gram632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram632_run0.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254915471549562a45261529561745142517165216592a46184915481546152a05285425042425181a921a982a69276a465))).map Grid.toRows)
private def box36647_10_gram632_run8 : Option (Grid 11) := box36647_10_gram632_run8Rows.map Grid.ofRows
private theorem box36647_10_gram632_run8_eq : (box36647_10_gram632_run0.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254915471549562a45261529561745142517165216592a46184915481546152a05285425042425181a921a982a69276a465)) = box36647_10_gram632_run8 := by decide +kernel

private def box36647_10_gram632_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram632_run8.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254915471549562a45261529561745142517165216592a46184915481546152a052))).map Grid.toRows)
private def box36647_10_gram632_run16 : Option (Grid 11) := box36647_10_gram632_run16Rows.map Grid.ofRows
private theorem box36647_10_gram632_run16_eq : (box36647_10_gram632_run8.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254915471549562a45261529561745142517165216592a46184915481546152a052)) = box36647_10_gram632_run16 := by decide +kernel

private def box36647_10_gram632_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram632_run16.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254915471549562a4526152956174514251))).map Grid.toRows)
private def box36647_10_gram632_run24 : Option (Grid 11) := box36647_10_gram632_run24Rows.map Grid.ofRows
private theorem box36647_10_gram632_run24_eq : (box36647_10_gram632_run16.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254915471549562a4526152956174514251)) = box36647_10_gram632_run24 := by decide +kernel

private def box36647_10_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram632_run24.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254))).map Grid.toRows)
private def box36647_10_gram632_run32 : Option (Grid 11) := box36647_10_gram632_run32Rows.map Grid.ofRows
private theorem box36647_10_gram632_run32_eq : (box36647_10_gram632_run24.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254)) = box36647_10_gram632_run32 := by decide +kernel

private def box36647_10_gram632_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram632_run32.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a961956174969154715495627691))).map Grid.toRows)
private def box36647_10_gram632_run40 : Option (Grid 11) := box36647_10_gram632_run40Rows.map Grid.ofRows
private theorem box36647_10_gram632_run40_eq : (box36647_10_gram632_run32.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a961956174969154715495627691)) = box36647_10_gram632_run40 := by decide +kernel

private def box36647_10_gram632_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram632_run40.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a1))).map Grid.toRows)
private def box36647_10_gram632_run48 : Option (Grid 11) := box36647_10_gram632_run48Rows.map Grid.ofRows
private theorem box36647_10_gram632_run48_eq : (box36647_10_gram632_run40.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a1)) = box36647_10_gram632_run48 := by decide +kernel

private def box36647_10_gram632_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram632_run48.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a1))).map Grid.toRows)
private def box36647_10_gram632_run56 : Option (Grid 11) := box36647_10_gram632_run56Rows.map Grid.ofRows
private theorem box36647_10_gram632_run56_eq : (box36647_10_gram632_run48.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a1)) = box36647_10_gram632_run56 := by decide +kernel

private def box36647_10_gram632_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram632_run56.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a9619561915471549562))).map Grid.toRows)
private def box36647_10_gram632_run64 : Option (Grid 11) := box36647_10_gram632_run64Rows.map Grid.ofRows
private theorem box36647_10_gram632_run64_eq : (box36647_10_gram632_run56.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a9619561915471549562)) = box36647_10_gram632_run64 := by decide +kernel

private def box36647_10_gram632_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram632_run64.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a59154))).map Grid.toRows)
private def box36647_10_gram632_run72 : Option (Grid 11) := box36647_10_gram632_run72Rows.map Grid.ofRows
private theorem box36647_10_gram632_run72_eq : (box36647_10_gram632_run64.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a59154)) = box36647_10_gram632_run72 := by decide +kernel

private def box36647_10_gram632_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram632_run72.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a7657694915471547492437295625042))).map Grid.toRows)
private def box36647_10_gram632_run80 : Option (Grid 11) := box36647_10_gram632_run80Rows.map Grid.ofRows
private theorem box36647_10_gram632_run80_eq : (box36647_10_gram632_run72.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a7657694915471547492437295625042)) = box36647_10_gram632_run80 := by decide +kernel

private def box36647_10_gram632_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram632_run80.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475))).map Grid.toRows)
private def box36647_10_gram632_run88 : Option (Grid 11) := box36647_10_gram632_run88Rows.map Grid.ofRows
private theorem box36647_10_gram632_run88_eq : (box36647_10_gram632_run80.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475)) = box36647_10_gram632_run88 := by decide +kernel

private def box36647_10_gram632_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram632_run88.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492))).map Grid.toRows)
private def box36647_10_gram632_run96 : Option (Grid 11) := box36647_10_gram632_run96Rows.map Grid.ofRows
private theorem box36647_10_gram632_run96_eq : (box36647_10_gram632_run88.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492)) = box36647_10_gram632_run96 := by decide +kernel

private def box36647_10_gram632_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram632_run96.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042))).map Grid.toRows)
private def box36647_10_gram632_run104 : Option (Grid 11) := box36647_10_gram632_run104Rows.map Grid.ofRows
private theorem box36647_10_gram632_run104_eq : (box36647_10_gram632_run96.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042)) = box36647_10_gram632_run104 := by decide +kernel

private def box36647_10_gram632_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram632_run104.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a8))).map Grid.toRows)
private def box36647_10_gram632_run112 : Option (Grid 11) := box36647_10_gram632_run112Rows.map Grid.ofRows
private theorem box36647_10_gram632_run112_eq : (box36647_10_gram632_run104.bind (run row36647Orientation.signs 8 0x2084408382738073438270828732324080a943a890a8)) = box36647_10_gram632_run112 := by decide +kernel

private def box36647_10_gram632_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram632_run112.bind (run row36647Orientation.signs 3 0x208440838273))).map Grid.toRows)
private def box36647_10_gram632_run120 : Option (Grid 11) := box36647_10_gram632_run120Rows.map Grid.ofRows
private theorem box36647_10_gram632_run120_eq : (box36647_10_gram632_run112.bind (run row36647Orientation.signs 3 0x208440838273)) = box36647_10_gram632_run120 := by decide +kernel

private theorem box36647_10_gram632_run : box36647_10_gram626_right.bind (run row36647Orientation.signs 123 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254915471549562a45261529561745142517165216592a46184915481546152a05285425042425181a921a982a69276a465a96498649564865476549154a4524251) = box36647_10_gram632_run120 :=
  run_from_eq row36647Orientation.signs 8 115 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254915471549562a45261529561745142517165216592a46184915481546152a05285425042425181a921a982a69276a465a96498649564865476549154a4524251 box36647_10_gram632_run0_eq (run_from_eq row36647Orientation.signs 8 107 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254915471549562a45261529561745142517165216592a46184915481546152a05285425042425181a921a982a69276a465 box36647_10_gram632_run8_eq (run_from_eq row36647Orientation.signs 8 99 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254915471549562a45261529561745142517165216592a46184915481546152a052 box36647_10_gram632_run16_eq (run_from_eq row36647Orientation.signs 8 91 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254915471549562a4526152956174514251 box36647_10_gram632_run24_eq (run_from_eq row36647Orientation.signs 8 83 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254 box36647_10_gram632_run32_eq (run_from_eq row36647Orientation.signs 8 75 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a961956174969154715495627691 box36647_10_gram632_run40_eq (run_from_eq row36647Orientation.signs 8 67 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a1 box36647_10_gram632_run48_eq (run_from_eq row36647Orientation.signs 8 59 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a1 box36647_10_gram632_run56_eq (run_from_eq row36647Orientation.signs 8 51 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a9619561915471549562 box36647_10_gram632_run64_eq (run_from_eq row36647Orientation.signs 8 43 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a59154 box36647_10_gram632_run72_eq (run_from_eq row36647Orientation.signs 8 35 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a7657694915471547492437295625042 box36647_10_gram632_run80_eq (run_from_eq row36647Orientation.signs 8 27 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475 box36647_10_gram632_run88_eq (run_from_eq row36647Orientation.signs 8 19 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492 box36647_10_gram632_run96_eq (run_from_eq row36647Orientation.signs 8 11 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042 box36647_10_gram632_run104_eq (run_from_eq row36647Orientation.signs 8 3 0x2084408382738073438270828732324080a943a890a8 box36647_10_gram632_run112_eq (box36647_10_gram632_run120_eq)))))))))))))))

def box36647_10_gram632 : Tree 11 := .close 123 0x2084408382738073438270828732324080a943a890a842969276a084807398428742a342a042704292a176914051327043a8a4757492a3427042504240514296927672a5a475a765769491547154749243729562504292a1a961956174964296927672a5915492a1a7917691a961956191547154956292a1a9619561749692769154956292a17691a9619561927691547154956292a17691a9619561749691547154956276919561745190419276716592a476948254915471549562a45261529561745142517165216592a46184915481546152a05285425042425181a921a982a69276a465a96498649564865476549154a4524251
private theorem box36647_10_gram632_checked : box36647_10_gram632.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram626_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram632_run (by decide +kernel)

def box36647_10_gram626 : Tree 11 := .split 9 0x21a9a964915442a69276a465a26595647652 4 5 (111268983051703) box36647_10_gram627 box36647_10_gram632
private theorem box36647_10_gram626_checked : box36647_10_gram626.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram618_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram626_run box36647_10_gram626_left_eq box36647_10_gram626_right_eq box36647_10_gram627_checked box36647_10_gram632_checked

def box36647_10_gram618 : Tree 11 := .split 1 0xa496 5 6 (86218335450390) box36647_10_gram619 box36647_10_gram626
private theorem box36647_10_gram618_checked : box36647_10_gram618.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram617_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram618_run box36647_10_gram618_left_eq box36647_10_gram618_right_eq box36647_10_gram619_checked box36647_10_gram626_checked

private theorem box36647_10_gram633_run : box36647_10_gram617_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram617_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram617_right

private def box36647_10_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram617_right 0 0 5 6 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram633_left : Option (Grid 11) := box36647_10_gram633_leftRows.map Grid.ofRows
private theorem box36647_10_gram633_left_eq : splitChild? row36647Orientation.signs box36647_10_gram617_right 0 0 5 6 (86218335450390) false = box36647_10_gram633_left := by decide +kernel

private def box36647_10_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram617_right 0 0 5 6 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram633_right : Option (Grid 11) := box36647_10_gram633_rightRows.map Grid.ofRows
private theorem box36647_10_gram633_right_eq : splitChild? row36647Orientation.signs box36647_10_gram617_right 0 0 5 6 (86218335450390) true = box36647_10_gram633_right := by decide +kernel

private def box36647_10_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram633_left.bind (run row36647Orientation.signs 8 0x6542425121a661949154615242a6a4659564))).map Grid.toRows)
private def box36647_10_gram634_run0 : Option (Grid 11) := box36647_10_gram634_run0Rows.map Grid.ofRows
private theorem box36647_10_gram634_run0_eq : (box36647_10_gram633_left.bind (run row36647Orientation.signs 8 0x6542425121a661949154615242a6a4659564)) = box36647_10_gram634_run0 := by decide +kernel

private def box36647_10_gram634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram634_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_10_gram634_run8 : Option (Grid 11) := box36647_10_gram634_run8Rows.map Grid.ofRows
private theorem box36647_10_gram634_run8_eq : (box36647_10_gram634_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_10_gram634_run8 := by decide +kernel

private theorem box36647_10_gram634_run : box36647_10_gram633_left.bind (run row36647Orientation.signs 9 0x6542425121a661949154615242a6a4659564) = box36647_10_gram634_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425121a661949154615242a6a4659564 box36647_10_gram634_run0_eq (box36647_10_gram634_run8_eq)

def box36647_10_gram634 : Tree 11 := .close 9 0x6542425121a661949154615242a6a4659564
private theorem box36647_10_gram634_checked : box36647_10_gram634.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram633_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram634_run (by decide +kernel)

private def box36647_10_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram633_right.bind (run row36647Orientation.signs 8 0x4251542142a6a2652154a4526542425121a9a964915442a6a465a2659564))).map Grid.toRows)
private def box36647_10_gram635_run0 : Option (Grid 11) := box36647_10_gram635_run0Rows.map Grid.ofRows
private theorem box36647_10_gram635_run0_eq : (box36647_10_gram633_right.bind (run row36647Orientation.signs 8 0x4251542142a6a2652154a4526542425121a9a964915442a6a465a2659564)) = box36647_10_gram635_run0 := by decide +kernel

private def box36647_10_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram635_run0.bind (run row36647Orientation.signs 7 0x4251542142a6a2652154a4526542))).map Grid.toRows)
private def box36647_10_gram635_run8 : Option (Grid 11) := box36647_10_gram635_run8Rows.map Grid.ofRows
private theorem box36647_10_gram635_run8_eq : (box36647_10_gram635_run0.bind (run row36647Orientation.signs 7 0x4251542142a6a2652154a4526542)) = box36647_10_gram635_run8 := by decide +kernel

private theorem box36647_10_gram635_run : box36647_10_gram633_right.bind (run row36647Orientation.signs 15 0x4251542142a6a2652154a4526542425121a9a964915442a6a465a2659564) = box36647_10_gram635_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x4251542142a6a2652154a4526542425121a9a964915442a6a465a2659564 box36647_10_gram635_run0_eq (box36647_10_gram635_run8_eq)

def box36647_10_gram635 : Tree 11 := .close 15 0x4251542142a6a2652154a4526542425121a9a964915442a6a465a2659564
private theorem box36647_10_gram635_checked : box36647_10_gram635.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram633_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram635_run (by decide +kernel)

def box36647_10_gram633 : Tree 11 := .split 0 0x0 5 6 (86218335450390) box36647_10_gram634 box36647_10_gram635
private theorem box36647_10_gram633_checked : box36647_10_gram633.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram617_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram633_run box36647_10_gram633_left_eq box36647_10_gram633_right_eq box36647_10_gram634_checked box36647_10_gram635_checked

def box36647_10_gram617 : Tree 11 := .split 0 0x0 4 6 (-173895602054987) box36647_10_gram618 box36647_10_gram633
theorem box36647_10_gram617_checked : box36647_10_gram617.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram616_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram617_run box36647_10_gram617_left_eq box36647_10_gram617_right_eq box36647_10_gram618_checked box36647_10_gram633_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
