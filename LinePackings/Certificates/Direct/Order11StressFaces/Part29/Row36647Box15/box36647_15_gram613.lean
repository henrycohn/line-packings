module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_15_gram613_run : box36647_15_gram527_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram527_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram527_right

private def box36647_15_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram527_right 0 0 5 6 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram613_left : Option (Grid 11) := box36647_15_gram613_leftRows.map Grid.ofRows
private theorem box36647_15_gram613_left_eq : splitChild? row36647Orientation.signs box36647_15_gram527_right 0 0 5 6 (127423732327198) false = box36647_15_gram613_left := by decide +kernel

private def box36647_15_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram527_right 0 0 5 6 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram613_right : Option (Grid 11) := box36647_15_gram613_rightRows.map Grid.ofRows
private theorem box36647_15_gram613_right_eq : splitChild? row36647Orientation.signs box36647_15_gram527_right 0 0 5 6 (127423732327198) true = box36647_15_gram613_right := by decide +kernel

private def box36647_15_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram613_left.bind (run row36647Orientation.signs 8 0x2165615221a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_15_gram614_run0 : Option (Grid 11) := box36647_15_gram614_run0Rows.map Grid.ofRows
private theorem box36647_15_gram614_run0_eq : (box36647_15_gram613_left.bind (run row36647Orientation.signs 8 0x2165615221a642656194915442a6a2659564)) = box36647_15_gram614_run0 := by decide +kernel

private def box36647_15_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram614_run0.bind (run row36647Orientation.signs 1 0x2165))).map Grid.toRows)
private def box36647_15_gram614_run8 : Option (Grid 11) := box36647_15_gram614_run8Rows.map Grid.ofRows
private theorem box36647_15_gram614_run8_eq : (box36647_15_gram614_run0.bind (run row36647Orientation.signs 1 0x2165)) = box36647_15_gram614_run8 := by decide +kernel

private theorem box36647_15_gram614_run : box36647_15_gram613_left.bind (run row36647Orientation.signs 9 0x2165615221a642656194915442a6a2659564) = box36647_15_gram614_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x2165615221a642656194915442a6a2659564 box36647_15_gram614_run0_eq (box36647_15_gram614_run8_eq)

private def box36647_15_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram614_run8 0 0 4 5 (41473249224938) false).map Grid.toRows)
private def box36647_15_gram614_left : Option (Grid 11) := box36647_15_gram614_leftRows.map Grid.ofRows
private theorem box36647_15_gram614_left_eq : splitChild? row36647Orientation.signs box36647_15_gram614_run8 0 0 4 5 (41473249224938) false = box36647_15_gram614_left := by decide +kernel

private def box36647_15_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram614_run8 0 0 4 5 (41473249224938) true).map Grid.toRows)
private def box36647_15_gram614_right : Option (Grid 11) := box36647_15_gram614_rightRows.map Grid.ofRows
private theorem box36647_15_gram614_right_eq : splitChild? row36647Orientation.signs box36647_15_gram614_run8 0 0 4 5 (41473249224938) true = box36647_15_gram614_right := by decide +kernel

private def box36647_15_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram614_left.bind (run row36647Orientation.signs 8 0xa051405150212154a452a465426564524251))).map Grid.toRows)
private def box36647_15_gram615_run0 : Option (Grid 11) := box36647_15_gram615_run0Rows.map Grid.ofRows
private theorem box36647_15_gram615_run0_eq : (box36647_15_gram614_left.bind (run row36647Orientation.signs 8 0xa051405150212154a452a465426564524251)) = box36647_15_gram615_run0 := by decide +kernel

private def box36647_15_gram615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram615_run0.bind (run row36647Orientation.signs 1 0xa051))).map Grid.toRows)
private def box36647_15_gram615_run8 : Option (Grid 11) := box36647_15_gram615_run8Rows.map Grid.ofRows
private theorem box36647_15_gram615_run8_eq : (box36647_15_gram615_run0.bind (run row36647Orientation.signs 1 0xa051)) = box36647_15_gram615_run8 := by decide +kernel

private theorem box36647_15_gram615_run : box36647_15_gram614_left.bind (run row36647Orientation.signs 9 0xa051405150212154a452a465426564524251) = box36647_15_gram615_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa051405150212154a452a465426564524251 box36647_15_gram615_run0_eq (box36647_15_gram615_run8_eq)

private def box36647_15_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram615_run8 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram615_left : Option (Grid 11) := box36647_15_gram615_leftRows.map Grid.ofRows
private theorem box36647_15_gram615_left_eq : splitChild? row36647Orientation.signs box36647_15_gram615_run8 0 0 5 6 (115145091884018) false = box36647_15_gram615_left := by decide +kernel

private def box36647_15_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram615_run8 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram615_right : Option (Grid 11) := box36647_15_gram615_rightRows.map Grid.ofRows
private theorem box36647_15_gram615_right_eq : splitChild? row36647Orientation.signs box36647_15_gram615_run8 0 0 5 6 (115145091884018) true = box36647_15_gram615_right := by decide +kernel

private def box36647_15_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram615_left.bind (run row36647Orientation.signs 8 0x72547492904192547254915490a1a061506140518041a02181a6749586a4869495649164a452645260525021a2654265a165216561546152))).map Grid.toRows)
private def box36647_15_gram616_run0 : Option (Grid 11) := box36647_15_gram616_run0Rows.map Grid.ofRows
private theorem box36647_15_gram616_run0_eq : (box36647_15_gram615_left.bind (run row36647Orientation.signs 8 0x72547492904192547254915490a1a061506140518041a02181a6749586a4869495649164a452645260525021a2654265a165216561546152)) = box36647_15_gram616_run0 := by decide +kernel

private def box36647_15_gram616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram616_run0.bind (run row36647Orientation.signs 8 0x72547492904192547254915490a1a061506140518041a02181a6749586a4869495649164a4526452))).map Grid.toRows)
private def box36647_15_gram616_run8 : Option (Grid 11) := box36647_15_gram616_run8Rows.map Grid.ofRows
private theorem box36647_15_gram616_run8_eq : (box36647_15_gram616_run0.bind (run row36647Orientation.signs 8 0x72547492904192547254915490a1a061506140518041a02181a6749586a4869495649164a4526452)) = box36647_15_gram616_run8 := by decide +kernel

private def box36647_15_gram616_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram616_run8.bind (run row36647Orientation.signs 8 0x72547492904192547254915490a1a061506140518041a021))).map Grid.toRows)
private def box36647_15_gram616_run16 : Option (Grid 11) := box36647_15_gram616_run16Rows.map Grid.ofRows
private theorem box36647_15_gram616_run16_eq : (box36647_15_gram616_run8.bind (run row36647Orientation.signs 8 0x72547492904192547254915490a1a061506140518041a021)) = box36647_15_gram616_run16 := by decide +kernel

private def box36647_15_gram616_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram616_run16.bind (run row36647Orientation.signs 4 0x7254749290419254))).map Grid.toRows)
private def box36647_15_gram616_run24 : Option (Grid 11) := box36647_15_gram616_run24Rows.map Grid.ofRows
private theorem box36647_15_gram616_run24_eq : (box36647_15_gram616_run16.bind (run row36647Orientation.signs 4 0x7254749290419254)) = box36647_15_gram616_run24 := by decide +kernel

private theorem box36647_15_gram616_run : box36647_15_gram615_left.bind (run row36647Orientation.signs 28 0x72547492904192547254915490a1a061506140518041a02181a6749586a4869495649164a452645260525021a2654265a165216561546152) = box36647_15_gram616_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x72547492904192547254915490a1a061506140518041a02181a6749586a4869495649164a452645260525021a2654265a165216561546152 box36647_15_gram616_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x72547492904192547254915490a1a061506140518041a02181a6749586a4869495649164a4526452 box36647_15_gram616_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x72547492904192547254915490a1a061506140518041a021 box36647_15_gram616_run16_eq (box36647_15_gram616_run24_eq)))

private def box36647_15_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram616_run24 0 0 4 6 (-169053484725284) false).map Grid.toRows)
private def box36647_15_gram616_left : Option (Grid 11) := box36647_15_gram616_leftRows.map Grid.ofRows
private theorem box36647_15_gram616_left_eq : splitChild? row36647Orientation.signs box36647_15_gram616_run24 0 0 4 6 (-169053484725284) false = box36647_15_gram616_left := by decide +kernel

private def box36647_15_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram616_run24 0 0 4 6 (-169053484725284) true).map Grid.toRows)
private def box36647_15_gram616_right : Option (Grid 11) := box36647_15_gram616_rightRows.map Grid.ofRows
private theorem box36647_15_gram616_right_eq : splitChild? row36647Orientation.signs box36647_15_gram616_run24 0 0 4 6 (-169053484725284) true = box36647_15_gram616_right := by decide +kernel

private def box36647_15_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram616_left.bind (run row36647Orientation.signs 8 0xa120a0989075a96498647083a452874290a1a0215021821082a980a982a642a681a67495a465a165216586948194a964986495649164725461547492))).map Grid.toRows)
private def box36647_15_gram617_run0 : Option (Grid 11) := box36647_15_gram617_run0Rows.map Grid.ofRows
private theorem box36647_15_gram617_run0_eq : (box36647_15_gram616_left.bind (run row36647Orientation.signs 8 0xa120a0989075a96498647083a452874290a1a0215021821082a980a982a642a681a67495a465a165216586948194a964986495649164725461547492)) = box36647_15_gram617_run0 := by decide +kernel

private def box36647_15_gram617_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram617_run0.bind (run row36647Orientation.signs 8 0xa120a0989075a96498647083a452874290a1a0215021821082a980a982a642a681a67495a465a16521658694))).map Grid.toRows)
private def box36647_15_gram617_run8 : Option (Grid 11) := box36647_15_gram617_run8Rows.map Grid.ofRows
private theorem box36647_15_gram617_run8_eq : (box36647_15_gram617_run0.bind (run row36647Orientation.signs 8 0xa120a0989075a96498647083a452874290a1a0215021821082a980a982a642a681a67495a465a16521658694)) = box36647_15_gram617_run8 := by decide +kernel

private def box36647_15_gram617_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram617_run8.bind (run row36647Orientation.signs 8 0xa120a0989075a96498647083a452874290a1a0215021821082a980a9))).map Grid.toRows)
private def box36647_15_gram617_run16 : Option (Grid 11) := box36647_15_gram617_run16Rows.map Grid.ofRows
private theorem box36647_15_gram617_run16_eq : (box36647_15_gram617_run8.bind (run row36647Orientation.signs 8 0xa120a0989075a96498647083a452874290a1a0215021821082a980a9)) = box36647_15_gram617_run16 := by decide +kernel

private def box36647_15_gram617_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram617_run16.bind (run row36647Orientation.signs 6 0xa120a0989075a96498647083))).map Grid.toRows)
private def box36647_15_gram617_run24 : Option (Grid 11) := box36647_15_gram617_run24Rows.map Grid.ofRows
private theorem box36647_15_gram617_run24_eq : (box36647_15_gram617_run16.bind (run row36647Orientation.signs 6 0xa120a0989075a96498647083)) = box36647_15_gram617_run24 := by decide +kernel

private theorem box36647_15_gram617_run : box36647_15_gram616_left.bind (run row36647Orientation.signs 30 0xa120a0989075a96498647083a452874290a1a0215021821082a980a982a642a681a67495a465a165216586948194a964986495649164725461547492) = box36647_15_gram617_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0xa120a0989075a96498647083a452874290a1a0215021821082a980a982a642a681a67495a465a165216586948194a964986495649164725461547492 box36647_15_gram617_run0_eq (run_from_eq row36647Orientation.signs 8 14 0xa120a0989075a96498647083a452874290a1a0215021821082a980a982a642a681a67495a465a16521658694 box36647_15_gram617_run8_eq (run_from_eq row36647Orientation.signs 8 6 0xa120a0989075a96498647083a452874290a1a0215021821082a980a9 box36647_15_gram617_run16_eq (box36647_15_gram617_run24_eq)))

def box36647_15_gram617 : Tree 11 := .close 30 0xa120a0989075a96498647083a452874290a1a0215021821082a980a982a642a681a67495a465a165216586948194a964986495649164725461547492
private theorem box36647_15_gram617_checked : box36647_15_gram617.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram616_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram617_run (by decide +kernel)

private def box36647_15_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram616_right.bind (run row36647Orientation.signs 8 0x907550749054708380738742405195415021821082a980a982a681a621a67495a265a1658194a96498649564916461546541))).map Grid.toRows)
private def box36647_15_gram618_run0 : Option (Grid 11) := box36647_15_gram618_run0Rows.map Grid.ofRows
private theorem box36647_15_gram618_run0_eq : (box36647_15_gram616_right.bind (run row36647Orientation.signs 8 0x907550749054708380738742405195415021821082a980a982a681a621a67495a265a1658194a96498649564916461546541)) = box36647_15_gram618_run0 := by decide +kernel

private def box36647_15_gram618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram618_run0.bind (run row36647Orientation.signs 8 0x907550749054708380738742405195415021821082a980a982a681a621a67495a265))).map Grid.toRows)
private def box36647_15_gram618_run8 : Option (Grid 11) := box36647_15_gram618_run8Rows.map Grid.ofRows
private theorem box36647_15_gram618_run8_eq : (box36647_15_gram618_run0.bind (run row36647Orientation.signs 8 0x907550749054708380738742405195415021821082a980a982a681a621a67495a265)) = box36647_15_gram618_run8 := by decide +kernel

private def box36647_15_gram618_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram618_run8.bind (run row36647Orientation.signs 8 0x907550749054708380738742405195415021))).map Grid.toRows)
private def box36647_15_gram618_run16 : Option (Grid 11) := box36647_15_gram618_run16Rows.map Grid.ofRows
private theorem box36647_15_gram618_run16_eq : (box36647_15_gram618_run8.bind (run row36647Orientation.signs 8 0x907550749054708380738742405195415021)) = box36647_15_gram618_run16 := by decide +kernel

private def box36647_15_gram618_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram618_run16.bind (run row36647Orientation.signs 1 0x9075))).map Grid.toRows)
private def box36647_15_gram618_run24 : Option (Grid 11) := box36647_15_gram618_run24Rows.map Grid.ofRows
private theorem box36647_15_gram618_run24_eq : (box36647_15_gram618_run16.bind (run row36647Orientation.signs 1 0x9075)) = box36647_15_gram618_run24 := by decide +kernel

private theorem box36647_15_gram618_run : box36647_15_gram616_right.bind (run row36647Orientation.signs 25 0x907550749054708380738742405195415021821082a980a982a681a621a67495a265a1658194a96498649564916461546541) = box36647_15_gram618_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x907550749054708380738742405195415021821082a980a982a681a621a67495a265a1658194a96498649564916461546541 box36647_15_gram618_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x907550749054708380738742405195415021821082a980a982a681a621a67495a265 box36647_15_gram618_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x907550749054708380738742405195415021 box36647_15_gram618_run16_eq (box36647_15_gram618_run24_eq)))

def box36647_15_gram618 : Tree 11 := .close 25 0x907550749054708380738742405195415021821082a980a982a681a621a67495a265a1658194a96498649564916461546541
private theorem box36647_15_gram618_checked : box36647_15_gram618.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram616_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram618_run (by decide +kernel)

def box36647_15_gram616 : Tree 11 := .split 28 0x72547492904192547254915490a1a061506140518041a02181a6749586a4869495649164a452645260525021a2654265a165216561546152 4 6 (-169053484725284) box36647_15_gram617 box36647_15_gram618
private theorem box36647_15_gram616_checked : box36647_15_gram616.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram615_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram616_run box36647_15_gram616_left_eq box36647_15_gram616_right_eq box36647_15_gram617_checked box36647_15_gram618_checked

private def box36647_15_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram615_right.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194a96498649564916472549154a4526452605290a1a961a061506190418041a021502181a67495a465a2654265a165216586a48694956491646154645261526052))).map Grid.toRows)
private def box36647_15_gram619_run0 : Option (Grid 11) := box36647_15_gram619_run0Rows.map Grid.ofRows
private theorem box36647_15_gram619_run0_eq : (box36647_15_gram615_right.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194a96498649564916472549154a4526452605290a1a961a061506190418041a021502181a67495a465a2654265a165216586a48694956491646154645261526052)) = box36647_15_gram619_run0 := by decide +kernel

private def box36647_15_gram619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram619_run0.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194a96498649564916472549154a4526452605290a1a961a061506190418041a021502181a67495a465a2654265a1652165))).map Grid.toRows)
private def box36647_15_gram619_run8 : Option (Grid 11) := box36647_15_gram619_run8Rows.map Grid.ofRows
private theorem box36647_15_gram619_run8_eq : (box36647_15_gram619_run0.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194a96498649564916472549154a4526452605290a1a961a061506190418041a021502181a67495a465a2654265a1652165)) = box36647_15_gram619_run8 := by decide +kernel

private def box36647_15_gram619_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram619_run8.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194a96498649564916472549154a4526452605290a1a961a061506190418041a021))).map Grid.toRows)
private def box36647_15_gram619_run16 : Option (Grid 11) := box36647_15_gram619_run16Rows.map Grid.ofRows
private theorem box36647_15_gram619_run16_eq : (box36647_15_gram619_run8.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194a96498649564916472549154a4526452605290a1a961a061506190418041a021)) = box36647_15_gram619_run16 := by decide +kernel

private def box36647_15_gram619_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram619_run16.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194a96498649564916472549154a4526452))).map Grid.toRows)
private def box36647_15_gram619_run24 : Option (Grid 11) := box36647_15_gram619_run24Rows.map Grid.ofRows
private theorem box36647_15_gram619_run24_eq : (box36647_15_gram619_run16.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194a96498649564916472549154a4526452)) = box36647_15_gram619_run24 := by decide +kernel

private def box36647_15_gram619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram619_run24.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194))).map Grid.toRows)
private def box36647_15_gram619_run32 : Option (Grid 11) := box36647_15_gram619_run32Rows.map Grid.ofRows
private theorem box36647_15_gram619_run32_eq : (box36647_15_gram619_run24.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194)) = box36647_15_gram619_run32 := by decide +kernel

private def box36647_15_gram619_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram619_run32.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120821082a974959864925472549154715470837492874280615061405195418210))).map Grid.toRows)
private def box36647_15_gram619_run40 : Option (Grid 11) := box36647_15_gram619_run40Rows.map Grid.ofRows
private theorem box36647_15_gram619_run40_eq : (box36647_15_gram619_run32.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120821082a974959864925472549154715470837492874280615061405195418210)) = box36647_15_gram619_run40 := by decide +kernel

private def box36647_15_gram619_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram619_run40.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120821082a9749598649254725491547154))).map Grid.toRows)
private def box36647_15_gram619_run48 : Option (Grid 11) := box36647_15_gram619_run48Rows.map Grid.ofRows
private theorem box36647_15_gram619_run48_eq : (box36647_15_gram619_run40.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120821082a9749598649254725491547154)) = box36647_15_gram619_run48 := by decide +kernel

private def box36647_15_gram619_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram619_run48.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120))).map Grid.toRows)
private def box36647_15_gram619_run56 : Option (Grid 11) := box36647_15_gram619_run56Rows.map Grid.ofRows
private theorem box36647_15_gram619_run56_eq : (box36647_15_gram619_run48.bind (run row36647Orientation.signs 8 0xa210a0989075708390728742a9617451954190417120)) = box36647_15_gram619_run56 := by decide +kernel

private def box36647_15_gram619_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram619_run56.bind (run row36647Orientation.signs 3 0xa210a0989075))).map Grid.toRows)
private def box36647_15_gram619_run64 : Option (Grid 11) := box36647_15_gram619_run64Rows.map Grid.ofRows
private theorem box36647_15_gram619_run64_eq : (box36647_15_gram619_run56.bind (run row36647Orientation.signs 3 0xa210a0989075)) = box36647_15_gram619_run64 := by decide +kernel

private theorem box36647_15_gram619_run : box36647_15_gram615_right.bind (run row36647Orientation.signs 67 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194a96498649564916472549154a4526452605290a1a961a061506190418041a021502181a67495a465a2654265a165216586a48694956491646154645261526052) = box36647_15_gram619_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194a96498649564916472549154a4526452605290a1a961a061506190418041a021502181a67495a465a2654265a165216586a48694956491646154645261526052 box36647_15_gram619_run0_eq (run_from_eq row36647Orientation.signs 8 51 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194a96498649564916472549154a4526452605290a1a961a061506190418041a021502181a67495a465a2654265a1652165 box36647_15_gram619_run8_eq (run_from_eq row36647Orientation.signs 8 43 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194a96498649564916472549154a4526452605290a1a961a061506190418041a021 box36647_15_gram619_run16_eq (run_from_eq row36647Orientation.signs 8 35 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194a96498649564916472549154a4526452 box36647_15_gram619_run24_eq (run_from_eq row36647Orientation.signs 8 27 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194 box36647_15_gram619_run32_eq (run_from_eq row36647Orientation.signs 8 19 0xa210a0989075708390728742a9617451954190417120821082a974959864925472549154715470837492874280615061405195418210 box36647_15_gram619_run40_eq (run_from_eq row36647Orientation.signs 8 11 0xa210a0989075708390728742a9617451954190417120821082a9749598649254725491547154 box36647_15_gram619_run48_eq (run_from_eq row36647Orientation.signs 8 3 0xa210a0989075708390728742a9617451954190417120 box36647_15_gram619_run56_eq (box36647_15_gram619_run64_eq))))))))

def box36647_15_gram619 : Tree 11 := .close 67 0xa210a0989075708390728742a9617451954190417120821082a97495986492547254915471547083749287428061506140519541821080a992a682a681a6749586a486948194a96498649564916472549154a4526452605290a1a961a061506190418041a021502181a67495a465a2654265a165216586a48694956491646154645261526052
private theorem box36647_15_gram619_checked : box36647_15_gram619.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram615_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram619_run (by decide +kernel)

def box36647_15_gram615 : Tree 11 := .split 9 0xa051405150212154a452a465426564524251 5 6 (115145091884018) box36647_15_gram616 box36647_15_gram619
private theorem box36647_15_gram615_checked : box36647_15_gram615.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram614_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram615_run box36647_15_gram615_left_eq box36647_15_gram615_right_eq box36647_15_gram616_checked box36647_15_gram619_checked

private def box36647_15_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram614_right.bind (run row36647Orientation.signs 8 0x54626542654142a66154a45264524251))).map Grid.toRows)
private def box36647_15_gram620_run0 : Option (Grid 11) := box36647_15_gram620_run0Rows.map Grid.ofRows
private theorem box36647_15_gram620_run0_eq : (box36647_15_gram614_right.bind (run row36647Orientation.signs 8 0x54626542654142a66154a45264524251)) = box36647_15_gram620_run0 := by decide +kernel

private theorem box36647_15_gram620_run : box36647_15_gram614_right.bind (run row36647Orientation.signs 8 0x54626542654142a66154a45264524251) = box36647_15_gram620_run0 :=
  box36647_15_gram620_run0_eq

def box36647_15_gram620 : Tree 11 := .close 8 0x54626542654142a66154a45264524251
private theorem box36647_15_gram620_checked : box36647_15_gram620.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram614_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram620_run (by decide +kernel)

def box36647_15_gram614 : Tree 11 := .split 9 0x2165615221a642656194915442a6a2659564 4 5 (41473249224938) box36647_15_gram615 box36647_15_gram620
private theorem box36647_15_gram614_checked : box36647_15_gram614.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram613_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram614_run box36647_15_gram614_left_eq box36647_15_gram614_right_eq box36647_15_gram615_checked box36647_15_gram620_checked

private def box36647_15_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram613_right.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_15_gram621_run0 : Option (Grid 11) := box36647_15_gram621_run0Rows.map Grid.ofRows
private theorem box36647_15_gram621_run0_eq : (box36647_15_gram613_right.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_15_gram621_run0 := by decide +kernel

private theorem box36647_15_gram621_run : box36647_15_gram613_right.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_15_gram621_run0 :=
  box36647_15_gram621_run0_eq

private def box36647_15_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram621_run0 0 0 4 5 (41473249224938) false).map Grid.toRows)
private def box36647_15_gram621_left : Option (Grid 11) := box36647_15_gram621_leftRows.map Grid.ofRows
private theorem box36647_15_gram621_left_eq : splitChild? row36647Orientation.signs box36647_15_gram621_run0 0 0 4 5 (41473249224938) false = box36647_15_gram621_left := by decide +kernel

private def box36647_15_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram621_run0 0 0 4 5 (41473249224938) true).map Grid.toRows)
private def box36647_15_gram621_right : Option (Grid 11) := box36647_15_gram621_rightRows.map Grid.ofRows
private theorem box36647_15_gram621_right_eq : splitChild? row36647Orientation.signs box36647_15_gram621_run0 0 0 4 5 (41473249224938) true = box36647_15_gram621_right := by decide +kernel

private def box36647_15_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram621_left.bind (run row36647Orientation.signs 8 0x4051502191542154a062425121659564645261526052425121a66194a964915442659564))).map Grid.toRows)
private def box36647_15_gram622_run0 : Option (Grid 11) := box36647_15_gram622_run0Rows.map Grid.ofRows
private theorem box36647_15_gram622_run0_eq : (box36647_15_gram621_left.bind (run row36647Orientation.signs 8 0x4051502191542154a062425121659564645261526052425121a66194a964915442659564)) = box36647_15_gram622_run0 := by decide +kernel

private def box36647_15_gram622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram622_run0.bind (run row36647Orientation.signs 8 0x4051502191542154a06242512165956464526152))).map Grid.toRows)
private def box36647_15_gram622_run8 : Option (Grid 11) := box36647_15_gram622_run8Rows.map Grid.ofRows
private theorem box36647_15_gram622_run8_eq : (box36647_15_gram622_run0.bind (run row36647Orientation.signs 8 0x4051502191542154a06242512165956464526152)) = box36647_15_gram622_run8 := by decide +kernel

private def box36647_15_gram622_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram622_run8.bind (run row36647Orientation.signs 2 0x40515021))).map Grid.toRows)
private def box36647_15_gram622_run16 : Option (Grid 11) := box36647_15_gram622_run16Rows.map Grid.ofRows
private theorem box36647_15_gram622_run16_eq : (box36647_15_gram622_run8.bind (run row36647Orientation.signs 2 0x40515021)) = box36647_15_gram622_run16 := by decide +kernel

private theorem box36647_15_gram622_run : box36647_15_gram621_left.bind (run row36647Orientation.signs 18 0x4051502191542154a062425121659564645261526052425121a66194a964915442659564) = box36647_15_gram622_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x4051502191542154a062425121659564645261526052425121a66194a964915442659564 box36647_15_gram622_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x4051502191542154a06242512165956464526152 box36647_15_gram622_run8_eq (box36647_15_gram622_run16_eq))

private def box36647_15_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram622_run16 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram622_left : Option (Grid 11) := box36647_15_gram622_leftRows.map Grid.ofRows
private theorem box36647_15_gram622_left_eq : splitChild? row36647Orientation.signs box36647_15_gram622_run16 0 0 5 6 (139702372770378) false = box36647_15_gram622_left := by decide +kernel

private def box36647_15_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram622_run16 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram622_right : Option (Grid 11) := box36647_15_gram622_rightRows.map Grid.ofRows
private theorem box36647_15_gram622_right_eq : splitChild? row36647Orientation.signs box36647_15_gram622_run16 0 0 5 6 (139702372770378) true = box36647_15_gram622_right := by decide +kernel

private def box36647_15_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram622_left.bind (run row36647Orientation.signs 8 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a486948194986495649164725491546154a4526452605290a1a961a061506195419041a021502185a67495a465a2654265a16521658694956491646154645261526052))).map Grid.toRows)
private def box36647_15_gram623_run0 : Option (Grid 11) := box36647_15_gram623_run0Rows.map Grid.ofRows
private theorem box36647_15_gram623_run0_eq : (box36647_15_gram622_left.bind (run row36647Orientation.signs 8 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a486948194986495649164725491546154a4526452605290a1a961a061506195419041a021502185a67495a465a2654265a16521658694956491646154645261526052)) = box36647_15_gram623_run0 := by decide +kernel

private def box36647_15_gram623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram623_run0.bind (run row36647Orientation.signs 8 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a486948194986495649164725491546154a4526452605290a1a961a061506195419041a021502185a67495a465a2654265a165))).map Grid.toRows)
private def box36647_15_gram623_run8 : Option (Grid 11) := box36647_15_gram623_run8Rows.map Grid.ofRows
private theorem box36647_15_gram623_run8_eq : (box36647_15_gram623_run0.bind (run row36647Orientation.signs 8 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a486948194986495649164725491546154a4526452605290a1a961a061506195419041a021502185a67495a465a2654265a165)) = box36647_15_gram623_run8 := by decide +kernel

private def box36647_15_gram623_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram623_run8.bind (run row36647Orientation.signs 8 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a486948194986495649164725491546154a4526452605290a1a961a061506195419041))).map Grid.toRows)
private def box36647_15_gram623_run16 : Option (Grid 11) := box36647_15_gram623_run16Rows.map Grid.ofRows
private theorem box36647_15_gram623_run16_eq : (box36647_15_gram623_run8.bind (run row36647Orientation.signs 8 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a486948194986495649164725491546154a4526452605290a1a961a061506195419041)) = box36647_15_gram623_run16 := by decide +kernel

private def box36647_15_gram623_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram623_run16.bind (run row36647Orientation.signs 8 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a486948194986495649164725491546154a452))).map Grid.toRows)
private def box36647_15_gram623_run24 : Option (Grid 11) := box36647_15_gram623_run24Rows.map Grid.ofRows
private theorem box36647_15_gram623_run24_eq : (box36647_15_gram623_run16.bind (run row36647Orientation.signs 8 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a486948194986495649164725491546154a452)) = box36647_15_gram623_run24 := by decide +kernel

private def box36647_15_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram623_run24.bind (run row36647Orientation.signs 8 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a48694))).map Grid.toRows)
private def box36647_15_gram623_run32 : Option (Grid 11) := box36647_15_gram623_run32Rows.map Grid.ofRows
private theorem box36647_15_gram623_run32_eq : (box36647_15_gram623_run24.bind (run row36647Orientation.signs 8 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a48694)) = box36647_15_gram623_run32 := by decide +kernel

private def box36647_15_gram623_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram623_run32.bind (run row36647Orientation.signs 8 0x84a2a48282909270821082a990a89864925472547083874290a1a961a061806195418210))).map Grid.toRows)
private def box36647_15_gram623_run40 : Option (Grid 11) := box36647_15_gram623_run40Rows.map Grid.ofRows
private theorem box36647_15_gram623_run40_eq : (box36647_15_gram623_run32.bind (run row36647Orientation.signs 8 0x84a2a48282909270821082a990a89864925472547083874290a1a961a061806195418210)) = box36647_15_gram623_run40 := by decide +kernel

private def box36647_15_gram623_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram623_run40.bind (run row36647Orientation.signs 8 0x84a2a48282909270821082a990a8986492547254))).map Grid.toRows)
private def box36647_15_gram623_run48 : Option (Grid 11) := box36647_15_gram623_run48Rows.map Grid.ofRows
private theorem box36647_15_gram623_run48_eq : (box36647_15_gram623_run40.bind (run row36647Orientation.signs 8 0x84a2a48282909270821082a990a8986492547254)) = box36647_15_gram623_run48 := by decide +kernel

private def box36647_15_gram623_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram623_run48.bind (run row36647Orientation.signs 2 0x84a2a482))).map Grid.toRows)
private def box36647_15_gram623_run56 : Option (Grid 11) := box36647_15_gram623_run56Rows.map Grid.ofRows
private theorem box36647_15_gram623_run56_eq : (box36647_15_gram623_run48.bind (run row36647Orientation.signs 2 0x84a2a482)) = box36647_15_gram623_run56 := by decide +kernel

private theorem box36647_15_gram623_run : box36647_15_gram622_left.bind (run row36647Orientation.signs 58 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a486948194986495649164725491546154a4526452605290a1a961a061506195419041a021502185a67495a465a2654265a16521658694956491646154645261526052) = box36647_15_gram623_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a486948194986495649164725491546154a4526452605290a1a961a061506195419041a021502185a67495a465a2654265a16521658694956491646154645261526052 box36647_15_gram623_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a486948194986495649164725491546154a4526452605290a1a961a061506195419041a021502185a67495a465a2654265a165 box36647_15_gram623_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a486948194986495649164725491546154a4526452605290a1a961a061506195419041 box36647_15_gram623_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a486948194986495649164725491546154a452 box36647_15_gram623_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a48694 box36647_15_gram623_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x84a2a48282909270821082a990a89864925472547083874290a1a961a061806195418210 box36647_15_gram623_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x84a2a48282909270821082a990a8986492547254 box36647_15_gram623_run48_eq (box36647_15_gram623_run56_eq)))))))

def box36647_15_gram623 : Tree 11 := .close 58 0x84a2a48282909270821082a990a89864925472547083874290a1a961a06180619541821080a982a681a67495a165806586a486948194986495649164725491546154a4526452605290a1a961a061506195419041a021502185a67495a465a2654265a16521658694956491646154645261526052
private theorem box36647_15_gram623_checked : box36647_15_gram623.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram622_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram623_run (by decide +kernel)

private def box36647_15_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram622_right.bind (run row36647Orientation.signs 8 0xa210a09898549054a9619041804185a981a940a8806586a498549154a961a0615061405185a6a46586a4869495649154a4526452605250615021a2654265a165216598649564615464526152))).map Grid.toRows)
private def box36647_15_gram624_run0 : Option (Grid 11) := box36647_15_gram624_run0Rows.map Grid.ofRows
private theorem box36647_15_gram624_run0_eq : (box36647_15_gram622_right.bind (run row36647Orientation.signs 8 0xa210a09898549054a9619041804185a981a940a8806586a498549154a961a0615061405185a6a46586a4869495649154a4526452605250615021a2654265a165216598649564615464526152)) = box36647_15_gram624_run0 := by decide +kernel

private def box36647_15_gram624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram624_run0.bind (run row36647Orientation.signs 8 0xa210a09898549054a9619041804185a981a940a8806586a498549154a961a0615061405185a6a46586a4869495649154a4526452605250615021a265))).map Grid.toRows)
private def box36647_15_gram624_run8 : Option (Grid 11) := box36647_15_gram624_run8Rows.map Grid.ofRows
private theorem box36647_15_gram624_run8_eq : (box36647_15_gram624_run0.bind (run row36647Orientation.signs 8 0xa210a09898549054a9619041804185a981a940a8806586a498549154a961a0615061405185a6a46586a4869495649154a4526452605250615021a265)) = box36647_15_gram624_run8 := by decide +kernel

private def box36647_15_gram624_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram624_run8.bind (run row36647Orientation.signs 8 0xa210a09898549054a9619041804185a981a940a8806586a498549154a961a0615061405185a6a46586a48694))).map Grid.toRows)
private def box36647_15_gram624_run16 : Option (Grid 11) := box36647_15_gram624_run16Rows.map Grid.ofRows
private theorem box36647_15_gram624_run16_eq : (box36647_15_gram624_run8.bind (run row36647Orientation.signs 8 0xa210a09898549054a9619041804185a981a940a8806586a498549154a961a0615061405185a6a46586a48694)) = box36647_15_gram624_run16 := by decide +kernel

private def box36647_15_gram624_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram624_run16.bind (run row36647Orientation.signs 8 0xa210a09898549054a9619041804185a981a940a8806586a498549154))).map Grid.toRows)
private def box36647_15_gram624_run24 : Option (Grid 11) := box36647_15_gram624_run24Rows.map Grid.ofRows
private theorem box36647_15_gram624_run24_eq : (box36647_15_gram624_run16.bind (run row36647Orientation.signs 8 0xa210a09898549054a9619041804185a981a940a8806586a498549154)) = box36647_15_gram624_run24 := by decide +kernel

private def box36647_15_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram624_run24.bind (run row36647Orientation.signs 6 0xa210a09898549054a9619041))).map Grid.toRows)
private def box36647_15_gram624_run32 : Option (Grid 11) := box36647_15_gram624_run32Rows.map Grid.ofRows
private theorem box36647_15_gram624_run32_eq : (box36647_15_gram624_run24.bind (run row36647Orientation.signs 6 0xa210a09898549054a9619041)) = box36647_15_gram624_run32 := by decide +kernel

private theorem box36647_15_gram624_run : box36647_15_gram622_right.bind (run row36647Orientation.signs 38 0xa210a09898549054a9619041804185a981a940a8806586a498549154a961a0615061405185a6a46586a4869495649154a4526452605250615021a2654265a165216598649564615464526152) = box36647_15_gram624_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0xa210a09898549054a9619041804185a981a940a8806586a498549154a961a0615061405185a6a46586a4869495649154a4526452605250615021a2654265a165216598649564615464526152 box36647_15_gram624_run0_eq (run_from_eq row36647Orientation.signs 8 22 0xa210a09898549054a9619041804185a981a940a8806586a498549154a961a0615061405185a6a46586a4869495649154a4526452605250615021a265 box36647_15_gram624_run8_eq (run_from_eq row36647Orientation.signs 8 14 0xa210a09898549054a9619041804185a981a940a8806586a498549154a961a0615061405185a6a46586a48694 box36647_15_gram624_run16_eq (run_from_eq row36647Orientation.signs 8 6 0xa210a09898549054a9619041804185a981a940a8806586a498549154 box36647_15_gram624_run24_eq (box36647_15_gram624_run32_eq))))

def box36647_15_gram624 : Tree 11 := .close 38 0xa210a09898549054a9619041804185a981a940a8806586a498549154a961a0615061405185a6a46586a4869495649154a4526452605250615021a2654265a165216598649564615464526152
private theorem box36647_15_gram624_checked : box36647_15_gram624.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram622_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram624_run (by decide +kernel)

def box36647_15_gram622 : Tree 11 := .split 18 0x4051502191542154a062425121659564645261526052425121a66194a964915442659564 5 6 (139702372770378) box36647_15_gram623 box36647_15_gram624
private theorem box36647_15_gram622_checked : box36647_15_gram622.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram621_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram622_run box36647_15_gram622_left_eq box36647_15_gram622_right_eq box36647_15_gram623_checked box36647_15_gram624_checked

private def box36647_15_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram621_right.bind (run row36647Orientation.signs 8 0xa06261526052425121a661949154615221a6619495649154))).map Grid.toRows)
private def box36647_15_gram625_run0 : Option (Grid 11) := box36647_15_gram625_run0Rows.map Grid.ofRows
private theorem box36647_15_gram625_run0_eq : (box36647_15_gram621_right.bind (run row36647Orientation.signs 8 0xa06261526052425121a661949154615221a6619495649154)) = box36647_15_gram625_run0 := by decide +kernel

private def box36647_15_gram625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram625_run0.bind (run row36647Orientation.signs 4 0xa062615260524251))).map Grid.toRows)
private def box36647_15_gram625_run8 : Option (Grid 11) := box36647_15_gram625_run8Rows.map Grid.ofRows
private theorem box36647_15_gram625_run8_eq : (box36647_15_gram625_run0.bind (run row36647Orientation.signs 4 0xa062615260524251)) = box36647_15_gram625_run8 := by decide +kernel

private theorem box36647_15_gram625_run : box36647_15_gram621_right.bind (run row36647Orientation.signs 12 0xa06261526052425121a661949154615221a6619495649154) = box36647_15_gram625_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa06261526052425121a661949154615221a6619495649154 box36647_15_gram625_run0_eq (box36647_15_gram625_run8_eq)

private def box36647_15_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram625_run8 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram625_left : Option (Grid 11) := box36647_15_gram625_leftRows.map Grid.ofRows
private theorem box36647_15_gram625_left_eq : splitChild? row36647Orientation.signs box36647_15_gram625_run8 0 0 4 6 (-164259653656738) false = box36647_15_gram625_left := by decide +kernel

private def box36647_15_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram625_run8 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram625_right : Option (Grid 11) := box36647_15_gram625_rightRows.map Grid.ofRows
private theorem box36647_15_gram625_right_eq : splitChild? row36647Orientation.signs box36647_15_gram625_run8 0 0 4 6 (-164259653656738) true = box36647_15_gram625_right := by decide +kernel

private def box36647_15_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram625_left.bind (run row36647Orientation.signs 8 0x985485a998648542a96182a9a16586a4615490726152a961a4656194a9649864925491542154a452615282a64265216586949564))).map Grid.toRows)
private def box36647_15_gram626_run0 : Option (Grid 11) := box36647_15_gram626_run0Rows.map Grid.ofRows
private theorem box36647_15_gram626_run0_eq : (box36647_15_gram625_left.bind (run row36647Orientation.signs 8 0x985485a998648542a96182a9a16586a4615490726152a961a4656194a9649864925491542154a452615282a64265216586949564)) = box36647_15_gram626_run0 := by decide +kernel

private def box36647_15_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram626_run0.bind (run row36647Orientation.signs 8 0x985485a998648542a96182a9a16586a4615490726152a961a4656194a964986492549154))).map Grid.toRows)
private def box36647_15_gram626_run8 : Option (Grid 11) := box36647_15_gram626_run8Rows.map Grid.ofRows
private theorem box36647_15_gram626_run8_eq : (box36647_15_gram626_run0.bind (run row36647Orientation.signs 8 0x985485a998648542a96182a9a16586a4615490726152a961a4656194a964986492549154)) = box36647_15_gram626_run8 := by decide +kernel

private def box36647_15_gram626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram626_run8.bind (run row36647Orientation.signs 8 0x985485a998648542a96182a9a16586a461549072))).map Grid.toRows)
private def box36647_15_gram626_run16 : Option (Grid 11) := box36647_15_gram626_run16Rows.map Grid.ofRows
private theorem box36647_15_gram626_run16_eq : (box36647_15_gram626_run8.bind (run row36647Orientation.signs 8 0x985485a998648542a96182a9a16586a461549072)) = box36647_15_gram626_run16 := by decide +kernel

private def box36647_15_gram626_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram626_run16.bind (run row36647Orientation.signs 2 0x985485a9))).map Grid.toRows)
private def box36647_15_gram626_run24 : Option (Grid 11) := box36647_15_gram626_run24Rows.map Grid.ofRows
private theorem box36647_15_gram626_run24_eq : (box36647_15_gram626_run16.bind (run row36647Orientation.signs 2 0x985485a9)) = box36647_15_gram626_run24 := by decide +kernel

private theorem box36647_15_gram626_run : box36647_15_gram625_left.bind (run row36647Orientation.signs 26 0x985485a998648542a96182a9a16586a4615490726152a961a4656194a9649864925491542154a452615282a64265216586949564) = box36647_15_gram626_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x985485a998648542a96182a9a16586a4615490726152a961a4656194a9649864925491542154a452615282a64265216586949564 box36647_15_gram626_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x985485a998648542a96182a9a16586a4615490726152a961a4656194a964986492549154 box36647_15_gram626_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x985485a998648542a96182a9a16586a461549072 box36647_15_gram626_run16_eq (box36647_15_gram626_run24_eq)))

private def box36647_15_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram626_run24 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram626_left : Option (Grid 11) := box36647_15_gram626_leftRows.map Grid.ofRows
private theorem box36647_15_gram626_left_eq : splitChild? row36647Orientation.signs box36647_15_gram626_run24 0 0 5 6 (139702372770378) false = box36647_15_gram626_left := by decide +kernel

private def box36647_15_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram626_run24 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram626_right : Option (Grid 11) := box36647_15_gram626_rightRows.map Grid.ofRows
private theorem box36647_15_gram626_right_eq : splitChild? row36647Orientation.signs box36647_15_gram626_run24 0 0 5 6 (139702372770378) true = box36647_15_gram626_right := by decide +kernel

private def box36647_15_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram626_left.bind (run row36647Orientation.signs 3 0x654161546152))).map Grid.toRows)
private def box36647_15_gram627_run0 : Option (Grid 11) := box36647_15_gram627_run0Rows.map Grid.ofRows
private theorem box36647_15_gram627_run0_eq : (box36647_15_gram626_left.bind (run row36647Orientation.signs 3 0x654161546152)) = box36647_15_gram627_run0 := by decide +kernel

private theorem box36647_15_gram627_run : box36647_15_gram626_left.bind (run row36647Orientation.signs 3 0x654161546152) = box36647_15_gram627_run0 :=
  box36647_15_gram627_run0_eq

def box36647_15_gram627 : Tree 11 := .close 3 0x654161546152
private theorem box36647_15_gram627_checked : box36647_15_gram627.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram626_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram627_run (by decide +kernel)

private def box36647_15_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram626_right.bind (run row36647Orientation.signs 8 0x914090a840a8806586a49854a45290a1a961a06150614051502185a9a465a2654265a165216595646154615260525061))).map Grid.toRows)
private def box36647_15_gram628_run0 : Option (Grid 11) := box36647_15_gram628_run0Rows.map Grid.ofRows
private theorem box36647_15_gram628_run0_eq : (box36647_15_gram626_right.bind (run row36647Orientation.signs 8 0x914090a840a8806586a49854a45290a1a961a06150614051502185a9a465a2654265a165216595646154615260525061)) = box36647_15_gram628_run0 := by decide +kernel

private def box36647_15_gram628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram628_run0.bind (run row36647Orientation.signs 8 0x914090a840a8806586a49854a45290a1a961a06150614051502185a9a465a265))).map Grid.toRows)
private def box36647_15_gram628_run8 : Option (Grid 11) := box36647_15_gram628_run8Rows.map Grid.ofRows
private theorem box36647_15_gram628_run8_eq : (box36647_15_gram628_run0.bind (run row36647Orientation.signs 8 0x914090a840a8806586a49854a45290a1a961a06150614051502185a9a465a265)) = box36647_15_gram628_run8 := by decide +kernel

private def box36647_15_gram628_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram628_run8.bind (run row36647Orientation.signs 8 0x914090a840a8806586a49854a45290a1))).map Grid.toRows)
private def box36647_15_gram628_run16 : Option (Grid 11) := box36647_15_gram628_run16Rows.map Grid.ofRows
private theorem box36647_15_gram628_run16_eq : (box36647_15_gram628_run8.bind (run row36647Orientation.signs 8 0x914090a840a8806586a49854a45290a1)) = box36647_15_gram628_run16 := by decide +kernel

private theorem box36647_15_gram628_run : box36647_15_gram626_right.bind (run row36647Orientation.signs 24 0x914090a840a8806586a49854a45290a1a961a06150614051502185a9a465a2654265a165216595646154615260525061) = box36647_15_gram628_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x914090a840a8806586a49854a45290a1a961a06150614051502185a9a465a2654265a165216595646154615260525061 box36647_15_gram628_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x914090a840a8806586a49854a45290a1a961a06150614051502185a9a465a265 box36647_15_gram628_run8_eq (box36647_15_gram628_run16_eq))

def box36647_15_gram628 : Tree 11 := .close 24 0x914090a840a8806586a49854a45290a1a961a06150614051502185a9a465a2654265a165216595646154615260525061
private theorem box36647_15_gram628_checked : box36647_15_gram628.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram626_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram628_run (by decide +kernel)

def box36647_15_gram626 : Tree 11 := .split 26 0x985485a998648542a96182a9a16586a4615490726152a961a4656194a9649864925491542154a452615282a64265216586949564 5 6 (139702372770378) box36647_15_gram627 box36647_15_gram628
private theorem box36647_15_gram626_checked : box36647_15_gram626.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram625_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram626_run box36647_15_gram626_left_eq box36647_15_gram626_right_eq box36647_15_gram627_checked box36647_15_gram628_checked

private def box36647_15_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram625_right.bind (run row36647Orientation.signs 2 0x65424265))).map Grid.toRows)
private def box36647_15_gram629_run0 : Option (Grid 11) := box36647_15_gram629_run0Rows.map Grid.ofRows
private theorem box36647_15_gram629_run0_eq : (box36647_15_gram625_right.bind (run row36647Orientation.signs 2 0x65424265)) = box36647_15_gram629_run0 := by decide +kernel

private theorem box36647_15_gram629_run : box36647_15_gram625_right.bind (run row36647Orientation.signs 2 0x65424265) = box36647_15_gram629_run0 :=
  box36647_15_gram629_run0_eq

def box36647_15_gram629 : Tree 11 := .close 2 0x65424265
private theorem box36647_15_gram629_checked : box36647_15_gram629.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram625_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram629_run (by decide +kernel)

def box36647_15_gram625 : Tree 11 := .split 12 0xa06261526052425121a661949154615221a6619495649154 4 6 (-164259653656738) box36647_15_gram626 box36647_15_gram629
private theorem box36647_15_gram625_checked : box36647_15_gram625.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram621_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram625_run box36647_15_gram625_left_eq box36647_15_gram625_right_eq box36647_15_gram626_checked box36647_15_gram629_checked

def box36647_15_gram621 : Tree 11 := .split 2 0x42a6a265 4 5 (41473249224938) box36647_15_gram622 box36647_15_gram625
private theorem box36647_15_gram621_checked : box36647_15_gram621.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram613_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram621_run box36647_15_gram621_left_eq box36647_15_gram621_right_eq box36647_15_gram622_checked box36647_15_gram625_checked

def box36647_15_gram613 : Tree 11 := .split 0 0x0 5 6 (127423732327198) box36647_15_gram614 box36647_15_gram621
theorem box36647_15_gram613_checked : box36647_15_gram613.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram527_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram613_run box36647_15_gram613_left_eq box36647_15_gram613_right_eq box36647_15_gram614_checked box36647_15_gram621_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
