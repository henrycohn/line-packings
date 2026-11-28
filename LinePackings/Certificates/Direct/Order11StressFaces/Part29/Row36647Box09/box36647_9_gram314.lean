module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_9_gram314_run : box36647_9_gram274_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram274_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram274_right

private def box36647_9_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram274_right 0 0 5 6 (123071375937892) false).map Grid.toRows)
private def box36647_9_gram314_left : Option (Grid 11) := box36647_9_gram314_leftRows.map Grid.ofRows
private theorem box36647_9_gram314_left_eq : splitChild? row36647Orientation.signs box36647_9_gram274_right 0 0 5 6 (123071375937892) false = box36647_9_gram314_left := by decide +kernel

private def box36647_9_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram274_right 0 0 5 6 (123071375937892) true).map Grid.toRows)
private def box36647_9_gram314_right : Option (Grid 11) := box36647_9_gram314_rightRows.map Grid.ofRows
private theorem box36647_9_gram314_right_eq : splitChild? row36647Orientation.signs box36647_9_gram274_right 0 0 5 6 (123071375937892) true = box36647_9_gram314_right := by decide +kernel

private def box36647_9_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram314_left.bind (run row36647Orientation.signs 5 0x4251927621a5a2657652))).map Grid.toRows)
private def box36647_9_gram315_run0 : Option (Grid 11) := box36647_9_gram315_run0Rows.map Grid.ofRows
private theorem box36647_9_gram315_run0_eq : (box36647_9_gram314_left.bind (run row36647Orientation.signs 5 0x4251927621a5a2657652)) = box36647_9_gram315_run0 := by decide +kernel

private theorem box36647_9_gram315_run : box36647_9_gram314_left.bind (run row36647Orientation.signs 5 0x4251927621a5a2657652) = box36647_9_gram315_run0 :=
  box36647_9_gram315_run0_eq

private def box36647_9_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram315_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram315_left : Option (Grid 11) := box36647_9_gram315_leftRows.map Grid.ofRows
private theorem box36647_9_gram315_left_eq : splitChild? row36647Orientation.signs box36647_9_gram315_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram315_left := by decide +kernel

private def box36647_9_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram315_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram315_right : Option (Grid 11) := box36647_9_gram315_rightRows.map Grid.ofRows
private theorem box36647_9_gram315_right_eq : splitChild? row36647Orientation.signs box36647_9_gram315_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram315_right := by decide +kernel

private def box36647_9_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram315_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_9_gram316_run0 : Option (Grid 11) := box36647_9_gram316_run0Rows.map Grid.ofRows
private theorem box36647_9_gram316_run0_eq : (box36647_9_gram315_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_9_gram316_run0 := by decide +kernel

private theorem box36647_9_gram316_run : box36647_9_gram315_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_9_gram316_run0 :=
  box36647_9_gram316_run0_eq

private def box36647_9_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram316_run0 0 0 4 5 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram316_left : Option (Grid 11) := box36647_9_gram316_leftRows.map Grid.ofRows
private theorem box36647_9_gram316_left_eq : splitChild? row36647Orientation.signs box36647_9_gram316_run0 0 0 4 5 (85348871611685) false = box36647_9_gram316_left := by decide +kernel

private def box36647_9_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram316_run0 0 0 4 5 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram316_right : Option (Grid 11) := box36647_9_gram316_rightRows.map Grid.ofRows
private theorem box36647_9_gram316_right_eq : splitChild? row36647Orientation.signs box36647_9_gram316_run0 0 0 4 5 (85348871611685) true = box36647_9_gram316_right := by decide +kernel

private theorem box36647_9_gram317_run : box36647_9_gram316_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram316_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram316_left

private def box36647_9_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram316_left 0 0 5 6 (110497207829156) false).map Grid.toRows)
private def box36647_9_gram317_left : Option (Grid 11) := box36647_9_gram317_leftRows.map Grid.ofRows
private theorem box36647_9_gram317_left_eq : splitChild? row36647Orientation.signs box36647_9_gram316_left 0 0 5 6 (110497207829156) false = box36647_9_gram317_left := by decide +kernel

private def box36647_9_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram316_left 0 0 5 6 (110497207829156) true).map Grid.toRows)
private def box36647_9_gram317_right : Option (Grid 11) := box36647_9_gram317_rightRows.map Grid.ofRows
private theorem box36647_9_gram317_right_eq : splitChild? row36647Orientation.signs box36647_9_gram316_left 0 0 5 6 (110497207829156) true = box36647_9_gram317_right := by decide +kernel

private def box36647_9_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram317_left.bind (run row36647Orientation.signs 8 0x6154615274517165825421546152a0525042425121a66194915442a6a465a2659564))).map Grid.toRows)
private def box36647_9_gram318_run0 : Option (Grid 11) := box36647_9_gram318_run0Rows.map Grid.ofRows
private theorem box36647_9_gram318_run0_eq : (box36647_9_gram317_left.bind (run row36647Orientation.signs 8 0x6154615274517165825421546152a0525042425121a66194915442a6a465a2659564)) = box36647_9_gram318_run0 := by decide +kernel

private def box36647_9_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram318_run0.bind (run row36647Orientation.signs 8 0x6154615274517165825421546152a0525042))).map Grid.toRows)
private def box36647_9_gram318_run8 : Option (Grid 11) := box36647_9_gram318_run8Rows.map Grid.ofRows
private theorem box36647_9_gram318_run8_eq : (box36647_9_gram318_run0.bind (run row36647Orientation.signs 8 0x6154615274517165825421546152a0525042)) = box36647_9_gram318_run8 := by decide +kernel

private def box36647_9_gram318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram318_run8.bind (run row36647Orientation.signs 1 0x6154))).map Grid.toRows)
private def box36647_9_gram318_run16 : Option (Grid 11) := box36647_9_gram318_run16Rows.map Grid.ofRows
private theorem box36647_9_gram318_run16_eq : (box36647_9_gram318_run8.bind (run row36647Orientation.signs 1 0x6154)) = box36647_9_gram318_run16 := by decide +kernel

private theorem box36647_9_gram318_run : box36647_9_gram317_left.bind (run row36647Orientation.signs 17 0x6154615274517165825421546152a0525042425121a66194915442a6a465a2659564) = box36647_9_gram318_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x6154615274517165825421546152a0525042425121a66194915442a6a465a2659564 box36647_9_gram318_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x6154615274517165825421546152a0525042 box36647_9_gram318_run8_eq (box36647_9_gram318_run16_eq))

private def box36647_9_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram318_run16 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram318_left : Option (Grid 11) := box36647_9_gram318_leftRows.map Grid.ofRows
private theorem box36647_9_gram318_left_eq : splitChild? row36647Orientation.signs box36647_9_gram318_run16 0 0 4 6 (-185942216481570) false = box36647_9_gram318_left := by decide +kernel

private def box36647_9_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram318_run16 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram318_right : Option (Grid 11) := box36647_9_gram318_rightRows.map Grid.ofRows
private theorem box36647_9_gram318_right_eq : splitChild? row36647Orientation.signs box36647_9_gram318_run16 0 0 4 6 (-185942216481570) true = box36647_9_gram318_right := by decide +kernel

private def box36647_9_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram318_left.bind (run row36647Orientation.signs 8 0x742040a8708380738742706180417154749272a5a765a79176914051715474926052a061506181a97496927672a59864605292a1a7917691a9617651a021502191547154215482a642a67495a465a165869495646154))).map Grid.toRows)
private def box36647_9_gram319_run0 : Option (Grid 11) := box36647_9_gram319_run0Rows.map Grid.ofRows
private theorem box36647_9_gram319_run0_eq : (box36647_9_gram318_left.bind (run row36647Orientation.signs 8 0x742040a8708380738742706180417154749272a5a765a79176914051715474926052a061506181a97496927672a59864605292a1a7917691a9617651a021502191547154215482a642a67495a465a165869495646154)) = box36647_9_gram319_run0 := by decide +kernel

private def box36647_9_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram319_run0.bind (run row36647Orientation.signs 8 0x742040a8708380738742706180417154749272a5a765a79176914051715474926052a061506181a97496927672a59864605292a1a7917691a9617651a0215021915471542154))).map Grid.toRows)
private def box36647_9_gram319_run8 : Option (Grid 11) := box36647_9_gram319_run8Rows.map Grid.ofRows
private theorem box36647_9_gram319_run8_eq : (box36647_9_gram319_run0.bind (run row36647Orientation.signs 8 0x742040a8708380738742706180417154749272a5a765a79176914051715474926052a061506181a97496927672a59864605292a1a7917691a9617651a0215021915471542154)) = box36647_9_gram319_run8 := by decide +kernel

private def box36647_9_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram319_run8.bind (run row36647Orientation.signs 8 0x742040a8708380738742706180417154749272a5a765a79176914051715474926052a061506181a97496927672a59864605292a1a791))).map Grid.toRows)
private def box36647_9_gram319_run16 : Option (Grid 11) := box36647_9_gram319_run16Rows.map Grid.ofRows
private theorem box36647_9_gram319_run16_eq : (box36647_9_gram319_run8.bind (run row36647Orientation.signs 8 0x742040a8708380738742706180417154749272a5a765a79176914051715474926052a061506181a97496927672a59864605292a1a791)) = box36647_9_gram319_run16 := by decide +kernel

private def box36647_9_gram319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram319_run16.bind (run row36647Orientation.signs 8 0x742040a8708380738742706180417154749272a5a765a79176914051715474926052a0615061))).map Grid.toRows)
private def box36647_9_gram319_run24 : Option (Grid 11) := box36647_9_gram319_run24Rows.map Grid.ofRows
private theorem box36647_9_gram319_run24_eq : (box36647_9_gram319_run16.bind (run row36647Orientation.signs 8 0x742040a8708380738742706180417154749272a5a765a79176914051715474926052a0615061)) = box36647_9_gram319_run24 := by decide +kernel

private def box36647_9_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram319_run24.bind (run row36647Orientation.signs 8 0x742040a8708380738742706180417154749272a5a765))).map Grid.toRows)
private def box36647_9_gram319_run32 : Option (Grid 11) := box36647_9_gram319_run32Rows.map Grid.ofRows
private theorem box36647_9_gram319_run32_eq : (box36647_9_gram319_run24.bind (run row36647Orientation.signs 8 0x742040a8708380738742706180417154749272a5a765)) = box36647_9_gram319_run32 := by decide +kernel

private def box36647_9_gram319_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram319_run32.bind (run row36647Orientation.signs 3 0x742040a87083))).map Grid.toRows)
private def box36647_9_gram319_run40 : Option (Grid 11) := box36647_9_gram319_run40Rows.map Grid.ofRows
private theorem box36647_9_gram319_run40_eq : (box36647_9_gram319_run32.bind (run row36647Orientation.signs 3 0x742040a87083)) = box36647_9_gram319_run40 := by decide +kernel

private theorem box36647_9_gram319_run : box36647_9_gram318_left.bind (run row36647Orientation.signs 43 0x742040a8708380738742706180417154749272a5a765a79176914051715474926052a061506181a97496927672a59864605292a1a7917691a9617651a021502191547154215482a642a67495a465a165869495646154) = box36647_9_gram319_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x742040a8708380738742706180417154749272a5a765a79176914051715474926052a061506181a97496927672a59864605292a1a7917691a9617651a021502191547154215482a642a67495a465a165869495646154 box36647_9_gram319_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x742040a8708380738742706180417154749272a5a765a79176914051715474926052a061506181a97496927672a59864605292a1a7917691a9617651a0215021915471542154 box36647_9_gram319_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x742040a8708380738742706180417154749272a5a765a79176914051715474926052a061506181a97496927672a59864605292a1a791 box36647_9_gram319_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x742040a8708380738742706180417154749272a5a765a79176914051715474926052a0615061 box36647_9_gram319_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x742040a8708380738742706180417154749272a5a765 box36647_9_gram319_run32_eq (box36647_9_gram319_run40_eq)))))

def box36647_9_gram319 : Tree 11 := .close 43 0x742040a8708380738742706180417154749272a5a765a79176914051715474926052a061506181a97496927672a59864605292a1a7917691a9617651a021502191547154215482a642a67495a465a165869495646154
private theorem box36647_9_gram319_checked : box36647_9_gram319.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram318_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram319_run (by decide +kernel)

private def box36647_9_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram318_right.bind (run row36647Orientation.signs 3 0x615465425461))).map Grid.toRows)
private def box36647_9_gram320_run0 : Option (Grid 11) := box36647_9_gram320_run0Rows.map Grid.ofRows
private theorem box36647_9_gram320_run0_eq : (box36647_9_gram318_right.bind (run row36647Orientation.signs 3 0x615465425461)) = box36647_9_gram320_run0 := by decide +kernel

private theorem box36647_9_gram320_run : box36647_9_gram318_right.bind (run row36647Orientation.signs 3 0x615465425461) = box36647_9_gram320_run0 :=
  box36647_9_gram320_run0_eq

def box36647_9_gram320 : Tree 11 := .close 3 0x615465425461
private theorem box36647_9_gram320_checked : box36647_9_gram320.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram318_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram320_run (by decide +kernel)

def box36647_9_gram318 : Tree 11 := .split 17 0x6154615274517165825421546152a0525042425121a66194915442a6a465a2659564 4 6 (-185942216481570) box36647_9_gram319 box36647_9_gram320
private theorem box36647_9_gram318_checked : box36647_9_gram318.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram317_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram318_run box36647_9_gram318_left_eq box36647_9_gram318_right_eq box36647_9_gram319_checked box36647_9_gram320_checked

private def box36647_9_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram317_right.bind (run row36647Orientation.signs 8 0x615231202154a452a052425121a94265a964915442a6a465a26595645062))).map Grid.toRows)
private def box36647_9_gram321_run0 : Option (Grid 11) := box36647_9_gram321_run0Rows.map Grid.ofRows
private theorem box36647_9_gram321_run0_eq : (box36647_9_gram317_right.bind (run row36647Orientation.signs 8 0x615231202154a452a052425121a94265a964915442a6a465a26595645062)) = box36647_9_gram321_run0 := by decide +kernel

private def box36647_9_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram321_run0.bind (run row36647Orientation.signs 7 0x615231202154a452a052425121a9))).map Grid.toRows)
private def box36647_9_gram321_run8 : Option (Grid 11) := box36647_9_gram321_run8Rows.map Grid.ofRows
private theorem box36647_9_gram321_run8_eq : (box36647_9_gram321_run0.bind (run row36647Orientation.signs 7 0x615231202154a452a052425121a9)) = box36647_9_gram321_run8 := by decide +kernel

private theorem box36647_9_gram321_run : box36647_9_gram317_right.bind (run row36647Orientation.signs 15 0x615231202154a452a052425121a94265a964915442a6a465a26595645062) = box36647_9_gram321_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x615231202154a452a052425121a94265a964915442a6a465a26595645062 box36647_9_gram321_run0_eq (box36647_9_gram321_run8_eq)

private def box36647_9_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram321_run8 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram321_left : Option (Grid 11) := box36647_9_gram321_leftRows.map Grid.ofRows
private theorem box36647_9_gram321_left_eq : splitChild? row36647Orientation.signs box36647_9_gram321_run8 0 0 4 6 (-185942216481570) false = box36647_9_gram321_left := by decide +kernel

private def box36647_9_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram321_run8 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram321_right : Option (Grid 11) := box36647_9_gram321_rightRows.map Grid.ofRows
private theorem box36647_9_gram321_right_eq : splitChild? row36647Orientation.signs box36647_9_gram321_run8 0 0 4 6 (-185942216481570) true = box36647_9_gram321_right := by decide +kernel

private def box36647_9_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram321_left.bind (run row36647Orientation.signs 8 0x85a99854956292a1a96185a99276a1656152985421547692956285a94296927692a1a961a16561522154769242969276769292a1a961a16561522154429692a1a961915485a69864956486543210))).map Grid.toRows)
private def box36647_9_gram322_run0 : Option (Grid 11) := box36647_9_gram322_run0Rows.map Grid.ofRows
private theorem box36647_9_gram322_run0_eq : (box36647_9_gram321_left.bind (run row36647Orientation.signs 8 0x85a99854956292a1a96185a99276a1656152985421547692956285a94296927692a1a961a16561522154769242969276769292a1a961a16561522154429692a1a961915485a69864956486543210)) = box36647_9_gram322_run0 := by decide +kernel

private def box36647_9_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram322_run0.bind (run row36647Orientation.signs 8 0x85a99854956292a1a96185a99276a1656152985421547692956285a94296927692a1a961a16561522154769242969276769292a1a961a165615221544296))).map Grid.toRows)
private def box36647_9_gram322_run8 : Option (Grid 11) := box36647_9_gram322_run8Rows.map Grid.ofRows
private theorem box36647_9_gram322_run8_eq : (box36647_9_gram322_run0.bind (run row36647Orientation.signs 8 0x85a99854956292a1a96185a99276a1656152985421547692956285a94296927692a1a961a16561522154769242969276769292a1a961a165615221544296)) = box36647_9_gram322_run8 := by decide +kernel

private def box36647_9_gram322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram322_run8.bind (run row36647Orientation.signs 8 0x85a99854956292a1a96185a99276a1656152985421547692956285a94296927692a1a961a1656152215476924296))).map Grid.toRows)
private def box36647_9_gram322_run16 : Option (Grid 11) := box36647_9_gram322_run16Rows.map Grid.ofRows
private theorem box36647_9_gram322_run16_eq : (box36647_9_gram322_run8.bind (run row36647Orientation.signs 8 0x85a99854956292a1a96185a99276a1656152985421547692956285a94296927692a1a961a1656152215476924296)) = box36647_9_gram322_run16 := by decide +kernel

private def box36647_9_gram322_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram322_run16.bind (run row36647Orientation.signs 8 0x85a99854956292a1a96185a99276a1656152985421547692956285a94296))).map Grid.toRows)
private def box36647_9_gram322_run24 : Option (Grid 11) := box36647_9_gram322_run24Rows.map Grid.ofRows
private theorem box36647_9_gram322_run24_eq : (box36647_9_gram322_run16.bind (run row36647Orientation.signs 8 0x85a99854956292a1a96185a99276a1656152985421547692956285a94296)) = box36647_9_gram322_run24 := by decide +kernel

private def box36647_9_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram322_run24.bind (run row36647Orientation.signs 7 0x85a99854956292a1a96185a99276))).map Grid.toRows)
private def box36647_9_gram322_run32 : Option (Grid 11) := box36647_9_gram322_run32Rows.map Grid.ofRows
private theorem box36647_9_gram322_run32_eq : (box36647_9_gram322_run24.bind (run row36647Orientation.signs 7 0x85a99854956292a1a96185a99276)) = box36647_9_gram322_run32 := by decide +kernel

private theorem box36647_9_gram322_run : box36647_9_gram321_left.bind (run row36647Orientation.signs 39 0x85a99854956292a1a96185a99276a1656152985421547692956285a94296927692a1a961a16561522154769242969276769292a1a961a16561522154429692a1a961915485a69864956486543210) = box36647_9_gram322_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x85a99854956292a1a96185a99276a1656152985421547692956285a94296927692a1a961a16561522154769242969276769292a1a961a16561522154429692a1a961915485a69864956486543210 box36647_9_gram322_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x85a99854956292a1a96185a99276a1656152985421547692956285a94296927692a1a961a16561522154769242969276769292a1a961a165615221544296 box36647_9_gram322_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x85a99854956292a1a96185a99276a1656152985421547692956285a94296927692a1a961a1656152215476924296 box36647_9_gram322_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x85a99854956292a1a96185a99276a1656152985421547692956285a94296 box36647_9_gram322_run24_eq (box36647_9_gram322_run32_eq))))

private def box36647_9_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram322_run32 0 0 5 6 (116784291883524) false).map Grid.toRows)
private def box36647_9_gram322_left : Option (Grid 11) := box36647_9_gram322_leftRows.map Grid.ofRows
private theorem box36647_9_gram322_left_eq : splitChild? row36647Orientation.signs box36647_9_gram322_run32 0 0 5 6 (116784291883524) false = box36647_9_gram322_left := by decide +kernel

private def box36647_9_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram322_run32 0 0 5 6 (116784291883524) true).map Grid.toRows)
private def box36647_9_gram322_right : Option (Grid 11) := box36647_9_gram322_rightRows.map Grid.ofRows
private theorem box36647_9_gram322_right_eq : splitChild? row36647Orientation.signs box36647_9_gram322_run32 0 0 5 6 (116784291883524) true = box36647_9_gram322_right := by decide +kernel

private def box36647_9_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram322_left.bind (run row36647Orientation.signs 8 0xa120a083a3428041324043a8a392a45293a192a14081a96140518041a021502181a942a6a465a265a16521656154615240515021))).map Grid.toRows)
private def box36647_9_gram323_run0 : Option (Grid 11) := box36647_9_gram323_run0Rows.map Grid.ofRows
private theorem box36647_9_gram323_run0_eq : (box36647_9_gram322_left.bind (run row36647Orientation.signs 8 0xa120a083a3428041324043a8a392a45293a192a14081a96140518041a021502181a942a6a465a265a16521656154615240515021)) = box36647_9_gram323_run0 := by decide +kernel

private def box36647_9_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram323_run0.bind (run row36647Orientation.signs 8 0xa120a083a3428041324043a8a392a45293a192a14081a96140518041a021502181a942a6))).map Grid.toRows)
private def box36647_9_gram323_run8 : Option (Grid 11) := box36647_9_gram323_run8Rows.map Grid.ofRows
private theorem box36647_9_gram323_run8_eq : (box36647_9_gram323_run0.bind (run row36647Orientation.signs 8 0xa120a083a3428041324043a8a392a45293a192a14081a96140518041a021502181a942a6)) = box36647_9_gram323_run8 := by decide +kernel

private def box36647_9_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram323_run8.bind (run row36647Orientation.signs 8 0xa120a083a3428041324043a8a392a45293a192a1))).map Grid.toRows)
private def box36647_9_gram323_run16 : Option (Grid 11) := box36647_9_gram323_run16Rows.map Grid.ofRows
private theorem box36647_9_gram323_run16_eq : (box36647_9_gram323_run8.bind (run row36647Orientation.signs 8 0xa120a083a3428041324043a8a392a45293a192a1)) = box36647_9_gram323_run16 := by decide +kernel

private def box36647_9_gram323_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram323_run16.bind (run row36647Orientation.signs 2 0xa120a083))).map Grid.toRows)
private def box36647_9_gram323_run24 : Option (Grid 11) := box36647_9_gram323_run24Rows.map Grid.ofRows
private theorem box36647_9_gram323_run24_eq : (box36647_9_gram323_run16.bind (run row36647Orientation.signs 2 0xa120a083)) = box36647_9_gram323_run24 := by decide +kernel

private theorem box36647_9_gram323_run : box36647_9_gram322_left.bind (run row36647Orientation.signs 26 0xa120a083a3428041324043a8a392a45293a192a14081a96140518041a021502181a942a6a465a265a16521656154615240515021) = box36647_9_gram323_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0xa120a083a3428041324043a8a392a45293a192a14081a96140518041a021502181a942a6a465a265a16521656154615240515021 box36647_9_gram323_run0_eq (run_from_eq row36647Orientation.signs 8 10 0xa120a083a3428041324043a8a392a45293a192a14081a96140518041a021502181a942a6 box36647_9_gram323_run8_eq (run_from_eq row36647Orientation.signs 8 2 0xa120a083a3428041324043a8a392a45293a192a1 box36647_9_gram323_run16_eq (box36647_9_gram323_run24_eq)))

def box36647_9_gram323 : Tree 11 := .close 26 0xa120a083a3428041324043a8a392a45293a192a14081a96140518041a021502181a942a6a465a265a16521656154615240515021
private theorem box36647_9_gram323_checked : box36647_9_gram323.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram322_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram323_run (by decide +kernel)

private def box36647_9_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram322_right.bind (run row36647Orientation.signs 8 0xa120a083a3428041324043a8429692767694a39293a192a14081a961745140518041a021502181a992767495a465a265a165716521659564985491546154769295626152956140515021))).map Grid.toRows)
private def box36647_9_gram324_run0 : Option (Grid 11) := box36647_9_gram324_run0Rows.map Grid.ofRows
private theorem box36647_9_gram324_run0_eq : (box36647_9_gram322_right.bind (run row36647Orientation.signs 8 0xa120a083a3428041324043a8429692767694a39293a192a14081a961745140518041a021502181a992767495a465a265a165716521659564985491546154769295626152956140515021)) = box36647_9_gram324_run0 := by decide +kernel

private def box36647_9_gram324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram324_run0.bind (run row36647Orientation.signs 8 0xa120a083a3428041324043a8429692767694a39293a192a14081a961745140518041a021502181a992767495a465a265a1657165216595649854))).map Grid.toRows)
private def box36647_9_gram324_run8 : Option (Grid 11) := box36647_9_gram324_run8Rows.map Grid.ofRows
private theorem box36647_9_gram324_run8_eq : (box36647_9_gram324_run0.bind (run row36647Orientation.signs 8 0xa120a083a3428041324043a8429692767694a39293a192a14081a961745140518041a021502181a992767495a465a265a1657165216595649854)) = box36647_9_gram324_run8 := by decide +kernel

private def box36647_9_gram324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram324_run8.bind (run row36647Orientation.signs 8 0xa120a083a3428041324043a8429692767694a39293a192a14081a961745140518041a021502181a99276))).map Grid.toRows)
private def box36647_9_gram324_run16 : Option (Grid 11) := box36647_9_gram324_run16Rows.map Grid.ofRows
private theorem box36647_9_gram324_run16_eq : (box36647_9_gram324_run8.bind (run row36647Orientation.signs 8 0xa120a083a3428041324043a8429692767694a39293a192a14081a961745140518041a021502181a99276)) = box36647_9_gram324_run16 := by decide +kernel

private def box36647_9_gram324_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram324_run16.bind (run row36647Orientation.signs 8 0xa120a083a3428041324043a8429692767694a39293a192a14081))).map Grid.toRows)
private def box36647_9_gram324_run24 : Option (Grid 11) := box36647_9_gram324_run24Rows.map Grid.ofRows
private theorem box36647_9_gram324_run24_eq : (box36647_9_gram324_run16.bind (run row36647Orientation.signs 8 0xa120a083a3428041324043a8429692767694a39293a192a14081)) = box36647_9_gram324_run24 := by decide +kernel

private def box36647_9_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram324_run24.bind (run row36647Orientation.signs 5 0xa120a083a34280413240))).map Grid.toRows)
private def box36647_9_gram324_run32 : Option (Grid 11) := box36647_9_gram324_run32Rows.map Grid.ofRows
private theorem box36647_9_gram324_run32_eq : (box36647_9_gram324_run24.bind (run row36647Orientation.signs 5 0xa120a083a34280413240)) = box36647_9_gram324_run32 := by decide +kernel

private theorem box36647_9_gram324_run : box36647_9_gram322_right.bind (run row36647Orientation.signs 37 0xa120a083a3428041324043a8429692767694a39293a192a14081a961745140518041a021502181a992767495a465a265a165716521659564985491546154769295626152956140515021) = box36647_9_gram324_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0xa120a083a3428041324043a8429692767694a39293a192a14081a961745140518041a021502181a992767495a465a265a165716521659564985491546154769295626152956140515021 box36647_9_gram324_run0_eq (run_from_eq row36647Orientation.signs 8 21 0xa120a083a3428041324043a8429692767694a39293a192a14081a961745140518041a021502181a992767495a465a265a1657165216595649854 box36647_9_gram324_run8_eq (run_from_eq row36647Orientation.signs 8 13 0xa120a083a3428041324043a8429692767694a39293a192a14081a961745140518041a021502181a99276 box36647_9_gram324_run16_eq (run_from_eq row36647Orientation.signs 8 5 0xa120a083a3428041324043a8429692767694a39293a192a14081 box36647_9_gram324_run24_eq (box36647_9_gram324_run32_eq))))

def box36647_9_gram324 : Tree 11 := .close 37 0xa120a083a3428041324043a8429692767694a39293a192a14081a961745140518041a021502181a992767495a465a265a165716521659564985491546154769295626152956140515021
private theorem box36647_9_gram324_checked : box36647_9_gram324.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram322_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram324_run (by decide +kernel)

def box36647_9_gram322 : Tree 11 := .split 39 0x85a99854956292a1a96185a99276a1656152985421547692956285a94296927692a1a961a16561522154769242969276769292a1a961a16561522154429692a1a961915485a69864956486543210 5 6 (116784291883524) box36647_9_gram323 box36647_9_gram324
private theorem box36647_9_gram322_checked : box36647_9_gram322.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram321_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram322_run box36647_9_gram322_left_eq box36647_9_gram322_right_eq box36647_9_gram323_checked box36647_9_gram324_checked

private def box36647_9_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram321_right.bind (run row36647Orientation.signs 5 0xa654a461a1656154a462))).map Grid.toRows)
private def box36647_9_gram325_run0 : Option (Grid 11) := box36647_9_gram325_run0Rows.map Grid.ofRows
private theorem box36647_9_gram325_run0_eq : (box36647_9_gram321_right.bind (run row36647Orientation.signs 5 0xa654a461a1656154a462)) = box36647_9_gram325_run0 := by decide +kernel

private theorem box36647_9_gram325_run : box36647_9_gram321_right.bind (run row36647Orientation.signs 5 0xa654a461a1656154a462) = box36647_9_gram325_run0 :=
  box36647_9_gram325_run0_eq

def box36647_9_gram325 : Tree 11 := .close 5 0xa654a461a1656154a462
private theorem box36647_9_gram325_checked : box36647_9_gram325.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram321_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram325_run (by decide +kernel)

def box36647_9_gram321 : Tree 11 := .split 15 0x615231202154a452a052425121a94265a964915442a6a465a26595645062 4 6 (-185942216481570) box36647_9_gram322 box36647_9_gram325
private theorem box36647_9_gram321_checked : box36647_9_gram321.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram317_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram321_run box36647_9_gram321_left_eq box36647_9_gram321_right_eq box36647_9_gram322_checked box36647_9_gram325_checked

def box36647_9_gram317 : Tree 11 := .split 0 0x0 5 6 (110497207829156) box36647_9_gram318 box36647_9_gram321
private theorem box36647_9_gram317_checked : box36647_9_gram317.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram316_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram317_run box36647_9_gram317_left_eq box36647_9_gram317_right_eq box36647_9_gram318_checked box36647_9_gram321_checked

private def box36647_9_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram316_right.bind (run row36647Orientation.signs 4 0x9154986495648654))).map Grid.toRows)
private def box36647_9_gram326_run0 : Option (Grid 11) := box36647_9_gram326_run0Rows.map Grid.ofRows
private theorem box36647_9_gram326_run0_eq : (box36647_9_gram316_right.bind (run row36647Orientation.signs 4 0x9154986495648654)) = box36647_9_gram326_run0 := by decide +kernel

private theorem box36647_9_gram326_run : box36647_9_gram316_right.bind (run row36647Orientation.signs 4 0x9154986495648654) = box36647_9_gram326_run0 :=
  box36647_9_gram326_run0_eq

private def box36647_9_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram326_run0 0 0 5 6 (110497207829156) false).map Grid.toRows)
private def box36647_9_gram326_left : Option (Grid 11) := box36647_9_gram326_leftRows.map Grid.ofRows
private theorem box36647_9_gram326_left_eq : splitChild? row36647Orientation.signs box36647_9_gram326_run0 0 0 5 6 (110497207829156) false = box36647_9_gram326_left := by decide +kernel

private def box36647_9_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram326_run0 0 0 5 6 (110497207829156) true).map Grid.toRows)
private def box36647_9_gram326_right : Option (Grid 11) := box36647_9_gram326_rightRows.map Grid.ofRows
private theorem box36647_9_gram326_right_eq : splitChild? row36647Orientation.signs box36647_9_gram326_run0 0 0 5 6 (110497207829156) true = box36647_9_gram326_right := by decide +kernel

private def box36647_9_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram326_left.bind (run row36647Orientation.signs 8 0x81a9a96174517165825471546152a052745142515021716521546152425121a9a96442a6a465a265))).map Grid.toRows)
private def box36647_9_gram327_run0 : Option (Grid 11) := box36647_9_gram327_run0Rows.map Grid.ofRows
private theorem box36647_9_gram327_run0_eq : (box36647_9_gram326_left.bind (run row36647Orientation.signs 8 0x81a9a96174517165825471546152a052745142515021716521546152425121a9a96442a6a465a265)) = box36647_9_gram327_run0 := by decide +kernel

private def box36647_9_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram327_run0.bind (run row36647Orientation.signs 8 0x81a9a96174517165825471546152a0527451425150217165))).map Grid.toRows)
private def box36647_9_gram327_run8 : Option (Grid 11) := box36647_9_gram327_run8Rows.map Grid.ofRows
private theorem box36647_9_gram327_run8_eq : (box36647_9_gram327_run0.bind (run row36647Orientation.signs 8 0x81a9a96174517165825471546152a0527451425150217165)) = box36647_9_gram327_run8 := by decide +kernel

private def box36647_9_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram327_run8.bind (run row36647Orientation.signs 4 0x81a9a96174517165))).map Grid.toRows)
private def box36647_9_gram327_run16 : Option (Grid 11) := box36647_9_gram327_run16Rows.map Grid.ofRows
private theorem box36647_9_gram327_run16_eq : (box36647_9_gram327_run8.bind (run row36647Orientation.signs 4 0x81a9a96174517165)) = box36647_9_gram327_run16 := by decide +kernel

private theorem box36647_9_gram327_run : box36647_9_gram326_left.bind (run row36647Orientation.signs 20 0x81a9a96174517165825471546152a052745142515021716521546152425121a9a96442a6a465a265) = box36647_9_gram327_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x81a9a96174517165825471546152a052745142515021716521546152425121a9a96442a6a465a265 box36647_9_gram327_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x81a9a96174517165825471546152a0527451425150217165 box36647_9_gram327_run8_eq (box36647_9_gram327_run16_eq))

private def box36647_9_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram327_run16 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram327_left : Option (Grid 11) := box36647_9_gram327_leftRows.map Grid.ofRows
private theorem box36647_9_gram327_left_eq : splitChild? row36647Orientation.signs box36647_9_gram327_run16 0 0 4 6 (-185942216481570) false = box36647_9_gram327_left := by decide +kernel

private def box36647_9_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram327_run16 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram327_right : Option (Grid 11) := box36647_9_gram327_rightRows.map Grid.ofRows
private theorem box36647_9_gram327_right_eq : splitChild? row36647Orientation.signs box36647_9_gram327_run16 0 0 4 6 (-185942216481570) true = box36647_9_gram327_right := by decide +kernel

private def box36647_9_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram327_left.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496927672a59154a7927692605292a1a791a9619561506140519276915476929562605292a1a9619561a0215021a16521659154615482a692767694618495648654))).map Grid.toRows)
private def box36647_9_gram328_run0 : Option (Grid 11) := box36647_9_gram328_run0Rows.map Grid.ofRows
private theorem box36647_9_gram328_run0_eq : (box36647_9_gram327_left.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496927672a59154a7927692605292a1a791a9619561506140519276915476929562605292a1a9619561a0215021a16521659154615482a692767694618495648654)) = box36647_9_gram328_run0 := by decide +kernel

private def box36647_9_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram328_run0.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496927672a59154a7927692605292a1a791a9619561506140519276915476929562605292a1a9619561a0215021a1652165))).map Grid.toRows)
private def box36647_9_gram328_run8 : Option (Grid 11) := box36647_9_gram328_run8Rows.map Grid.ofRows
private theorem box36647_9_gram328_run8_eq : (box36647_9_gram328_run0.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496927672a59154a7927692605292a1a791a9619561506140519276915476929562605292a1a9619561a0215021a1652165)) = box36647_9_gram328_run8 := by decide +kernel

private def box36647_9_gram328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram328_run8.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496927672a59154a7927692605292a1a791a9619561506140519276915476929562))).map Grid.toRows)
private def box36647_9_gram328_run16 : Option (Grid 11) := box36647_9_gram328_run16Rows.map Grid.ofRows
private theorem box36647_9_gram328_run16_eq : (box36647_9_gram328_run8.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496927672a59154a7927692605292a1a791a9619561506140519276915476929562)) = box36647_9_gram328_run16 := by decide +kernel

private def box36647_9_gram328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram328_run16.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496927672a59154a7927692605292a1a791))).map Grid.toRows)
private def box36647_9_gram328_run24 : Option (Grid 11) := box36647_9_gram328_run24Rows.map Grid.ofRows
private theorem box36647_9_gram328_run24_eq : (box36647_9_gram328_run16.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496927672a59154a7927692605292a1a791)) = box36647_9_gram328_run24 := by decide +kernel

private def box36647_9_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram328_run24.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496))).map Grid.toRows)
private def box36647_9_gram328_run32 : Option (Grid 11) := box36647_9_gram328_run32Rows.map Grid.ofRows
private theorem box36647_9_gram328_run32_eq : (box36647_9_gram328_run24.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496)) = box36647_9_gram328_run32 := by decide +kernel

private def box36647_9_gram328_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram328_run32.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a598649154))).map Grid.toRows)
private def box36647_9_gram328_run40 : Option (Grid 11) := box36647_9_gram328_run40Rows.map Grid.ofRows
private theorem box36647_9_gram328_run40_eq : (box36647_9_gram328_run32.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a598649154)) = box36647_9_gram328_run40 := by decide +kernel

private def box36647_9_gram328_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram328_run40.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a792))).map Grid.toRows)
private def box36647_9_gram328_run48 : Option (Grid 11) := box36647_9_gram328_run48Rows.map Grid.ofRows
private theorem box36647_9_gram328_run48_eq : (box36647_9_gram328_run40.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a792)) = box36647_9_gram328_run48 := by decide +kernel

private def box36647_9_gram328_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram328_run48.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a7929562))).map Grid.toRows)
private def box36647_9_gram328_run56 : Option (Grid 11) := box36647_9_gram328_run56Rows.map Grid.ofRows
private theorem box36647_9_gram328_run56_eq : (box36647_9_gram328_run48.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a7929562)) = box36647_9_gram328_run56 := by decide +kernel

private def box36647_9_gram328_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram328_run56.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a9619561))).map Grid.toRows)
private def box36647_9_gram328_run64 : Option (Grid 11) := box36647_9_gram328_run64Rows.map Grid.ofRows
private theorem box36647_9_gram328_run64_eq : (box36647_9_gram328_run56.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a9619561)) = box36647_9_gram328_run64 := by decide +kernel

private def box36647_9_gram328_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram328_run64.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a974969276))).map Grid.toRows)
private def box36647_9_gram328_run72 : Option (Grid 11) := box36647_9_gram328_run72Rows.map Grid.ofRows
private theorem box36647_9_gram328_run72_eq : (box36647_9_gram328_run64.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a974969276)) = box36647_9_gram328_run72 := by decide +kernel

private def box36647_9_gram328_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram328_run72.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a961))).map Grid.toRows)
private def box36647_9_gram328_run80 : Option (Grid 11) := box36647_9_gram328_run80Rows.map Grid.ofRows
private theorem box36647_9_gram328_run80_eq : (box36647_9_gram328_run72.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a961)) = box36647_9_gram328_run80 := by decide +kernel

private def box36647_9_gram328_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram328_run80.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a942969276))).map Grid.toRows)
private def box36647_9_gram328_run88 : Option (Grid 11) := box36647_9_gram328_run88Rows.map Grid.ofRows
private theorem box36647_9_gram328_run88_eq : (box36647_9_gram328_run80.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a942969276)) = box36647_9_gram328_run88 := by decide +kernel

private def box36647_9_gram328_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram328_run88.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492))).map Grid.toRows)
private def box36647_9_gram328_run96 : Option (Grid 11) := box36647_9_gram328_run96Rows.map Grid.ofRows
private theorem box36647_9_gram328_run96_eq : (box36647_9_gram328_run88.bind (run row36647Orientation.signs 8 0xa0989864a083807390728742a36170613120715470837492)) = box36647_9_gram328_run96 := by decide +kernel

private def box36647_9_gram328_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram328_run96.bind (run row36647Orientation.signs 4 0xa0989864a0838073))).map Grid.toRows)
private def box36647_9_gram328_run104 : Option (Grid 11) := box36647_9_gram328_run104Rows.map Grid.ofRows
private theorem box36647_9_gram328_run104_eq : (box36647_9_gram328_run96.bind (run row36647Orientation.signs 4 0xa0989864a0838073)) = box36647_9_gram328_run104 := by decide +kernel

private theorem box36647_9_gram328_run : box36647_9_gram327_left.bind (run row36647Orientation.signs 108 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496927672a59154a7927692605292a1a791a9619561506140519276915476929562605292a1a9619561a0215021a16521659154615482a692767694618495648654) = box36647_9_gram328_run104 :=
  run_from_eq row36647Orientation.signs 8 100 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496927672a59154a7927692605292a1a791a9619561506140519276915476929562605292a1a9619561a0215021a16521659154615482a692767694618495648654 box36647_9_gram328_run0_eq (run_from_eq row36647Orientation.signs 8 92 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496927672a59154a7927692605292a1a791a9619561506140519276915476929562605292a1a9619561a0215021a1652165 box36647_9_gram328_run8_eq (run_from_eq row36647Orientation.signs 8 84 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496927672a59154a7927692605292a1a791a9619561506140519276915476929562 box36647_9_gram328_run16_eq (run_from_eq row36647Orientation.signs 8 76 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496927672a59154a7927692605292a1a791 box36647_9_gram328_run24_eq (run_from_eq row36647Orientation.signs 8 68 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496 box36647_9_gram328_run32_eq (run_from_eq row36647Orientation.signs 8 60 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a598649154 box36647_9_gram328_run40_eq (run_from_eq row36647Orientation.signs 8 52 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a792 box36647_9_gram328_run48_eq (run_from_eq row36647Orientation.signs 8 44 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a7929562 box36647_9_gram328_run56_eq (run_from_eq row36647Orientation.signs 8 36 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a9619561 box36647_9_gram328_run64_eq (run_from_eq row36647Orientation.signs 8 28 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a974969276 box36647_9_gram328_run72_eq (run_from_eq row36647Orientation.signs 8 20 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a961 box36647_9_gram328_run80_eq (run_from_eq row36647Orientation.signs 8 12 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a942969276 box36647_9_gram328_run88_eq (run_from_eq row36647Orientation.signs 8 4 0xa0989864a083807390728742a36170613120715470837492 box36647_9_gram328_run96_eq (box36647_9_gram328_run104_eq)))))))))))))

private def box36647_9_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram328_run104 0 0 4 5 (91635955666053) false).map Grid.toRows)
private def box36647_9_gram328_left : Option (Grid 11) := box36647_9_gram328_leftRows.map Grid.ofRows
private theorem box36647_9_gram328_left_eq : splitChild? row36647Orientation.signs box36647_9_gram328_run104 0 0 4 5 (91635955666053) false = box36647_9_gram328_left := by decide +kernel

private def box36647_9_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram328_run104 0 0 4 5 (91635955666053) true).map Grid.toRows)
private def box36647_9_gram328_right : Option (Grid 11) := box36647_9_gram328_rightRows.map Grid.ofRows
private theorem box36647_9_gram328_right_eq : splitChild? row36647Orientation.signs box36647_9_gram328_run104 0 0 4 5 (91635955666053) true = box36647_9_gram328_right := by decide +kernel

private def box36647_9_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram328_left.bind (run row36647Orientation.signs 1 0xa210))).map Grid.toRows)
private def box36647_9_gram329_run0 : Option (Grid 11) := box36647_9_gram329_run0Rows.map Grid.ofRows
private theorem box36647_9_gram329_run0_eq : (box36647_9_gram328_left.bind (run row36647Orientation.signs 1 0xa210)) = box36647_9_gram329_run0 := by decide +kernel

private theorem box36647_9_gram329_run : box36647_9_gram328_left.bind (run row36647Orientation.signs 1 0xa210) = box36647_9_gram329_run0 :=
  box36647_9_gram329_run0_eq

def box36647_9_gram329 : Tree 11 := .close 1 0xa210
private theorem box36647_9_gram329_checked : box36647_9_gram329.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram328_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram329_run (by decide +kernel)

private def box36647_9_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram328_right.bind (run row36647Orientation.signs 1 0xa210))).map Grid.toRows)
private def box36647_9_gram330_run0 : Option (Grid 11) := box36647_9_gram330_run0Rows.map Grid.ofRows
private theorem box36647_9_gram330_run0_eq : (box36647_9_gram328_right.bind (run row36647Orientation.signs 1 0xa210)) = box36647_9_gram330_run0 := by decide +kernel

private theorem box36647_9_gram330_run : box36647_9_gram328_right.bind (run row36647Orientation.signs 1 0xa210) = box36647_9_gram330_run0 :=
  box36647_9_gram330_run0_eq

def box36647_9_gram330 : Tree 11 := .close 1 0xa210
private theorem box36647_9_gram330_checked : box36647_9_gram330.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram328_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram330_run (by decide +kernel)

def box36647_9_gram328 : Tree 11 := .split 108 0xa0989864a083807390728742a36170613120715470837492637287427691804186a981a94296927672a5a76598647154749292a17691a96172a591547154a792749286a97496927672a59864a792956292a17691a961956186a9927672a5986491547154a79295627691956186a97496927672a57154a79292a17691a9617496927672a5986491547154a7927692956292a1a96195617496927672a59154a7927692605292a1a791a9619561506140519276915476929562605292a1a9619561a0215021a16521659154615482a692767694618495648654 4 5 (91635955666053) box36647_9_gram329 box36647_9_gram330
private theorem box36647_9_gram328_checked : box36647_9_gram328.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram327_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram328_run box36647_9_gram328_left_eq box36647_9_gram328_right_eq box36647_9_gram329_checked box36647_9_gram330_checked

private def box36647_9_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram327_right.bind (run row36647Orientation.signs 7 0x615464526542546142a6a4656154))).map Grid.toRows)
private def box36647_9_gram331_run0 : Option (Grid 11) := box36647_9_gram331_run0Rows.map Grid.ofRows
private theorem box36647_9_gram331_run0_eq : (box36647_9_gram327_right.bind (run row36647Orientation.signs 7 0x615464526542546142a6a4656154)) = box36647_9_gram331_run0 := by decide +kernel

private theorem box36647_9_gram331_run : box36647_9_gram327_right.bind (run row36647Orientation.signs 7 0x615464526542546142a6a4656154) = box36647_9_gram331_run0 :=
  box36647_9_gram331_run0_eq

def box36647_9_gram331 : Tree 11 := .close 7 0x615464526542546142a6a4656154
private theorem box36647_9_gram331_checked : box36647_9_gram331.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram327_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram331_run (by decide +kernel)

def box36647_9_gram327 : Tree 11 := .split 20 0x81a9a96174517165825471546152a052745142515021716521546152425121a9a96442a6a465a265 4 6 (-185942216481570) box36647_9_gram328 box36647_9_gram331
private theorem box36647_9_gram327_checked : box36647_9_gram327.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram326_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram327_run box36647_9_gram327_left_eq box36647_9_gram327_right_eq box36647_9_gram328_checked box36647_9_gram331_checked

private def box36647_9_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram326_right.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562a452984292a1312081a9429692767694915421544372956292a1a96174514296716561848254615292a1425181a921a9a964915482a6a465a265986495648654))).map Grid.toRows)
private def box36647_9_gram332_run0 : Option (Grid 11) := box36647_9_gram332_run0Rows.map Grid.ofRows
private theorem box36647_9_gram332_run0_eq : (box36647_9_gram326_right.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562a452984292a1312081a9429692767694915421544372956292a1a96174514296716561848254615292a1425181a921a9a964915482a6a465a265986495648654)) = box36647_9_gram332_run0 := by decide +kernel

private def box36647_9_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram332_run0.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562a452984292a1312081a9429692767694915421544372956292a1a96174514296716561848254615292a1425181a921a9))).map Grid.toRows)
private def box36647_9_gram332_run8 : Option (Grid 11) := box36647_9_gram332_run8Rows.map Grid.ofRows
private theorem box36647_9_gram332_run8_eq : (box36647_9_gram332_run0.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562a452984292a1312081a9429692767694915421544372956292a1a96174514296716561848254615292a1425181a921a9)) = box36647_9_gram332_run8 := by decide +kernel

private def box36647_9_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram332_run8.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562a452984292a1312081a9429692767694915421544372956292a1a96174514296))).map Grid.toRows)
private def box36647_9_gram332_run16 : Option (Grid 11) := box36647_9_gram332_run16Rows.map Grid.ofRows
private theorem box36647_9_gram332_run16_eq : (box36647_9_gram332_run8.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562a452984292a1312081a9429692767694915421544372956292a1a96174514296)) = box36647_9_gram332_run16 := by decide +kernel

private def box36647_9_gram332_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram332_run16.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562a452984292a1312081a9429692767694))).map Grid.toRows)
private def box36647_9_gram332_run24 : Option (Grid 11) := box36647_9_gram332_run24Rows.map Grid.ofRows
private theorem box36647_9_gram332_run24_eq : (box36647_9_gram332_run16.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562a452984292a1312081a9429692767694)) = box36647_9_gram332_run24 := by decide +kernel

private def box36647_9_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram332_run24.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562))).map Grid.toRows)
private def box36647_9_gram332_run32 : Option (Grid 11) := box36647_9_gram332_run32Rows.map Grid.ofRows
private theorem box36647_9_gram332_run32_eq : (box36647_9_gram332_run24.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562)) = box36647_9_gram332_run32 := by decide +kernel

private def box36647_9_gram332_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram332_run32.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a961956140515021))).map Grid.toRows)
private def box36647_9_gram332_run40 : Option (Grid 11) := box36647_9_gram332_run40Rows.map Grid.ofRows
private theorem box36647_9_gram332_run40_eq : (box36647_9_gram332_run32.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a961956140515021)) = box36647_9_gram332_run40 := by decide +kernel

private def box36647_9_gram332_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram332_run40.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a4526152))).map Grid.toRows)
private def box36647_9_gram332_run48 : Option (Grid 11) := box36647_9_gram332_run48Rows.map Grid.ofRows
private theorem box36647_9_gram332_run48_eq : (box36647_9_gram332_run40.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a4526152)) = box36647_9_gram332_run48 := by decide +kernel

private def box36647_9_gram332_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram332_run48.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a961956140513210))).map Grid.toRows)
private def box36647_9_gram332_run56 : Option (Grid 11) := box36647_9_gram332_run56Rows.map Grid.ofRows
private theorem box36647_9_gram332_run56_eq : (box36647_9_gram332_run48.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a961956140513210)) = box36647_9_gram332_run56 := by decide +kernel

private def box36647_9_gram332_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram332_run56.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a842969154))).map Grid.toRows)
private def box36647_9_gram332_run64 : Option (Grid 11) := box36647_9_gram332_run64Rows.map Grid.ofRows
private theorem box36647_9_gram332_run64_eq : (box36647_9_gram332_run56.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a842969154)) = box36647_9_gram332_run64 := by decide +kernel

private def box36647_9_gram332_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram332_run64.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452))).map Grid.toRows)
private def box36647_9_gram332_run72 : Option (Grid 11) := box36647_9_gram332_run72Rows.map Grid.ofRows
private theorem box36647_9_gram332_run72_eq : (box36647_9_gram332_run64.bind (run row36647Orientation.signs 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452)) = box36647_9_gram332_run72 := by decide +kernel

private def box36647_9_gram332_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram332_run72.bind (run row36647Orientation.signs 8 0x321032a53154a3424351534132403120))).map Grid.toRows)
private def box36647_9_gram332_run80 : Option (Grid 11) := box36647_9_gram332_run80Rows.map Grid.ofRows
private theorem box36647_9_gram332_run80_eq : (box36647_9_gram332_run72.bind (run row36647Orientation.signs 8 0x321032a53154a3424351534132403120)) = box36647_9_gram332_run80 := by decide +kernel

private theorem box36647_9_gram332_run : box36647_9_gram326_right.bind (run row36647Orientation.signs 88 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562a452984292a1312081a9429692767694915421544372956292a1a96174514296716561848254615292a1425181a921a9a964915482a6a465a265986495648654) = box36647_9_gram332_run80 :=
  run_from_eq row36647Orientation.signs 8 80 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562a452984292a1312081a9429692767694915421544372956292a1a96174514296716561848254615292a1425181a921a9a964915482a6a465a265986495648654 box36647_9_gram332_run0_eq (run_from_eq row36647Orientation.signs 8 72 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562a452984292a1312081a9429692767694915421544372956292a1a96174514296716561848254615292a1425181a921a9 box36647_9_gram332_run8_eq (run_from_eq row36647Orientation.signs 8 64 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562a452984292a1312081a9429692767694915421544372956292a1a96174514296 box36647_9_gram332_run16_eq (run_from_eq row36647Orientation.signs 8 56 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562a452984292a1312081a9429692767694 box36647_9_gram332_run24_eq (run_from_eq row36647Orientation.signs 8 48 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562 box36647_9_gram332_run32_eq (run_from_eq row36647Orientation.signs 8 40 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a961956140515021 box36647_9_gram332_run40_eq (run_from_eq row36647Orientation.signs 8 32 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a4526152 box36647_9_gram332_run48_eq (run_from_eq row36647Orientation.signs 8 24 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a961956140513210 box36647_9_gram332_run56_eq (run_from_eq row36647Orientation.signs 8 16 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a842969154 box36647_9_gram332_run64_eq (run_from_eq row36647Orientation.signs 8 8 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452 box36647_9_gram332_run72_eq (box36647_9_gram332_run80_eq))))))))))

def box36647_9_gram332 : Tree 11 := .close 88 0x321032a53154a342435153413240312043a85397429632a42154a4929562a452a34292a1a961324093a843a84296915461529842a34292a1a96195614051321082a943a8429691542154a492a45261529842a342504292a1a9619561405150213120321082a942966184915421549562a452984292a1312081a9429692767694915421544372956292a1a96174514296716561848254615292a1425181a921a9a964915482a6a465a265986495648654
private theorem box36647_9_gram332_checked : box36647_9_gram332.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram326_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram332_run (by decide +kernel)

def box36647_9_gram326 : Tree 11 := .split 4 0x9154986495648654 5 6 (110497207829156) box36647_9_gram327 box36647_9_gram332
private theorem box36647_9_gram326_checked : box36647_9_gram326.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram316_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram326_run box36647_9_gram326_left_eq box36647_9_gram326_right_eq box36647_9_gram327_checked box36647_9_gram332_checked

def box36647_9_gram316 : Tree 11 := .split 1 0xa496 4 5 (85348871611685) box36647_9_gram317 box36647_9_gram326
private theorem box36647_9_gram316_checked : box36647_9_gram316.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram315_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram316_run box36647_9_gram316_left_eq box36647_9_gram316_right_eq box36647_9_gram317_checked box36647_9_gram326_checked

private def box36647_9_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram315_right.bind (run row36647Orientation.signs 8 0x21a9a964a452425121a9a964a452425121a942a6a964a452425121a9a964a45242a6a465a4524265915442a69564))).map Grid.toRows)
private def box36647_9_gram333_run0 : Option (Grid 11) := box36647_9_gram333_run0Rows.map Grid.ofRows
private theorem box36647_9_gram333_run0_eq : (box36647_9_gram315_right.bind (run row36647Orientation.signs 8 0x21a9a964a452425121a9a964a452425121a942a6a964a452425121a9a964a45242a6a465a4524265915442a69564)) = box36647_9_gram333_run0 := by decide +kernel

private def box36647_9_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram333_run0.bind (run row36647Orientation.signs 8 0x21a9a964a452425121a9a964a452425121a942a6a964a452425121a9a964))).map Grid.toRows)
private def box36647_9_gram333_run8 : Option (Grid 11) := box36647_9_gram333_run8Rows.map Grid.ofRows
private theorem box36647_9_gram333_run8_eq : (box36647_9_gram333_run0.bind (run row36647Orientation.signs 8 0x21a9a964a452425121a9a964a452425121a942a6a964a452425121a9a964)) = box36647_9_gram333_run8 := by decide +kernel

private def box36647_9_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram333_run8.bind (run row36647Orientation.signs 7 0x21a9a964a452425121a9a964a452))).map Grid.toRows)
private def box36647_9_gram333_run16 : Option (Grid 11) := box36647_9_gram333_run16Rows.map Grid.ofRows
private theorem box36647_9_gram333_run16_eq : (box36647_9_gram333_run8.bind (run row36647Orientation.signs 7 0x21a9a964a452425121a9a964a452)) = box36647_9_gram333_run16 := by decide +kernel

private theorem box36647_9_gram333_run : box36647_9_gram315_right.bind (run row36647Orientation.signs 23 0x21a9a964a452425121a9a964a452425121a942a6a964a452425121a9a964a45242a6a465a4524265915442a69564) = box36647_9_gram333_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x21a9a964a452425121a9a964a452425121a942a6a964a452425121a9a964a45242a6a465a4524265915442a69564 box36647_9_gram333_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x21a9a964a452425121a9a964a452425121a942a6a964a452425121a9a964 box36647_9_gram333_run8_eq (box36647_9_gram333_run16_eq))

private def box36647_9_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram333_run16 0 0 4 5 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram333_left : Option (Grid 11) := box36647_9_gram333_leftRows.map Grid.ofRows
private theorem box36647_9_gram333_left_eq : splitChild? row36647Orientation.signs box36647_9_gram333_run16 0 0 4 5 (85348871611685) false = box36647_9_gram333_left := by decide +kernel

private def box36647_9_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram333_run16 0 0 4 5 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram333_right : Option (Grid 11) := box36647_9_gram333_rightRows.map Grid.ofRows
private theorem box36647_9_gram333_right_eq : splitChild? row36647Orientation.signs box36647_9_gram333_run16 0 0 4 5 (85348871611685) true = box36647_9_gram333_right := by decide +kernel

private def box36647_9_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram333_left.bind (run row36647Orientation.signs 8 0x425142a621a6a465a26561949154a452645265424251))).map Grid.toRows)
private def box36647_9_gram334_run0 : Option (Grid 11) := box36647_9_gram334_run0Rows.map Grid.ofRows
private theorem box36647_9_gram334_run0_eq : (box36647_9_gram333_left.bind (run row36647Orientation.signs 8 0x425142a621a6a465a26561949154a452645265424251)) = box36647_9_gram334_run0 := by decide +kernel

private def box36647_9_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram334_run0.bind (run row36647Orientation.signs 3 0x425142a621a6))).map Grid.toRows)
private def box36647_9_gram334_run8 : Option (Grid 11) := box36647_9_gram334_run8Rows.map Grid.ofRows
private theorem box36647_9_gram334_run8_eq : (box36647_9_gram334_run0.bind (run row36647Orientation.signs 3 0x425142a621a6)) = box36647_9_gram334_run8 := by decide +kernel

private theorem box36647_9_gram334_run : box36647_9_gram333_left.bind (run row36647Orientation.signs 11 0x425142a621a6a465a26561949154a452645265424251) = box36647_9_gram334_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x425142a621a6a465a26561949154a452645265424251 box36647_9_gram334_run0_eq (box36647_9_gram334_run8_eq)

def box36647_9_gram334 : Tree 11 := .close 11 0x425142a621a6a465a26561949154a452645265424251
private theorem box36647_9_gram334_checked : box36647_9_gram334.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram333_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram334_run (by decide +kernel)

private def box36647_9_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram333_right.bind (run row36647Orientation.signs 5 0x6542425121a661949154))).map Grid.toRows)
private def box36647_9_gram335_run0 : Option (Grid 11) := box36647_9_gram335_run0Rows.map Grid.ofRows
private theorem box36647_9_gram335_run0_eq : (box36647_9_gram333_right.bind (run row36647Orientation.signs 5 0x6542425121a661949154)) = box36647_9_gram335_run0 := by decide +kernel

private theorem box36647_9_gram335_run : box36647_9_gram333_right.bind (run row36647Orientation.signs 5 0x6542425121a661949154) = box36647_9_gram335_run0 :=
  box36647_9_gram335_run0_eq

def box36647_9_gram335 : Tree 11 := .close 5 0x6542425121a661949154
private theorem box36647_9_gram335_checked : box36647_9_gram335.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram333_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram335_run (by decide +kernel)

def box36647_9_gram333 : Tree 11 := .split 23 0x21a9a964a452425121a9a964a452425121a942a6a964a452425121a9a964a45242a6a465a4524265915442a69564 4 5 (85348871611685) box36647_9_gram334 box36647_9_gram335
private theorem box36647_9_gram333_checked : box36647_9_gram333.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram315_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram333_run box36647_9_gram333_left_eq box36647_9_gram333_right_eq box36647_9_gram334_checked box36647_9_gram335_checked

def box36647_9_gram315 : Tree 11 := .split 5 0x4251927621a5a2657652 4 6 (-173368048372835) box36647_9_gram316 box36647_9_gram333
private theorem box36647_9_gram315_checked : box36647_9_gram315.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram314_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram315_run box36647_9_gram315_left_eq box36647_9_gram315_right_eq box36647_9_gram316_checked box36647_9_gram333_checked

private def box36647_9_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram314_right.bind (run row36647Orientation.signs 6 0x61524251927621a5a2657652))).map Grid.toRows)
private def box36647_9_gram336_run0 : Option (Grid 11) := box36647_9_gram336_run0Rows.map Grid.ofRows
private theorem box36647_9_gram336_run0_eq : (box36647_9_gram314_right.bind (run row36647Orientation.signs 6 0x61524251927621a5a2657652)) = box36647_9_gram336_run0 := by decide +kernel

private theorem box36647_9_gram336_run : box36647_9_gram314_right.bind (run row36647Orientation.signs 6 0x61524251927621a5a2657652) = box36647_9_gram336_run0 :=
  box36647_9_gram336_run0_eq

private def box36647_9_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram336_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram336_left : Option (Grid 11) := box36647_9_gram336_leftRows.map Grid.ofRows
private theorem box36647_9_gram336_left_eq : splitChild? row36647Orientation.signs box36647_9_gram336_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram336_left := by decide +kernel

private def box36647_9_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram336_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram336_right : Option (Grid 11) := box36647_9_gram336_rightRows.map Grid.ofRows
private theorem box36647_9_gram336_right_eq : splitChild? row36647Orientation.signs box36647_9_gram336_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram336_right := by decide +kernel

private def box36647_9_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram336_left.bind (run row36647Orientation.signs 8 0x21a9429692a1a964a452429692a1425121a9a9649154a496a46574659564))).map Grid.toRows)
private def box36647_9_gram337_run0 : Option (Grid 11) := box36647_9_gram337_run0Rows.map Grid.ofRows
private theorem box36647_9_gram337_run0_eq : (box36647_9_gram336_left.bind (run row36647Orientation.signs 8 0x21a9429692a1a964a452429692a1425121a9a9649154a496a46574659564)) = box36647_9_gram337_run0 := by decide +kernel

private def box36647_9_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram337_run0.bind (run row36647Orientation.signs 7 0x21a9429692a1a964a452429692a1))).map Grid.toRows)
private def box36647_9_gram337_run8 : Option (Grid 11) := box36647_9_gram337_run8Rows.map Grid.ofRows
private theorem box36647_9_gram337_run8_eq : (box36647_9_gram337_run0.bind (run row36647Orientation.signs 7 0x21a9429692a1a964a452429692a1)) = box36647_9_gram337_run8 := by decide +kernel

private theorem box36647_9_gram337_run : box36647_9_gram336_left.bind (run row36647Orientation.signs 15 0x21a9429692a1a964a452429692a1425121a9a9649154a496a46574659564) = box36647_9_gram337_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x21a9429692a1a964a452429692a1425121a9a9649154a496a46574659564 box36647_9_gram337_run0_eq (box36647_9_gram337_run8_eq)

private def box36647_9_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram337_run8 0 0 4 5 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram337_left : Option (Grid 11) := box36647_9_gram337_leftRows.map Grid.ofRows
private theorem box36647_9_gram337_left_eq : splitChild? row36647Orientation.signs box36647_9_gram337_run8 0 0 4 5 (85348871611685) false = box36647_9_gram337_left := by decide +kernel

private def box36647_9_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram337_run8 0 0 4 5 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram337_right : Option (Grid 11) := box36647_9_gram337_rightRows.map Grid.ofRows
private theorem box36647_9_gram337_right_eq : splitChild? row36647Orientation.signs box36647_9_gram337_run8 0 0 4 5 (85348871611685) true = box36647_9_gram337_right := by decide +kernel

private def box36647_9_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram337_left.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961429691549562615292a1a961915421549562a06261526052854292a1a9614296825491542154615292a1a961425182a661949864956486549154215461524251))).map Grid.toRows)
private def box36647_9_gram338_run0 : Option (Grid 11) := box36647_9_gram338_run0Rows.map Grid.ofRows
private theorem box36647_9_gram338_run0_eq : (box36647_9_gram337_left.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961429691549562615292a1a961915421549562a06261526052854292a1a9614296825491542154615292a1a961425182a661949864956486549154215461524251)) = box36647_9_gram338_run0 := by decide +kernel

private def box36647_9_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram338_run0.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961429691549562615292a1a961915421549562a06261526052854292a1a9614296825491542154615292a1a961425182a6))).map Grid.toRows)
private def box36647_9_gram338_run8 : Option (Grid 11) := box36647_9_gram338_run8Rows.map Grid.ofRows
private theorem box36647_9_gram338_run8_eq : (box36647_9_gram338_run0.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961429691549562615292a1a961915421549562a06261526052854292a1a9614296825491542154615292a1a961425182a6)) = box36647_9_gram338_run8 := by decide +kernel

private def box36647_9_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram338_run8.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961429691549562615292a1a961915421549562a06261526052854292a1a9614296))).map Grid.toRows)
private def box36647_9_gram338_run16 : Option (Grid 11) := box36647_9_gram338_run16Rows.map Grid.ofRows
private theorem box36647_9_gram338_run16_eq : (box36647_9_gram338_run8.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961429691549562615292a1a961915421549562a06261526052854292a1a9614296)) = box36647_9_gram338_run16 := by decide +kernel

private def box36647_9_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram338_run16.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961429691549562615292a1a96191542154))).map Grid.toRows)
private def box36647_9_gram338_run24 : Option (Grid 11) := box36647_9_gram338_run24Rows.map Grid.ofRows
private theorem box36647_9_gram338_run24_eq : (box36647_9_gram338_run16.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961429691549562615292a1a96191542154)) = box36647_9_gram338_run24 := by decide +kernel

private def box36647_9_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram338_run24.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961))).map Grid.toRows)
private def box36647_9_gram338_run32 : Option (Grid 11) := box36647_9_gram338_run32Rows.map Grid.ofRows
private theorem box36647_9_gram338_run32_eq : (box36647_9_gram338_run24.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961)) = box36647_9_gram338_run32 := by decide +kernel

private def box36647_9_gram338_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram338_run32.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a961))).map Grid.toRows)
private def box36647_9_gram338_run40 : Option (Grid 11) := box36647_9_gram338_run40Rows.map Grid.ofRows
private theorem box36647_9_gram338_run40_eq : (box36647_9_gram338_run32.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a961)) = box36647_9_gram338_run40 := by decide +kernel

private def box36647_9_gram338_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram338_run40.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a942969154956261529842))).map Grid.toRows)
private def box36647_9_gram338_run48 : Option (Grid 11) := box36647_9_gram338_run48Rows.map Grid.ofRows
private theorem box36647_9_gram338_run48_eq : (box36647_9_gram338_run40.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a942969154956261529842)) = box36647_9_gram338_run48 := by decide +kernel

private def box36647_9_gram338_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram338_run48.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1))).map Grid.toRows)
private def box36647_9_gram338_run56 : Option (Grid 11) := box36647_9_gram338_run56Rows.map Grid.ofRows
private theorem box36647_9_gram338_run56_eq : (box36647_9_gram338_run48.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1)) = box36647_9_gram338_run56 := by decide +kernel

private def box36647_9_gram338_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram338_run56.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296))).map Grid.toRows)
private def box36647_9_gram338_run64 : Option (Grid 11) := box36647_9_gram338_run64Rows.map Grid.ofRows
private theorem box36647_9_gram338_run64_eq : (box36647_9_gram338_run56.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296)) = box36647_9_gram338_run64 := by decide +kernel

private def box36647_9_gram338_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram338_run64.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562))).map Grid.toRows)
private def box36647_9_gram338_run72 : Option (Grid 11) := box36647_9_gram338_run72Rows.map Grid.ofRows
private theorem box36647_9_gram338_run72_eq : (box36647_9_gram338_run64.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562)) = box36647_9_gram338_run72 := by decide +kernel

private def box36647_9_gram338_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram338_run72.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a94296985491549562))).map Grid.toRows)
private def box36647_9_gram338_run80 : Option (Grid 11) := box36647_9_gram338_run80Rows.map Grid.ofRows
private theorem box36647_9_gram338_run80_eq : (box36647_9_gram338_run72.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a94296985491549562)) = box36647_9_gram338_run80 := by decide +kernel

private def box36647_9_gram338_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram338_run80.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1))).map Grid.toRows)
private def box36647_9_gram338_run88 : Option (Grid 11) := box36647_9_gram338_run88Rows.map Grid.ofRows
private theorem box36647_9_gram338_run88_eq : (box36647_9_gram338_run80.bind (run row36647Orientation.signs 8 0x429631848154312085a99854a392938243729562a452954292a1)) = box36647_9_gram338_run88 := by decide +kernel

private def box36647_9_gram338_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram338_run88.bind (run row36647Orientation.signs 5 0x429631848154312085a9))).map Grid.toRows)
private def box36647_9_gram338_run96 : Option (Grid 11) := box36647_9_gram338_run96Rows.map Grid.ofRows
private theorem box36647_9_gram338_run96_eq : (box36647_9_gram338_run88.bind (run row36647Orientation.signs 5 0x429631848154312085a9)) = box36647_9_gram338_run96 := by decide +kernel

private theorem box36647_9_gram338_run : box36647_9_gram337_left.bind (run row36647Orientation.signs 101 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961429691549562615292a1a961915421549562a06261526052854292a1a9614296825491542154615292a1a961425182a661949864956486549154215461524251) = box36647_9_gram338_run96 :=
  run_from_eq row36647Orientation.signs 8 93 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961429691549562615292a1a961915421549562a06261526052854292a1a9614296825491542154615292a1a961425182a661949864956486549154215461524251 box36647_9_gram338_run0_eq (run_from_eq row36647Orientation.signs 8 85 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961429691549562615292a1a961915421549562a06261526052854292a1a9614296825491542154615292a1a961425182a6 box36647_9_gram338_run8_eq (run_from_eq row36647Orientation.signs 8 77 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961429691549562615292a1a961915421549562a06261526052854292a1a9614296 box36647_9_gram338_run16_eq (run_from_eq row36647Orientation.signs 8 69 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961429691549562615292a1a96191542154 box36647_9_gram338_run24_eq (run_from_eq row36647Orientation.signs 8 61 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961 box36647_9_gram338_run32_eq (run_from_eq row36647Orientation.signs 8 53 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a961 box36647_9_gram338_run40_eq (run_from_eq row36647Orientation.signs 8 45 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a942969154956261529842 box36647_9_gram338_run48_eq (run_from_eq row36647Orientation.signs 8 37 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1 box36647_9_gram338_run56_eq (run_from_eq row36647Orientation.signs 8 29 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296 box36647_9_gram338_run64_eq (run_from_eq row36647Orientation.signs 8 21 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562 box36647_9_gram338_run72_eq (run_from_eq row36647Orientation.signs 8 13 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a94296985491549562 box36647_9_gram338_run80_eq (run_from_eq row36647Orientation.signs 8 5 0x429631848154312085a99854a392938243729562a452954292a1 box36647_9_gram338_run88_eq (box36647_9_gram338_run96_eq))))))))))))

private def box36647_9_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram338_run96 0 0 5 6 (135645544046627) false).map Grid.toRows)
private def box36647_9_gram338_left : Option (Grid 11) := box36647_9_gram338_leftRows.map Grid.ofRows
private theorem box36647_9_gram338_left_eq : splitChild? row36647Orientation.signs box36647_9_gram338_run96 0 0 5 6 (135645544046627) false = box36647_9_gram338_left := by decide +kernel

private def box36647_9_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram338_run96 0 0 5 6 (135645544046627) true).map Grid.toRows)
private def box36647_9_gram338_right : Option (Grid 11) := box36647_9_gram338_rightRows.map Grid.ofRows
private theorem box36647_9_gram338_right_eq : splitChild? row36647Orientation.signs box36647_9_gram338_run96 0 0 5 6 (135645544046627) true = box36647_9_gram338_right := by decide +kernel

private def box36647_9_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram338_left.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021324043a842969276a265a1657692a492a34240814051804150213210))).map Grid.toRows)
private def box36647_9_gram339_run0 : Option (Grid 11) := box36647_9_gram339_run0Rows.map Grid.ofRows
private theorem box36647_9_gram339_run0_eq : (box36647_9_gram338_left.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021324043a842969276a265a1657692a492a34240814051804150213210)) = box36647_9_gram339_run0 := by decide +kernel

private def box36647_9_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram339_run0.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021324043a842969276a265a165))).map Grid.toRows)
private def box36647_9_gram339_run8 : Option (Grid 11) := box36647_9_gram339_run8Rows.map Grid.ofRows
private theorem box36647_9_gram339_run8_eq : (box36647_9_gram339_run0.bind (run row36647Orientation.signs 8 0xa120a210a1652154a0836152a3428041a021324043a842969276a265a165)) = box36647_9_gram339_run8 := by decide +kernel

private def box36647_9_gram339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram339_run8.bind (run row36647Orientation.signs 7 0xa120a210a1652154a0836152a342))).map Grid.toRows)
private def box36647_9_gram339_run16 : Option (Grid 11) := box36647_9_gram339_run16Rows.map Grid.ofRows
private theorem box36647_9_gram339_run16_eq : (box36647_9_gram339_run8.bind (run row36647Orientation.signs 7 0xa120a210a1652154a0836152a342)) = box36647_9_gram339_run16 := by decide +kernel

private theorem box36647_9_gram339_run : box36647_9_gram338_left.bind (run row36647Orientation.signs 23 0xa120a210a1652154a0836152a3428041a021324043a842969276a265a1657692a492a34240814051804150213210) = box36647_9_gram339_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa120a210a1652154a0836152a3428041a021324043a842969276a265a1657692a492a34240814051804150213210 box36647_9_gram339_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa120a210a1652154a0836152a3428041a021324043a842969276a265a165 box36647_9_gram339_run8_eq (box36647_9_gram339_run16_eq))

def box36647_9_gram339 : Tree 11 := .close 23 0xa120a210a1652154a0836152a3428041a021324043a842969276a265a1657692a492a34240814051804150213210
private theorem box36647_9_gram339_checked : box36647_9_gram339.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram338_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram339_run (by decide +kernel)

private def box36647_9_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram338_right.bind (run row36647Orientation.signs 8 0xa21021a99276a19576949154a08391a274929562a342a04292a1a9618041a021324043a842969276749576857465a265a165865492549154a4926152a342408195614051804150213210))).map Grid.toRows)
private def box36647_9_gram340_run0 : Option (Grid 11) := box36647_9_gram340_run0Rows.map Grid.ofRows
private theorem box36647_9_gram340_run0_eq : (box36647_9_gram338_right.bind (run row36647Orientation.signs 8 0xa21021a99276a19576949154a08391a274929562a342a04292a1a9618041a021324043a842969276749576857465a265a165865492549154a4926152a342408195614051804150213210)) = box36647_9_gram340_run0 := by decide +kernel

private def box36647_9_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram340_run0.bind (run row36647Orientation.signs 8 0xa21021a99276a19576949154a08391a274929562a342a04292a1a9618041a021324043a842969276749576857465a265a165865492549154a492))).map Grid.toRows)
private def box36647_9_gram340_run8 : Option (Grid 11) := box36647_9_gram340_run8Rows.map Grid.ofRows
private theorem box36647_9_gram340_run8_eq : (box36647_9_gram340_run0.bind (run row36647Orientation.signs 8 0xa21021a99276a19576949154a08391a274929562a342a04292a1a9618041a021324043a842969276749576857465a265a165865492549154a492)) = box36647_9_gram340_run8 := by decide +kernel

private def box36647_9_gram340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram340_run8.bind (run row36647Orientation.signs 8 0xa21021a99276a19576949154a08391a274929562a342a04292a1a9618041a021324043a8429692767495))).map Grid.toRows)
private def box36647_9_gram340_run16 : Option (Grid 11) := box36647_9_gram340_run16Rows.map Grid.ofRows
private theorem box36647_9_gram340_run16_eq : (box36647_9_gram340_run8.bind (run row36647Orientation.signs 8 0xa21021a99276a19576949154a08391a274929562a342a04292a1a9618041a021324043a8429692767495)) = box36647_9_gram340_run16 := by decide +kernel

private def box36647_9_gram340_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram340_run16.bind (run row36647Orientation.signs 8 0xa21021a99276a19576949154a08391a274929562a342a04292a1))).map Grid.toRows)
private def box36647_9_gram340_run24 : Option (Grid 11) := box36647_9_gram340_run24Rows.map Grid.ofRows
private theorem box36647_9_gram340_run24_eq : (box36647_9_gram340_run16.bind (run row36647Orientation.signs 8 0xa21021a99276a19576949154a08391a274929562a342a04292a1)) = box36647_9_gram340_run24 := by decide +kernel

private def box36647_9_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram340_run24.bind (run row36647Orientation.signs 5 0xa21021a99276a1957694))).map Grid.toRows)
private def box36647_9_gram340_run32 : Option (Grid 11) := box36647_9_gram340_run32Rows.map Grid.ofRows
private theorem box36647_9_gram340_run32_eq : (box36647_9_gram340_run24.bind (run row36647Orientation.signs 5 0xa21021a99276a1957694)) = box36647_9_gram340_run32 := by decide +kernel

private theorem box36647_9_gram340_run : box36647_9_gram338_right.bind (run row36647Orientation.signs 37 0xa21021a99276a19576949154a08391a274929562a342a04292a1a9618041a021324043a842969276749576857465a265a165865492549154a4926152a342408195614051804150213210) = box36647_9_gram340_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0xa21021a99276a19576949154a08391a274929562a342a04292a1a9618041a021324043a842969276749576857465a265a165865492549154a4926152a342408195614051804150213210 box36647_9_gram340_run0_eq (run_from_eq row36647Orientation.signs 8 21 0xa21021a99276a19576949154a08391a274929562a342a04292a1a9618041a021324043a842969276749576857465a265a165865492549154a492 box36647_9_gram340_run8_eq (run_from_eq row36647Orientation.signs 8 13 0xa21021a99276a19576949154a08391a274929562a342a04292a1a9618041a021324043a8429692767495 box36647_9_gram340_run16_eq (run_from_eq row36647Orientation.signs 8 5 0xa21021a99276a19576949154a08391a274929562a342a04292a1 box36647_9_gram340_run24_eq (box36647_9_gram340_run32_eq))))

def box36647_9_gram340 : Tree 11 := .close 37 0xa21021a99276a19576949154a08391a274929562a342a04292a1a9618041a021324043a842969276749576857465a265a165865492549154a4926152a342408195614051804150213210
private theorem box36647_9_gram340_checked : box36647_9_gram340.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram338_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram340_run (by decide +kernel)

def box36647_9_gram338 : Tree 11 := .split 101 0x429631848154312085a99854a392938243729562a452954292a1a961321085a982a942969854915495626152954292a1a9614051915421549562615292a1a96150213120321085a94296927698549154215476929562954292a1a961312085a94296915495626152984292a1a961915421549562615292a1a96182a981a9429691542154956292a1a961429691549562615292a1a961915421549562a06261526052854292a1a9614296825491542154615292a1a961425182a661949864956486549154215461524251 5 6 (135645544046627) box36647_9_gram339 box36647_9_gram340
private theorem box36647_9_gram338_checked : box36647_9_gram338.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram337_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram338_run box36647_9_gram338_left_eq box36647_9_gram338_right_eq box36647_9_gram339_checked box36647_9_gram340_checked

private def box36647_9_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram337_right.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542a34292a182a943a8429691542154a4929562a4529542a34292a1a961429692a4825491544372a4526152425182a64296746592a49864956486542154a4524251))).map Grid.toRows)
private def box36647_9_gram341_run0 : Option (Grid 11) := box36647_9_gram341_run0Rows.map Grid.ofRows
private theorem box36647_9_gram341_run0_eq : (box36647_9_gram337_right.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542a34292a182a943a8429691542154a4929562a4529542a34292a1a961429692a4825491544372a4526152425182a64296746592a49864956486542154a4524251)) = box36647_9_gram341_run0 := by decide +kernel

private def box36647_9_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram341_run0.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542a34292a182a943a8429691542154a4929562a4529542a34292a1a961429692a4825491544372a4526152425182a64296))).map Grid.toRows)
private def box36647_9_gram341_run8 : Option (Grid 11) := box36647_9_gram341_run8Rows.map Grid.ofRows
private theorem box36647_9_gram341_run8_eq : (box36647_9_gram341_run0.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542a34292a182a943a8429691542154a4929562a4529542a34292a1a961429692a4825491544372a4526152425182a64296)) = box36647_9_gram341_run8 := by decide +kernel

private def box36647_9_gram341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram341_run8.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542a34292a182a943a8429691542154a4929562a4529542a34292a1a961429692a4))).map Grid.toRows)
private def box36647_9_gram341_run16 : Option (Grid 11) := box36647_9_gram341_run16Rows.map Grid.ofRows
private theorem box36647_9_gram341_run16_eq : (box36647_9_gram341_run8.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542a34292a182a943a8429691542154a4929562a4529542a34292a1a961429692a4)) = box36647_9_gram341_run16 := by decide +kernel

private def box36647_9_gram341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram341_run16.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542a34292a182a943a8429691542154a492))).map Grid.toRows)
private def box36647_9_gram341_run24 : Option (Grid 11) := box36647_9_gram341_run24Rows.map Grid.ofRows
private theorem box36647_9_gram341_run24_eq : (box36647_9_gram341_run16.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542a34292a182a943a8429691542154a492)) = box36647_9_gram341_run24 := by decide +kernel

private def box36647_9_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram341_run24.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542))).map Grid.toRows)
private def box36647_9_gram341_run32 : Option (Grid 11) := box36647_9_gram341_run32Rows.map Grid.ofRows
private theorem box36647_9_gram341_run32_eq : (box36647_9_gram341_run24.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542)) = box36647_9_gram341_run32 := by decide +kernel

private def box36647_9_gram341_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram341_run32.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a4))).map Grid.toRows)
private def box36647_9_gram341_run40 : Option (Grid 11) := box36647_9_gram341_run40Rows.map Grid.ofRows
private theorem box36647_9_gram341_run40_eq : (box36647_9_gram341_run32.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a4)) = box36647_9_gram341_run40 := by decide +kernel

private def box36647_9_gram341_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram341_run40.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1))).map Grid.toRows)
private def box36647_9_gram341_run48 : Option (Grid 11) := box36647_9_gram341_run48Rows.map Grid.ofRows
private theorem box36647_9_gram341_run48_eq : (box36647_9_gram341_run40.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1)) = box36647_9_gram341_run48 := by decide +kernel

private def box36647_9_gram341_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram341_run48.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a4))).map Grid.toRows)
private def box36647_9_gram341_run56 : Option (Grid 11) := box36647_9_gram341_run56Rows.map Grid.ofRows
private theorem box36647_9_gram341_run56_eq : (box36647_9_gram341_run48.bind (run row36647Orientation.signs 8 0x54313120321043a853973197937532a4)) = box36647_9_gram341_run56 := by decide +kernel

private theorem box36647_9_gram341_run : box36647_9_gram337_right.bind (run row36647Orientation.signs 64 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542a34292a182a943a8429691542154a4929562a4529542a34292a1a961429692a4825491544372a4526152425182a64296746592a49864956486542154a4524251) = box36647_9_gram341_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542a34292a182a943a8429691542154a4929562a4529542a34292a1a961429692a4825491544372a4526152425182a64296746592a49864956486542154a4524251 box36647_9_gram341_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542a34292a182a943a8429691542154a4929562a4529542a34292a1a961429692a4825491544372a4526152425182a64296 box36647_9_gram341_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542a34292a182a943a8429691542154a4929562a4529542a34292a1a961429692a4 box36647_9_gram341_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542a34292a182a943a8429691542154a492 box36647_9_gram341_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542 box36647_9_gram341_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a4 box36647_9_gram341_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1 box36647_9_gram341_run48_eq (box36647_9_gram341_run56_eq)))))))

def box36647_9_gram341 : Tree 11 := .close 64 0x54313120321043a853973197937532a49154715421547492a4529542a34293a1a9615341312043a842969276749532a491547692a49243829562a45261529542a34292a182a943a8429691542154a4929562a4529542a34292a1a961429692a4825491544372a4526152425182a64296746592a49864956486542154a4524251
private theorem box36647_9_gram341_checked : box36647_9_gram341.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram337_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram341_run (by decide +kernel)

def box36647_9_gram337 : Tree 11 := .split 15 0x21a9429692a1a964a452429692a1425121a9a9649154a496a46574659564 4 5 (85348871611685) box36647_9_gram338 box36647_9_gram341
private theorem box36647_9_gram337_checked : box36647_9_gram337.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram336_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram337_run box36647_9_gram337_left_eq box36647_9_gram337_right_eq box36647_9_gram338_checked box36647_9_gram341_checked

private def box36647_9_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram336_right.bind (run row36647Orientation.signs 7 0x429692a1a9649154a45242a69564))).map Grid.toRows)
private def box36647_9_gram342_run0 : Option (Grid 11) := box36647_9_gram342_run0Rows.map Grid.ofRows
private theorem box36647_9_gram342_run0_eq : (box36647_9_gram336_right.bind (run row36647Orientation.signs 7 0x429692a1a9649154a45242a69564)) = box36647_9_gram342_run0 := by decide +kernel

private theorem box36647_9_gram342_run : box36647_9_gram336_right.bind (run row36647Orientation.signs 7 0x429692a1a9649154a45242a69564) = box36647_9_gram342_run0 :=
  box36647_9_gram342_run0_eq

private def box36647_9_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram342_run0 0 0 4 5 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram342_left : Option (Grid 11) := box36647_9_gram342_leftRows.map Grid.ofRows
private theorem box36647_9_gram342_left_eq : splitChild? row36647Orientation.signs box36647_9_gram342_run0 0 0 4 5 (85348871611685) false = box36647_9_gram342_left := by decide +kernel

private def box36647_9_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram342_run0 0 0 4 5 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram342_right : Option (Grid 11) := box36647_9_gram342_rightRows.map Grid.ofRows
private theorem box36647_9_gram342_right_eq : splitChild? row36647Orientation.signs box36647_9_gram342_run0 0 0 4 5 (85348871611685) true = box36647_9_gram342_right := by decide +kernel

private def box36647_9_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram342_left.bind (run row36647Orientation.signs 8 0x9642429692a4a492a462a4526452425121a9429692a1a9616194a9649154a4524251))).map Grid.toRows)
private def box36647_9_gram343_run0 : Option (Grid 11) := box36647_9_gram343_run0Rows.map Grid.ofRows
private theorem box36647_9_gram343_run0_eq : (box36647_9_gram342_left.bind (run row36647Orientation.signs 8 0x9642429692a4a492a462a4526452425121a9429692a1a9616194a9649154a4524251)) = box36647_9_gram343_run0 := by decide +kernel

private def box36647_9_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram343_run0.bind (run row36647Orientation.signs 8 0x9642429692a4a492a462a4526452425121a9))).map Grid.toRows)
private def box36647_9_gram343_run8 : Option (Grid 11) := box36647_9_gram343_run8Rows.map Grid.ofRows
private theorem box36647_9_gram343_run8_eq : (box36647_9_gram343_run0.bind (run row36647Orientation.signs 8 0x9642429692a4a492a462a4526452425121a9)) = box36647_9_gram343_run8 := by decide +kernel

private def box36647_9_gram343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram343_run8.bind (run row36647Orientation.signs 1 0x9642))).map Grid.toRows)
private def box36647_9_gram343_run16 : Option (Grid 11) := box36647_9_gram343_run16Rows.map Grid.ofRows
private theorem box36647_9_gram343_run16_eq : (box36647_9_gram343_run8.bind (run row36647Orientation.signs 1 0x9642)) = box36647_9_gram343_run16 := by decide +kernel

private theorem box36647_9_gram343_run : box36647_9_gram342_left.bind (run row36647Orientation.signs 17 0x9642429692a4a492a462a4526452425121a9429692a1a9616194a9649154a4524251) = box36647_9_gram343_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x9642429692a4a492a462a4526452425121a9429692a1a9616194a9649154a4524251 box36647_9_gram343_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x9642429692a4a492a462a4526452425121a9 box36647_9_gram343_run8_eq (box36647_9_gram343_run16_eq))

def box36647_9_gram343 : Tree 11 := .close 17 0x9642429692a4a492a462a4526452425121a9429692a1a9616194a9649154a4524251
private theorem box36647_9_gram343_checked : box36647_9_gram343.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram342_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram343_run (by decide +kernel)

private def box36647_9_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram342_right.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a9429661949154615292a1a96121a96194a96495649154a452))).map Grid.toRows)
private def box36647_9_gram344_run0 : Option (Grid 11) := box36647_9_gram344_run0Rows.map Grid.ofRows
private theorem box36647_9_gram344_run0_eq : (box36647_9_gram342_right.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a9429661949154615292a1a96121a96194a96495649154a452)) = box36647_9_gram344_run0 := by decide +kernel

private def box36647_9_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram344_run0.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a94296619491546152))).map Grid.toRows)
private def box36647_9_gram344_run8 : Option (Grid 11) := box36647_9_gram344_run8Rows.map Grid.ofRows
private theorem box36647_9_gram344_run8_eq : (box36647_9_gram344_run0.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a94296619491546152)) = box36647_9_gram344_run8 := by decide +kernel

private def box36647_9_gram344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram344_run8.bind (run row36647Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box36647_9_gram344_run16 : Option (Grid 11) := box36647_9_gram344_run16Rows.map Grid.ofRows
private theorem box36647_9_gram344_run16_eq : (box36647_9_gram344_run8.bind (run row36647Orientation.signs 2 0x42969264)) = box36647_9_gram344_run16 := by decide +kernel

private theorem box36647_9_gram344_run : box36647_9_gram342_right.bind (run row36647Orientation.signs 18 0x4296926492a1a961425121a9429661949154615292a1a96121a96194a96495649154a452) = box36647_9_gram344_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x4296926492a1a961425121a9429661949154615292a1a96121a96194a96495649154a452 box36647_9_gram344_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x4296926492a1a961425121a94296619491546152 box36647_9_gram344_run8_eq (box36647_9_gram344_run16_eq))

def box36647_9_gram344 : Tree 11 := .close 18 0x4296926492a1a961425121a9429661949154615292a1a96121a96194a96495649154a452
private theorem box36647_9_gram344_checked : box36647_9_gram344.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram342_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram344_run (by decide +kernel)

def box36647_9_gram342 : Tree 11 := .split 7 0x429692a1a9649154a45242a69564 4 5 (85348871611685) box36647_9_gram343 box36647_9_gram344
private theorem box36647_9_gram342_checked : box36647_9_gram342.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram336_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram342_run box36647_9_gram342_left_eq box36647_9_gram342_right_eq box36647_9_gram343_checked box36647_9_gram344_checked

def box36647_9_gram336 : Tree 11 := .split 6 0x61524251927621a5a2657652 4 6 (-173368048372835) box36647_9_gram337 box36647_9_gram342
private theorem box36647_9_gram336_checked : box36647_9_gram336.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram314_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram336_run box36647_9_gram336_left_eq box36647_9_gram336_right_eq box36647_9_gram337_checked box36647_9_gram342_checked

def box36647_9_gram314 : Tree 11 := .split 0 0x0 5 6 (123071375937892) box36647_9_gram315 box36647_9_gram336
theorem box36647_9_gram314_checked : box36647_9_gram314.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram274_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram314_run box36647_9_gram314_left_eq box36647_9_gram314_right_eq box36647_9_gram315_checked box36647_9_gram336_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
