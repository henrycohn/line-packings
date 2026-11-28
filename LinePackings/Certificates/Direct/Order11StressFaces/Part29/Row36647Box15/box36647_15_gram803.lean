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
private def box36647_15_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram773_right.bind (run row36647Orientation.signs 4 0x5062605250624296))).map Grid.toRows)
private def box36647_15_gram803_run0 : Option (Grid 11) := box36647_15_gram803_run0Rows.map Grid.ofRows
private theorem box36647_15_gram803_run0_eq : (box36647_15_gram773_right.bind (run row36647Orientation.signs 4 0x5062605250624296)) = box36647_15_gram803_run0 := by decide +kernel

private theorem box36647_15_gram803_run : box36647_15_gram773_right.bind (run row36647Orientation.signs 4 0x5062605250624296) = box36647_15_gram803_run0 :=
  box36647_15_gram803_run0_eq

private def box36647_15_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram803_run0 0 0 4 5 (29194608781758) false).map Grid.toRows)
private def box36647_15_gram803_left : Option (Grid 11) := box36647_15_gram803_leftRows.map Grid.ofRows
private theorem box36647_15_gram803_left_eq : splitChild? row36647Orientation.signs box36647_15_gram803_run0 0 0 4 5 (29194608781758) false = box36647_15_gram803_left := by decide +kernel

private def box36647_15_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram803_run0 0 0 4 5 (29194608781758) true).map Grid.toRows)
private def box36647_15_gram803_right : Option (Grid 11) := box36647_15_gram803_rightRows.map Grid.ofRows
private theorem box36647_15_gram803_right_eq : splitChild? row36647Orientation.signs box36647_15_gram803_run0 0 0 4 5 (29194608781758) true = box36647_15_gram803_right := by decide +kernel

private theorem box36647_15_gram804_run : box36647_15_gram803_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram803_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram803_left

private def box36647_15_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram803_left 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram804_left : Option (Grid 11) := box36647_15_gram804_leftRows.map Grid.ofRows
private theorem box36647_15_gram804_left_eq : splitChild? row36647Orientation.signs box36647_15_gram803_left 0 0 4 6 (-127423732327198) false = box36647_15_gram804_left := by decide +kernel

private def box36647_15_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram803_left 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram804_right : Option (Grid 11) := box36647_15_gram804_rightRows.map Grid.ofRows
private theorem box36647_15_gram804_right_eq : splitChild? row36647Orientation.signs box36647_15_gram803_left 0 0 4 6 (-127423732327198) true = box36647_15_gram804_right := by decide +kernel

private theorem box36647_15_gram805_run : box36647_15_gram804_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram804_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram804_left

private def box36647_15_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram804_left 0 0 5 6 (176538294099918) false).map Grid.toRows)
private def box36647_15_gram805_left : Option (Grid 11) := box36647_15_gram805_leftRows.map Grid.ofRows
private theorem box36647_15_gram805_left_eq : splitChild? row36647Orientation.signs box36647_15_gram804_left 0 0 5 6 (176538294099918) false = box36647_15_gram805_left := by decide +kernel

private def box36647_15_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram804_left 0 0 5 6 (176538294099918) true).map Grid.toRows)
private def box36647_15_gram805_right : Option (Grid 11) := box36647_15_gram805_rightRows.map Grid.ofRows
private theorem box36647_15_gram805_right_eq : splitChild? row36647Orientation.signs box36647_15_gram804_left 0 0 5 6 (176538294099918) true = box36647_15_gram805_right := by decide +kernel

private def box36647_15_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram805_left.bind (run row36647Orientation.signs 2 0xa2654265))).map Grid.toRows)
private def box36647_15_gram806_run0 : Option (Grid 11) := box36647_15_gram806_run0Rows.map Grid.ofRows
private theorem box36647_15_gram806_run0_eq : (box36647_15_gram805_left.bind (run row36647Orientation.signs 2 0xa2654265)) = box36647_15_gram806_run0 := by decide +kernel

private theorem box36647_15_gram806_run : box36647_15_gram805_left.bind (run row36647Orientation.signs 2 0xa2654265) = box36647_15_gram806_run0 :=
  box36647_15_gram806_run0_eq

private def box36647_15_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram806_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram806_left : Option (Grid 11) := box36647_15_gram806_leftRows.map Grid.ofRows
private theorem box36647_15_gram806_left_eq : splitChild? row36647Orientation.signs box36647_15_gram806_run0 0 0 4 5 (16915968338578) false = box36647_15_gram806_left := by decide +kernel

private def box36647_15_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram806_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram806_right : Option (Grid 11) := box36647_15_gram806_rightRows.map Grid.ofRows
private theorem box36647_15_gram806_right_eq : splitChild? row36647Orientation.signs box36647_15_gram806_run0 0 0 4 5 (16915968338578) true = box36647_15_gram806_right := by decide +kernel

private def box36647_15_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram806_left.bind (run row36647Orientation.signs 8 0x421061524052421043a8a4654265215440515041))).map Grid.toRows)
private def box36647_15_gram807_run0 : Option (Grid 11) := box36647_15_gram807_run0Rows.map Grid.ofRows
private theorem box36647_15_gram807_run0_eq : (box36647_15_gram806_left.bind (run row36647Orientation.signs 8 0x421061524052421043a8a4654265215440515041)) = box36647_15_gram807_run0 := by decide +kernel

private def box36647_15_gram807_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram807_run0.bind (run row36647Orientation.signs 2 0x42106152))).map Grid.toRows)
private def box36647_15_gram807_run8 : Option (Grid 11) := box36647_15_gram807_run8Rows.map Grid.ofRows
private theorem box36647_15_gram807_run8_eq : (box36647_15_gram807_run0.bind (run row36647Orientation.signs 2 0x42106152)) = box36647_15_gram807_run8 := by decide +kernel

private theorem box36647_15_gram807_run : box36647_15_gram806_left.bind (run row36647Orientation.signs 10 0x421061524052421043a8a4654265215440515041) = box36647_15_gram807_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x421061524052421043a8a4654265215440515041 box36647_15_gram807_run0_eq (box36647_15_gram807_run8_eq)

private def box36647_15_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram807_run8 0 0 4 6 (-139702372770378) false).map Grid.toRows)
private def box36647_15_gram807_left : Option (Grid 11) := box36647_15_gram807_leftRows.map Grid.ofRows
private theorem box36647_15_gram807_left_eq : splitChild? row36647Orientation.signs box36647_15_gram807_run8 0 0 4 6 (-139702372770378) false = box36647_15_gram807_left := by decide +kernel

private def box36647_15_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram807_run8 0 0 4 6 (-139702372770378) true).map Grid.toRows)
private def box36647_15_gram807_right : Option (Grid 11) := box36647_15_gram807_rightRows.map Grid.ofRows
private theorem box36647_15_gram807_right_eq : splitChild? row36647Orientation.signs box36647_15_gram807_run8 0 0 4 6 (-139702372770378) true = box36647_15_gram807_right := by decide +kernel

private def box36647_15_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram807_left.bind (run row36647Orientation.signs 5 0x6194915482a686a49564))).map Grid.toRows)
private def box36647_15_gram808_run0 : Option (Grid 11) := box36647_15_gram808_run0Rows.map Grid.ofRows
private theorem box36647_15_gram808_run0_eq : (box36647_15_gram807_left.bind (run row36647Orientation.signs 5 0x6194915482a686a49564)) = box36647_15_gram808_run0 := by decide +kernel

private theorem box36647_15_gram808_run : box36647_15_gram807_left.bind (run row36647Orientation.signs 5 0x6194915482a686a49564) = box36647_15_gram808_run0 :=
  box36647_15_gram808_run0_eq

private def box36647_15_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram808_run0 0 0 5 6 (164259653656738) false).map Grid.toRows)
private def box36647_15_gram808_left : Option (Grid 11) := box36647_15_gram808_leftRows.map Grid.ofRows
private theorem box36647_15_gram808_left_eq : splitChild? row36647Orientation.signs box36647_15_gram808_run0 0 0 5 6 (164259653656738) false = box36647_15_gram808_left := by decide +kernel

private def box36647_15_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram808_run0 0 0 5 6 (164259653656738) true).map Grid.toRows)
private def box36647_15_gram808_right : Option (Grid 11) := box36647_15_gram808_rightRows.map Grid.ofRows
private theorem box36647_15_gram808_right_eq : splitChild? row36647Orientation.signs box36647_15_gram808_run0 0 0 5 6 (164259653656738) true = box36647_15_gram808_right := by decide +kernel

private def box36647_15_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram808_left.bind (run row36647Orientation.signs 8 0x425121a0a0988096a065a08490545042904142108096986490544061405186a4a9649164615260525042a465a265426521655062))).map Grid.toRows)
private def box36647_15_gram809_run0 : Option (Grid 11) := box36647_15_gram809_run0Rows.map Grid.ofRows
private theorem box36647_15_gram809_run0_eq : (box36647_15_gram808_left.bind (run row36647Orientation.signs 8 0x425121a0a0988096a065a08490545042904142108096986490544061405186a4a9649164615260525042a465a265426521655062)) = box36647_15_gram809_run0 := by decide +kernel

private def box36647_15_gram809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram809_run0.bind (run row36647Orientation.signs 8 0x425121a0a0988096a065a08490545042904142108096986490544061405186a4a9649164))).map Grid.toRows)
private def box36647_15_gram809_run8 : Option (Grid 11) := box36647_15_gram809_run8Rows.map Grid.ofRows
private theorem box36647_15_gram809_run8_eq : (box36647_15_gram809_run0.bind (run row36647Orientation.signs 8 0x425121a0a0988096a065a08490545042904142108096986490544061405186a4a9649164)) = box36647_15_gram809_run8 := by decide +kernel

private def box36647_15_gram809_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram809_run8.bind (run row36647Orientation.signs 8 0x425121a0a0988096a065a0849054504290414210))).map Grid.toRows)
private def box36647_15_gram809_run16 : Option (Grid 11) := box36647_15_gram809_run16Rows.map Grid.ofRows
private theorem box36647_15_gram809_run16_eq : (box36647_15_gram809_run8.bind (run row36647Orientation.signs 8 0x425121a0a0988096a065a0849054504290414210)) = box36647_15_gram809_run16 := by decide +kernel

private def box36647_15_gram809_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram809_run16.bind (run row36647Orientation.signs 2 0x425121a0))).map Grid.toRows)
private def box36647_15_gram809_run24 : Option (Grid 11) := box36647_15_gram809_run24Rows.map Grid.ofRows
private theorem box36647_15_gram809_run24_eq : (box36647_15_gram809_run16.bind (run row36647Orientation.signs 2 0x425121a0)) = box36647_15_gram809_run24 := by decide +kernel

private theorem box36647_15_gram809_run : box36647_15_gram808_left.bind (run row36647Orientation.signs 26 0x425121a0a0988096a065a08490545042904142108096986490544061405186a4a9649164615260525042a465a265426521655062) = box36647_15_gram809_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x425121a0a0988096a065a08490545042904142108096986490544061405186a4a9649164615260525042a465a265426521655062 box36647_15_gram809_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x425121a0a0988096a065a08490545042904142108096986490544061405186a4a9649164 box36647_15_gram809_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x425121a0a0988096a065a0849054504290414210 box36647_15_gram809_run16_eq (box36647_15_gram809_run24_eq)))

def box36647_15_gram809 : Tree 11 := .close 26 0x425121a0a0988096a065a08490545042904142108096986490544061405186a4a9649164615260525042a465a265426521655062
private theorem box36647_15_gram809_checked : box36647_15_gram809.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram808_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram809_run (by decide +kernel)

private def box36647_15_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram808_right.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a963849864856463726152605250427061405132703120421092a676a5216586a46194a9649254915471547062a752a0526052405250427495a465a2654265956450626052))).map Grid.toRows)
private def box36647_15_gram810_run0 : Option (Grid 11) := box36647_15_gram810_run0Rows.map Grid.ofRows
private theorem box36647_15_gram810_run0_eq : (box36647_15_gram808_right.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a963849864856463726152605250427061405132703120421092a676a5216586a46194a9649254915471547062a752a0526052405250427495a465a2654265956450626052)) = box36647_15_gram810_run0 := by decide +kernel

private def box36647_15_gram810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram810_run0.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a963849864856463726152605250427061405132703120421092a676a5216586a46194a9649254915471547062a752a05260524052))).map Grid.toRows)
private def box36647_15_gram810_run8 : Option (Grid 11) := box36647_15_gram810_run8Rows.map Grid.ofRows
private theorem box36647_15_gram810_run8_eq : (box36647_15_gram810_run0.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a963849864856463726152605250427061405132703120421092a676a5216586a46194a9649254915471547062a752a05260524052)) = box36647_15_gram810_run8 := by decide +kernel

private def box36647_15_gram810_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram810_run8.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a963849864856463726152605250427061405132703120421092a676a5216586a46194a964))).map Grid.toRows)
private def box36647_15_gram810_run16 : Option (Grid 11) := box36647_15_gram810_run16Rows.map Grid.ofRows
private theorem box36647_15_gram810_run16_eq : (box36647_15_gram810_run8.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a963849864856463726152605250427061405132703120421092a676a5216586a46194a964)) = box36647_15_gram810_run16 := by decide +kernel

private def box36647_15_gram810_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram810_run16.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a96384986485646372615260525042706140513270))).map Grid.toRows)
private def box36647_15_gram810_run24 : Option (Grid 11) := box36647_15_gram810_run24Rows.map Grid.ofRows
private theorem box36647_15_gram810_run24_eq : (box36647_15_gram810_run16.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a96384986485646372615260525042706140513270)) = box36647_15_gram810_run24 := by decide +kernel

private def box36647_15_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram810_run24.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a963849864))).map Grid.toRows)
private def box36647_15_gram810_run32 : Option (Grid 11) := box36647_15_gram810_run32Rows.map Grid.ofRows
private theorem box36647_15_gram810_run32_eq : (box36647_15_gram810_run24.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a963849864)) = box36647_15_gram810_run32 := by decide +kernel

private def box36647_15_gram810_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram810_run32.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a170614051))).map Grid.toRows)
private def box36647_15_gram810_run40 : Option (Grid 11) := box36647_15_gram810_run40Rows.map Grid.ofRows
private theorem box36647_15_gram810_run40_eq : (box36647_15_gram810_run32.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a170614051)) = box36647_15_gram810_run40 := by decide +kernel

private def box36647_15_gram810_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram810_run40.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230))).map Grid.toRows)
private def box36647_15_gram810_run48 : Option (Grid 11) := box36647_15_gram810_run48Rows.map Grid.ofRows
private theorem box36647_15_gram810_run48_eq : (box36647_15_gram810_run40.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230)) = box36647_15_gram810_run48 := by decide +kernel

private def box36647_15_gram810_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram810_run48.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a482))).map Grid.toRows)
private def box36647_15_gram810_run56 : Option (Grid 11) := box36647_15_gram810_run56Rows.map Grid.ofRows
private theorem box36647_15_gram810_run56_eq : (box36647_15_gram810_run48.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a482)) = box36647_15_gram810_run56 := by decide +kernel

private def box36647_15_gram810_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram810_run56.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096))).map Grid.toRows)
private def box36647_15_gram810_run64 : Option (Grid 11) := box36647_15_gram810_run64Rows.map Grid.ofRows
private theorem box36647_15_gram810_run64_eq : (box36647_15_gram810_run56.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096)) = box36647_15_gram810_run64 := by decide +kernel

private def box36647_15_gram810_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram810_run64.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a1))).map Grid.toRows)
private def box36647_15_gram810_run72 : Option (Grid 11) := box36647_15_gram810_run72Rows.map Grid.ofRows
private theorem box36647_15_gram810_run72_eq : (box36647_15_gram810_run64.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a1)) = box36647_15_gram810_run72 := by decide +kernel

private def box36647_15_gram810_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram810_run72.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864))).map Grid.toRows)
private def box36647_15_gram810_run80 : Option (Grid 11) := box36647_15_gram810_run80Rows.map Grid.ofRows
private theorem box36647_15_gram810_run80_eq : (box36647_15_gram810_run72.bind (run row36647Orientation.signs 8 0x6594958498a2a982856286a18160823082a986a5a9649864)) = box36647_15_gram810_run80 := by decide +kernel

private def box36647_15_gram810_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram810_run80.bind (run row36647Orientation.signs 4 0x6594958498a2a982))).map Grid.toRows)
private def box36647_15_gram810_run88 : Option (Grid 11) := box36647_15_gram810_run88Rows.map Grid.ofRows
private theorem box36647_15_gram810_run88_eq : (box36647_15_gram810_run80.bind (run row36647Orientation.signs 4 0x6594958498a2a982)) = box36647_15_gram810_run88 := by decide +kernel

private theorem box36647_15_gram810_run : box36647_15_gram808_right.bind (run row36647Orientation.signs 92 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a963849864856463726152605250427061405132703120421092a676a5216586a46194a9649254915471547062a752a0526052405250427495a465a2654265956450626052) = box36647_15_gram810_run88 :=
  run_from_eq row36647Orientation.signs 8 84 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a963849864856463726152605250427061405132703120421092a676a5216586a46194a9649254915471547062a752a0526052405250427495a465a2654265956450626052 box36647_15_gram810_run0_eq (run_from_eq row36647Orientation.signs 8 76 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a963849864856463726152605250427061405132703120421092a676a5216586a46194a9649254915471547062a752a05260524052 box36647_15_gram810_run8_eq (run_from_eq row36647Orientation.signs 8 68 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a963849864856463726152605250427061405132703120421092a676a5216586a46194a964 box36647_15_gram810_run16_eq (run_from_eq row36647Orientation.signs 8 60 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a96384986485646372615260525042706140513270 box36647_15_gram810_run24_eq (run_from_eq row36647Orientation.signs 8 52 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a963849864 box36647_15_gram810_run32_eq (run_from_eq row36647Orientation.signs 8 44 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a170614051 box36647_15_gram810_run40_eq (run_from_eq row36647Orientation.signs 8 36 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230 box36647_15_gram810_run48_eq (run_from_eq row36647Orientation.signs 8 28 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a482 box36647_15_gram810_run56_eq (run_from_eq row36647Orientation.signs 8 20 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096 box36647_15_gram810_run64_eq (run_from_eq row36647Orientation.signs 8 12 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a1 box36647_15_gram810_run72_eq (run_from_eq row36647Orientation.signs 8 4 0x6594958498a2a982856286a18160823082a986a5a9649864 box36647_15_gram810_run80_eq (box36647_15_gram810_run88_eq)))))))))))

def box36647_15_gram810 : Tree 11 := .close 92 0x6594958498a2a982856286a18160823082a986a5a9649864865492548154a48260528542504232a131608230421085a982a940a892a68096a06586a4a384a96463549054a083a48263726052504232a15341327031608230421043a880966052504232a1706140519041a32132703160421082a963849864856463726152605250427061405132703120421092a676a5216586a46194a9649254915471547062a752a0526052405250427495a465a2654265956450626052
private theorem box36647_15_gram810_checked : box36647_15_gram810.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram808_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram810_run (by decide +kernel)

def box36647_15_gram808 : Tree 11 := .split 5 0x6194915482a686a49564 5 6 (164259653656738) box36647_15_gram809 box36647_15_gram810
private theorem box36647_15_gram808_checked : box36647_15_gram808.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram807_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram808_run box36647_15_gram808_left_eq box36647_15_gram808_right_eq box36647_15_gram809_checked box36647_15_gram810_checked

private def box36647_15_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram807_right.bind (run row36647Orientation.signs 8 0x6052504242104061615260522165619491544052a46542659564))).map Grid.toRows)
private def box36647_15_gram811_run0 : Option (Grid 11) := box36647_15_gram811_run0Rows.map Grid.ofRows
private theorem box36647_15_gram811_run0_eq : (box36647_15_gram807_right.bind (run row36647Orientation.signs 8 0x6052504242104061615260522165619491544052a46542659564)) = box36647_15_gram811_run0 := by decide +kernel

private def box36647_15_gram811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram811_run0.bind (run row36647Orientation.signs 5 0x60525042421040616152))).map Grid.toRows)
private def box36647_15_gram811_run8 : Option (Grid 11) := box36647_15_gram811_run8Rows.map Grid.ofRows
private theorem box36647_15_gram811_run8_eq : (box36647_15_gram811_run0.bind (run row36647Orientation.signs 5 0x60525042421040616152)) = box36647_15_gram811_run8 := by decide +kernel

private theorem box36647_15_gram811_run : box36647_15_gram807_right.bind (run row36647Orientation.signs 13 0x6052504242104061615260522165619491544052a46542659564) = box36647_15_gram811_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x6052504242104061615260522165619491544052a46542659564 box36647_15_gram811_run0_eq (box36647_15_gram811_run8_eq)

private def box36647_15_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram811_run8 0 0 5 6 (164259653656738) false).map Grid.toRows)
private def box36647_15_gram811_left : Option (Grid 11) := box36647_15_gram811_leftRows.map Grid.ofRows
private theorem box36647_15_gram811_left_eq : splitChild? row36647Orientation.signs box36647_15_gram811_run8 0 0 5 6 (164259653656738) false = box36647_15_gram811_left := by decide +kernel

private def box36647_15_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram811_run8 0 0 5 6 (164259653656738) true).map Grid.toRows)
private def box36647_15_gram811_right : Option (Grid 11) := box36647_15_gram811_rightRows.map Grid.ofRows
private theorem box36647_15_gram811_right_eq : splitChild? row36647Orientation.signs box36647_15_gram811_run8 0 0 5 6 (164259653656738) true = box36647_15_gram811_right := by decide +kernel

private def box36647_15_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram811_left.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a084a964986490546052504240618096a465426586a49864905464526152))).map Grid.toRows)
private def box36647_15_gram812_run0 : Option (Grid 11) := box36647_15_gram812_run0Rows.map Grid.ofRows
private theorem box36647_15_gram812_run0_eq : (box36647_15_gram811_left.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a084a964986490546052504240618096a465426586a49864905464526152)) = box36647_15_gram812_run0 := by decide +kernel

private def box36647_15_gram812_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram812_run0.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a084a96498649054605250424061))).map Grid.toRows)
private def box36647_15_gram812_run8 : Option (Grid 11) := box36647_15_gram812_run8Rows.map Grid.ofRows
private theorem box36647_15_gram812_run8_eq : (box36647_15_gram812_run0.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a084a96498649054605250424061)) = box36647_15_gram812_run8 := by decide +kernel

private def box36647_15_gram812_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram812_run8.bind (run row36647Orientation.signs 3 0x90a8a0988096))).map Grid.toRows)
private def box36647_15_gram812_run16 : Option (Grid 11) := box36647_15_gram812_run16Rows.map Grid.ofRows
private theorem box36647_15_gram812_run16_eq : (box36647_15_gram812_run8.bind (run row36647Orientation.signs 3 0x90a8a0988096)) = box36647_15_gram812_run16 := by decide +kernel

private theorem box36647_15_gram812_run : box36647_15_gram811_left.bind (run row36647Orientation.signs 19 0x90a8a0988096a065a084a964986490546052504240618096a465426586a49864905464526152) = box36647_15_gram812_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x90a8a0988096a065a084a964986490546052504240618096a465426586a49864905464526152 box36647_15_gram812_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x90a8a0988096a065a084a96498649054605250424061 box36647_15_gram812_run8_eq (box36647_15_gram812_run16_eq))

def box36647_15_gram812 : Tree 11 := .close 19 0x90a8a0988096a065a084a964986490546052504240618096a465426586a49864905464526152
private theorem box36647_15_gram812_checked : box36647_15_gram812.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram811_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram812_run (by decide +kernel)

private def box36647_15_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram811_right.bind (run row36647Orientation.signs 8 0x90a8a0988096a06586a4a084a964986490546452a05260525042904142108096a465426586a49864916490544061))).map Grid.toRows)
private def box36647_15_gram813_run0 : Option (Grid 11) := box36647_15_gram813_run0Rows.map Grid.ofRows
private theorem box36647_15_gram813_run0_eq : (box36647_15_gram811_right.bind (run row36647Orientation.signs 8 0x90a8a0988096a06586a4a084a964986490546452a05260525042904142108096a465426586a49864916490544061)) = box36647_15_gram813_run0 := by decide +kernel

private def box36647_15_gram813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram813_run0.bind (run row36647Orientation.signs 8 0x90a8a0988096a06586a4a084a964986490546452a0526052504290414210))).map Grid.toRows)
private def box36647_15_gram813_run8 : Option (Grid 11) := box36647_15_gram813_run8Rows.map Grid.ofRows
private theorem box36647_15_gram813_run8_eq : (box36647_15_gram813_run0.bind (run row36647Orientation.signs 8 0x90a8a0988096a06586a4a084a964986490546452a0526052504290414210)) = box36647_15_gram813_run8 := by decide +kernel

private def box36647_15_gram813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram813_run8.bind (run row36647Orientation.signs 7 0x90a8a0988096a06586a4a084a964))).map Grid.toRows)
private def box36647_15_gram813_run16 : Option (Grid 11) := box36647_15_gram813_run16Rows.map Grid.ofRows
private theorem box36647_15_gram813_run16_eq : (box36647_15_gram813_run8.bind (run row36647Orientation.signs 7 0x90a8a0988096a06586a4a084a964)) = box36647_15_gram813_run16 := by decide +kernel

private theorem box36647_15_gram813_run : box36647_15_gram811_right.bind (run row36647Orientation.signs 23 0x90a8a0988096a06586a4a084a964986490546452a05260525042904142108096a465426586a49864916490544061) = box36647_15_gram813_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x90a8a0988096a06586a4a084a964986490546452a05260525042904142108096a465426586a49864916490544061 box36647_15_gram813_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x90a8a0988096a06586a4a084a964986490546452a0526052504290414210 box36647_15_gram813_run8_eq (box36647_15_gram813_run16_eq))

def box36647_15_gram813 : Tree 11 := .close 23 0x90a8a0988096a06586a4a084a964986490546452a05260525042904142108096a465426586a49864916490544061
private theorem box36647_15_gram813_checked : box36647_15_gram813.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram811_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram813_run (by decide +kernel)

def box36647_15_gram811 : Tree 11 := .split 13 0x6052504242104061615260522165619491544052a46542659564 5 6 (164259653656738) box36647_15_gram812 box36647_15_gram813
private theorem box36647_15_gram811_checked : box36647_15_gram811.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram807_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram811_run box36647_15_gram811_left_eq box36647_15_gram811_right_eq box36647_15_gram812_checked box36647_15_gram813_checked

def box36647_15_gram807 : Tree 11 := .split 10 0x421061524052421043a8a4654265215440515041 4 6 (-139702372770378) box36647_15_gram808 box36647_15_gram811
private theorem box36647_15_gram807_checked : box36647_15_gram807.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram806_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram807_run box36647_15_gram807_left_eq box36647_15_gram807_right_eq box36647_15_gram808_checked box36647_15_gram811_checked

private def box36647_15_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram806_right.bind (run row36647Orientation.signs 7 0x5264645265424251426521544251))).map Grid.toRows)
private def box36647_15_gram814_run0 : Option (Grid 11) := box36647_15_gram814_run0Rows.map Grid.ofRows
private theorem box36647_15_gram814_run0_eq : (box36647_15_gram806_right.bind (run row36647Orientation.signs 7 0x5264645265424251426521544251)) = box36647_15_gram814_run0 := by decide +kernel

private theorem box36647_15_gram814_run : box36647_15_gram806_right.bind (run row36647Orientation.signs 7 0x5264645265424251426521544251) = box36647_15_gram814_run0 :=
  box36647_15_gram814_run0_eq

def box36647_15_gram814 : Tree 11 := .close 7 0x5264645265424251426521544251
private theorem box36647_15_gram814_checked : box36647_15_gram814.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram806_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram814_run (by decide +kernel)

def box36647_15_gram806 : Tree 11 := .split 2 0xa2654265 4 5 (16915968338578) box36647_15_gram807 box36647_15_gram814
private theorem box36647_15_gram806_checked : box36647_15_gram806.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram805_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram806_run box36647_15_gram806_left_eq box36647_15_gram806_right_eq box36647_15_gram807_checked box36647_15_gram814_checked

private def box36647_15_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram805_right.bind (run row36647Orientation.signs 8 0x76a5a752427621a57495a26595647652))).map Grid.toRows)
private def box36647_15_gram815_run0 : Option (Grid 11) := box36647_15_gram815_run0Rows.map Grid.ofRows
private theorem box36647_15_gram815_run0_eq : (box36647_15_gram805_right.bind (run row36647Orientation.signs 8 0x76a5a752427621a57495a26595647652)) = box36647_15_gram815_run0 := by decide +kernel

private theorem box36647_15_gram815_run : box36647_15_gram805_right.bind (run row36647Orientation.signs 8 0x76a5a752427621a57495a26595647652) = box36647_15_gram815_run0 :=
  box36647_15_gram815_run0_eq

private def box36647_15_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram815_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram815_left : Option (Grid 11) := box36647_15_gram815_leftRows.map Grid.ofRows
private theorem box36647_15_gram815_left_eq : splitChild? row36647Orientation.signs box36647_15_gram815_run0 0 0 4 5 (16915968338578) false = box36647_15_gram815_left := by decide +kernel

private def box36647_15_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram815_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram815_right : Option (Grid 11) := box36647_15_gram815_rightRows.map Grid.ofRows
private theorem box36647_15_gram815_right_eq : splitChild? row36647Orientation.signs box36647_15_gram815_run0 0 0 4 5 (16915968338578) true = box36647_15_gram815_right := by decide +kernel

private def box36647_15_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram815_left.bind (run row36647Orientation.signs 4 0x2154426540515041))).map Grid.toRows)
private def box36647_15_gram816_run0 : Option (Grid 11) := box36647_15_gram816_run0Rows.map Grid.ofRows
private theorem box36647_15_gram816_run0_eq : (box36647_15_gram815_left.bind (run row36647Orientation.signs 4 0x2154426540515041)) = box36647_15_gram816_run0 := by decide +kernel

private theorem box36647_15_gram816_run : box36647_15_gram815_left.bind (run row36647Orientation.signs 4 0x2154426540515041) = box36647_15_gram816_run0 :=
  box36647_15_gram816_run0_eq

private def box36647_15_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram816_run0 0 0 4 6 (-139702372770378) false).map Grid.toRows)
private def box36647_15_gram816_left : Option (Grid 11) := box36647_15_gram816_leftRows.map Grid.ofRows
private theorem box36647_15_gram816_left_eq : splitChild? row36647Orientation.signs box36647_15_gram816_run0 0 0 4 6 (-139702372770378) false = box36647_15_gram816_left := by decide +kernel

private def box36647_15_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram816_run0 0 0 4 6 (-139702372770378) true).map Grid.toRows)
private def box36647_15_gram816_right : Option (Grid 11) := box36647_15_gram816_rightRows.map Grid.ofRows
private theorem box36647_15_gram816_right_eq : splitChild? row36647Orientation.signs box36647_15_gram816_run0 0 0 4 6 (-139702372770378) true = box36647_15_gram816_right := by decide +kernel

private def box36647_15_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram816_left.bind (run row36647Orientation.signs 5 0x61949154715474959564))).map Grid.toRows)
private def box36647_15_gram817_run0 : Option (Grid 11) := box36647_15_gram817_run0Rows.map Grid.ofRows
private theorem box36647_15_gram817_run0_eq : (box36647_15_gram816_left.bind (run row36647Orientation.signs 5 0x61949154715474959564)) = box36647_15_gram817_run0 := by decide +kernel

private theorem box36647_15_gram817_run : box36647_15_gram816_left.bind (run row36647Orientation.signs 5 0x61949154715474959564) = box36647_15_gram817_run0 :=
  box36647_15_gram817_run0_eq

private def box36647_15_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram817_run0 0 0 5 6 (188816934543098) false).map Grid.toRows)
private def box36647_15_gram817_left : Option (Grid 11) := box36647_15_gram817_leftRows.map Grid.ofRows
private theorem box36647_15_gram817_left_eq : splitChild? row36647Orientation.signs box36647_15_gram817_run0 0 0 5 6 (188816934543098) false = box36647_15_gram817_left := by decide +kernel

private def box36647_15_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram817_run0 0 0 5 6 (188816934543098) true).map Grid.toRows)
private def box36647_15_gram817_right : Option (Grid 11) := box36647_15_gram817_rightRows.map Grid.ofRows
private theorem box36647_15_gram817_right_eq : splitChild? row36647Orientation.signs box36647_15_gram817_run0 0 0 5 6 (188816934543098) true = box36647_15_gram817_right := by decide +kernel

private def box36647_15_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram817_left.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a932a14051316063849254637243a8a321327031608096317663849864905463726052504270619041421082a676a5a17586a4a964a7526152405243a8a765a465a26542652165506261526052))).map Grid.toRows)
private def box36647_15_gram818_run0 : Option (Grid 11) := box36647_15_gram818_run0Rows.map Grid.ofRows
private theorem box36647_15_gram818_run0_eq : (box36647_15_gram817_left.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a932a14051316063849254637243a8a321327031608096317663849864905463726052504270619041421082a676a5a17586a4a964a7526152405243a8a765a465a26542652165506261526052)) = box36647_15_gram818_run0 := by decide +kernel

private def box36647_15_gram818_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram818_run0.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a932a14051316063849254637243a8a321327031608096317663849864905463726052504270619041421082a676a5a17586a4a964a7526152405243a8))).map Grid.toRows)
private def box36647_15_gram818_run8 : Option (Grid 11) := box36647_15_gram818_run8Rows.map Grid.ofRows
private theorem box36647_15_gram818_run8_eq : (box36647_15_gram818_run0.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a932a14051316063849254637243a8a321327031608096317663849864905463726052504270619041421082a676a5a17586a4a964a7526152405243a8)) = box36647_15_gram818_run8 := by decide +kernel

private def box36647_15_gram818_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram818_run8.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a932a14051316063849254637243a8a321327031608096317663849864905463726052504270619041421082a6))).map Grid.toRows)
private def box36647_15_gram818_run16 : Option (Grid 11) := box36647_15_gram818_run16Rows.map Grid.ofRows
private theorem box36647_15_gram818_run16_eq : (box36647_15_gram818_run8.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a932a14051316063849254637243a8a321327031608096317663849864905463726052504270619041421082a6)) = box36647_15_gram818_run16 := by decide +kernel

private def box36647_15_gram818_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram818_run16.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a932a14051316063849254637243a8a321327031608096317663849864))).map Grid.toRows)
private def box36647_15_gram818_run24 : Option (Grid 11) := box36647_15_gram818_run24Rows.map Grid.ofRows
private theorem box36647_15_gram818_run24_eq : (box36647_15_gram818_run16.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a932a14051316063849254637243a8a321327031608096317663849864)) = box36647_15_gram818_run24 := by decide +kernel

private def box36647_15_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram818_run24.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a932a140513160638492546372))).map Grid.toRows)
private def box36647_15_gram818_run32 : Option (Grid 11) := box36647_15_gram818_run32Rows.map Grid.ofRows
private theorem box36647_15_gram818_run32_eq : (box36647_15_gram818_run24.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a932a140513160638492546372)) = box36647_15_gram818_run32 := by decide +kernel

private def box36647_15_gram818_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram818_run32.bind (run row36647Orientation.signs 3 0x84a2a4828230))).map Grid.toRows)
private def box36647_15_gram818_run40 : Option (Grid 11) := box36647_15_gram818_run40Rows.map Grid.ofRows
private theorem box36647_15_gram818_run40_eq : (box36647_15_gram818_run32.bind (run row36647Orientation.signs 3 0x84a2a4828230)) = box36647_15_gram818_run40 := by decide +kernel

private theorem box36647_15_gram818_run : box36647_15_gram817_left.bind (run row36647Orientation.signs 43 0x84a2a4828230421082a932a14051316063849254637243a8a321327031608096317663849864905463726052504270619041421082a676a5a17586a4a964a7526152405243a8a765a465a26542652165506261526052) = box36647_15_gram818_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x84a2a4828230421082a932a14051316063849254637243a8a321327031608096317663849864905463726052504270619041421082a676a5a17586a4a964a7526152405243a8a765a465a26542652165506261526052 box36647_15_gram818_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x84a2a4828230421082a932a14051316063849254637243a8a321327031608096317663849864905463726052504270619041421082a676a5a17586a4a964a7526152405243a8 box36647_15_gram818_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x84a2a4828230421082a932a14051316063849254637243a8a321327031608096317663849864905463726052504270619041421082a6 box36647_15_gram818_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x84a2a4828230421082a932a14051316063849254637243a8a321327031608096317663849864 box36647_15_gram818_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x84a2a4828230421082a932a140513160638492546372 box36647_15_gram818_run32_eq (box36647_15_gram818_run40_eq)))))

def box36647_15_gram818 : Tree 11 := .close 43 0x84a2a4828230421082a932a14051316063849254637243a8a321327031608096317663849864905463726052504270619041421082a676a5a17586a4a964a7526152405243a8a765a465a26542652165506261526052
private theorem box36647_15_gram818_checked : box36647_15_gram818.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram817_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram818_run (by decide +kernel)

private def box36647_15_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram817_right.bind (run row36647Orientation.signs 8 0xa4828230421082a7807676a586a48764a75232a1745140517041327082a63176507676a572a5a765a4657465a2657165637276526052))).map Grid.toRows)
private def box36647_15_gram819_run0 : Option (Grid 11) := box36647_15_gram819_run0Rows.map Grid.ofRows
private theorem box36647_15_gram819_run0_eq : (box36647_15_gram817_right.bind (run row36647Orientation.signs 8 0xa4828230421082a7807676a586a48764a75232a1745140517041327082a63176507676a572a5a765a4657465a2657165637276526052)) = box36647_15_gram819_run0 := by decide +kernel

private def box36647_15_gram819_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram819_run0.bind (run row36647Orientation.signs 8 0xa4828230421082a7807676a586a48764a75232a1745140517041327082a63176507676a572a5))).map Grid.toRows)
private def box36647_15_gram819_run8 : Option (Grid 11) := box36647_15_gram819_run8Rows.map Grid.ofRows
private theorem box36647_15_gram819_run8_eq : (box36647_15_gram819_run0.bind (run row36647Orientation.signs 8 0xa4828230421082a7807676a586a48764a75232a1745140517041327082a63176507676a572a5)) = box36647_15_gram819_run8 := by decide +kernel

private def box36647_15_gram819_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram819_run8.bind (run row36647Orientation.signs 8 0xa4828230421082a7807676a586a48764a75232a17451))).map Grid.toRows)
private def box36647_15_gram819_run16 : Option (Grid 11) := box36647_15_gram819_run16Rows.map Grid.ofRows
private theorem box36647_15_gram819_run16_eq : (box36647_15_gram819_run8.bind (run row36647Orientation.signs 8 0xa4828230421082a7807676a586a48764a75232a17451)) = box36647_15_gram819_run16 := by decide +kernel

private def box36647_15_gram819_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram819_run16.bind (run row36647Orientation.signs 3 0xa48282304210))).map Grid.toRows)
private def box36647_15_gram819_run24 : Option (Grid 11) := box36647_15_gram819_run24Rows.map Grid.ofRows
private theorem box36647_15_gram819_run24_eq : (box36647_15_gram819_run16.bind (run row36647Orientation.signs 3 0xa48282304210)) = box36647_15_gram819_run24 := by decide +kernel

private theorem box36647_15_gram819_run : box36647_15_gram817_right.bind (run row36647Orientation.signs 27 0xa4828230421082a7807676a586a48764a75232a1745140517041327082a63176507676a572a5a765a4657465a2657165637276526052) = box36647_15_gram819_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0xa4828230421082a7807676a586a48764a75232a1745140517041327082a63176507676a572a5a765a4657465a2657165637276526052 box36647_15_gram819_run0_eq (run_from_eq row36647Orientation.signs 8 11 0xa4828230421082a7807676a586a48764a75232a1745140517041327082a63176507676a572a5 box36647_15_gram819_run8_eq (run_from_eq row36647Orientation.signs 8 3 0xa4828230421082a7807676a586a48764a75232a17451 box36647_15_gram819_run16_eq (box36647_15_gram819_run24_eq)))

def box36647_15_gram819 : Tree 11 := .close 27 0xa4828230421082a7807676a586a48764a75232a1745140517041327082a63176507676a572a5a765a4657465a2657165637276526052
private theorem box36647_15_gram819_checked : box36647_15_gram819.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram817_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram819_run (by decide +kernel)

def box36647_15_gram817 : Tree 11 := .split 5 0x61949154715474959564 5 6 (188816934543098) box36647_15_gram818 box36647_15_gram819
private theorem box36647_15_gram817_checked : box36647_15_gram817.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram816_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram817_run box36647_15_gram817_left_eq box36647_15_gram817_right_eq box36647_15_gram818_checked box36647_15_gram819_checked

private def box36647_15_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram816_right.bind (run row36647Orientation.signs 8 0x8230421098644052421086a461949154a46542659564))).map Grid.toRows)
private def box36647_15_gram820_run0 : Option (Grid 11) := box36647_15_gram820_run0Rows.map Grid.ofRows
private theorem box36647_15_gram820_run0_eq : (box36647_15_gram816_right.bind (run row36647Orientation.signs 8 0x8230421098644052421086a461949154a46542659564)) = box36647_15_gram820_run0 := by decide +kernel

private def box36647_15_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram820_run0.bind (run row36647Orientation.signs 3 0x823042109864))).map Grid.toRows)
private def box36647_15_gram820_run8 : Option (Grid 11) := box36647_15_gram820_run8Rows.map Grid.ofRows
private theorem box36647_15_gram820_run8_eq : (box36647_15_gram820_run0.bind (run row36647Orientation.signs 3 0x823042109864)) = box36647_15_gram820_run8 := by decide +kernel

private theorem box36647_15_gram820_run : box36647_15_gram816_right.bind (run row36647Orientation.signs 11 0x8230421098644052421086a461949154a46542659564) = box36647_15_gram820_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x8230421098644052421086a461949154a46542659564 box36647_15_gram820_run0_eq (box36647_15_gram820_run8_eq)

private def box36647_15_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram820_run8 0 0 5 6 (188816934543098) false).map Grid.toRows)
private def box36647_15_gram820_left : Option (Grid 11) := box36647_15_gram820_leftRows.map Grid.ofRows
private theorem box36647_15_gram820_left_eq : splitChild? row36647Orientation.signs box36647_15_gram820_run8 0 0 5 6 (188816934543098) false = box36647_15_gram820_left := by decide +kernel

private def box36647_15_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram820_run8 0 0 5 6 (188816934543098) true).map Grid.toRows)
private def box36647_15_gram820_right : Option (Grid 11) := box36647_15_gram820_rightRows.map Grid.ofRows
private theorem box36647_15_gram820_right_eq : splitChild? row36647Orientation.signs box36647_15_gram820_run8 0 0 5 6 (188816934543098) true = box36647_15_gram820_right := by decide +kernel

private def box36647_15_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram820_left.bind (run row36647Orientation.signs 8 0x914090a840a88096a065a08498645042421040a88096a06586a4a9649054a052605240525042a061a46542656152))).map Grid.toRows)
private def box36647_15_gram821_run0 : Option (Grid 11) := box36647_15_gram821_run0Rows.map Grid.ofRows
private theorem box36647_15_gram821_run0_eq : (box36647_15_gram820_left.bind (run row36647Orientation.signs 8 0x914090a840a88096a065a08498645042421040a88096a06586a4a9649054a052605240525042a061a46542656152)) = box36647_15_gram821_run0 := by decide +kernel

private def box36647_15_gram821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram821_run0.bind (run row36647Orientation.signs 8 0x914090a840a88096a065a08498645042421040a88096a06586a4a9649054))).map Grid.toRows)
private def box36647_15_gram821_run8 : Option (Grid 11) := box36647_15_gram821_run8Rows.map Grid.ofRows
private theorem box36647_15_gram821_run8_eq : (box36647_15_gram821_run0.bind (run row36647Orientation.signs 8 0x914090a840a88096a065a08498645042421040a88096a06586a4a9649054)) = box36647_15_gram821_run8 := by decide +kernel

private def box36647_15_gram821_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram821_run8.bind (run row36647Orientation.signs 7 0x914090a840a88096a065a0849864))).map Grid.toRows)
private def box36647_15_gram821_run16 : Option (Grid 11) := box36647_15_gram821_run16Rows.map Grid.ofRows
private theorem box36647_15_gram821_run16_eq : (box36647_15_gram821_run8.bind (run row36647Orientation.signs 7 0x914090a840a88096a065a0849864)) = box36647_15_gram821_run16 := by decide +kernel

private theorem box36647_15_gram821_run : box36647_15_gram820_left.bind (run row36647Orientation.signs 23 0x914090a840a88096a065a08498645042421040a88096a06586a4a9649054a052605240525042a061a46542656152) = box36647_15_gram821_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x914090a840a88096a065a08498645042421040a88096a06586a4a9649054a052605240525042a061a46542656152 box36647_15_gram821_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x914090a840a88096a065a08498645042421040a88096a06586a4a9649054 box36647_15_gram821_run8_eq (box36647_15_gram821_run16_eq))

def box36647_15_gram821 : Tree 11 := .close 23 0x914090a840a88096a065a08498645042421040a88096a06586a4a9649054a052605240525042a061a46542656152
private theorem box36647_15_gram821_checked : box36647_15_gram821.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram820_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram821_run (by decide +kernel)

private def box36647_15_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram820_right.bind (run row36647Orientation.signs 8 0xa4828230421040a882a7a076807686a4a7527652a05260528742504232a17041327082a982a692763176217672a57695a275a1756175a075a965a765a4657465a2654265716570659564637276526052))).map Grid.toRows)
private def box36647_15_gram822_run0 : Option (Grid 11) := box36647_15_gram822_run0Rows.map Grid.ofRows
private theorem box36647_15_gram822_run0_eq : (box36647_15_gram820_right.bind (run row36647Orientation.signs 8 0xa4828230421040a882a7a076807686a4a7527652a05260528742504232a17041327082a982a692763176217672a57695a275a1756175a075a965a765a4657465a2654265716570659564637276526052)) = box36647_15_gram822_run0 := by decide +kernel

private def box36647_15_gram822_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram822_run0.bind (run row36647Orientation.signs 8 0xa4828230421040a882a7a076807686a4a7527652a05260528742504232a17041327082a982a692763176217672a57695a275a1756175a075a965a765a4657465))).map Grid.toRows)
private def box36647_15_gram822_run8 : Option (Grid 11) := box36647_15_gram822_run8Rows.map Grid.ofRows
private theorem box36647_15_gram822_run8_eq : (box36647_15_gram822_run0.bind (run row36647Orientation.signs 8 0xa4828230421040a882a7a076807686a4a7527652a05260528742504232a17041327082a982a692763176217672a57695a275a1756175a075a965a765a4657465)) = box36647_15_gram822_run8 := by decide +kernel

private def box36647_15_gram822_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram822_run8.bind (run row36647Orientation.signs 8 0xa4828230421040a882a7a076807686a4a7527652a05260528742504232a17041327082a982a692763176217672a57695))).map Grid.toRows)
private def box36647_15_gram822_run16 : Option (Grid 11) := box36647_15_gram822_run16Rows.map Grid.ofRows
private theorem box36647_15_gram822_run16_eq : (box36647_15_gram822_run8.bind (run row36647Orientation.signs 8 0xa4828230421040a882a7a076807686a4a7527652a05260528742504232a17041327082a982a692763176217672a57695)) = box36647_15_gram822_run16 := by decide +kernel

private def box36647_15_gram822_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram822_run16.bind (run row36647Orientation.signs 8 0xa4828230421040a882a7a076807686a4a7527652a05260528742504232a17041))).map Grid.toRows)
private def box36647_15_gram822_run24 : Option (Grid 11) := box36647_15_gram822_run24Rows.map Grid.ofRows
private theorem box36647_15_gram822_run24_eq : (box36647_15_gram822_run16.bind (run row36647Orientation.signs 8 0xa4828230421040a882a7a076807686a4a7527652a05260528742504232a17041)) = box36647_15_gram822_run24 := by decide +kernel

private def box36647_15_gram822_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram822_run24.bind (run row36647Orientation.signs 8 0xa4828230421040a882a7a076807686a4))).map Grid.toRows)
private def box36647_15_gram822_run32 : Option (Grid 11) := box36647_15_gram822_run32Rows.map Grid.ofRows
private theorem box36647_15_gram822_run32_eq : (box36647_15_gram822_run24.bind (run row36647Orientation.signs 8 0xa4828230421040a882a7a076807686a4)) = box36647_15_gram822_run32 := by decide +kernel

private theorem box36647_15_gram822_run : box36647_15_gram820_right.bind (run row36647Orientation.signs 40 0xa4828230421040a882a7a076807686a4a7527652a05260528742504232a17041327082a982a692763176217672a57695a275a1756175a075a965a765a4657465a2654265716570659564637276526052) = box36647_15_gram822_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0xa4828230421040a882a7a076807686a4a7527652a05260528742504232a17041327082a982a692763176217672a57695a275a1756175a075a965a765a4657465a2654265716570659564637276526052 box36647_15_gram822_run0_eq (run_from_eq row36647Orientation.signs 8 24 0xa4828230421040a882a7a076807686a4a7527652a05260528742504232a17041327082a982a692763176217672a57695a275a1756175a075a965a765a4657465 box36647_15_gram822_run8_eq (run_from_eq row36647Orientation.signs 8 16 0xa4828230421040a882a7a076807686a4a7527652a05260528742504232a17041327082a982a692763176217672a57695 box36647_15_gram822_run16_eq (run_from_eq row36647Orientation.signs 8 8 0xa4828230421040a882a7a076807686a4a7527652a05260528742504232a17041 box36647_15_gram822_run24_eq (box36647_15_gram822_run32_eq))))

def box36647_15_gram822 : Tree 11 := .close 40 0xa4828230421040a882a7a076807686a4a7527652a05260528742504232a17041327082a982a692763176217672a57695a275a1756175a075a965a765a4657465a2654265716570659564637276526052
private theorem box36647_15_gram822_checked : box36647_15_gram822.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram820_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram822_run (by decide +kernel)

def box36647_15_gram820 : Tree 11 := .split 11 0x8230421098644052421086a461949154a46542659564 5 6 (188816934543098) box36647_15_gram821 box36647_15_gram822
private theorem box36647_15_gram820_checked : box36647_15_gram820.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram816_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram820_run box36647_15_gram820_left_eq box36647_15_gram820_right_eq box36647_15_gram821_checked box36647_15_gram822_checked

def box36647_15_gram816 : Tree 11 := .split 4 0x2154426540515041 4 6 (-139702372770378) box36647_15_gram817 box36647_15_gram820
private theorem box36647_15_gram816_checked : box36647_15_gram816.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram815_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram816_run box36647_15_gram816_left_eq box36647_15_gram816_right_eq box36647_15_gram817_checked box36647_15_gram820_checked

private def box36647_15_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram815_right.bind (run row36647Orientation.signs 8 0x42962176925461524051217671656152425121766194915471545062615260527465426595645062a05260525041))).map Grid.toRows)
private def box36647_15_gram823_run0 : Option (Grid 11) := box36647_15_gram823_run0Rows.map Grid.ofRows
private theorem box36647_15_gram823_run0_eq : (box36647_15_gram815_right.bind (run row36647Orientation.signs 8 0x42962176925461524051217671656152425121766194915471545062615260527465426595645062a05260525041)) = box36647_15_gram823_run0 := by decide +kernel

private def box36647_15_gram823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram823_run0.bind (run row36647Orientation.signs 8 0x429621769254615240512176716561524251217661949154715450626152))).map Grid.toRows)
private def box36647_15_gram823_run8 : Option (Grid 11) := box36647_15_gram823_run8Rows.map Grid.ofRows
private theorem box36647_15_gram823_run8_eq : (box36647_15_gram823_run0.bind (run row36647Orientation.signs 8 0x429621769254615240512176716561524251217661949154715450626152)) = box36647_15_gram823_run8 := by decide +kernel

private def box36647_15_gram823_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram823_run8.bind (run row36647Orientation.signs 7 0x4296217692546152405121767165))).map Grid.toRows)
private def box36647_15_gram823_run16 : Option (Grid 11) := box36647_15_gram823_run16Rows.map Grid.ofRows
private theorem box36647_15_gram823_run16_eq : (box36647_15_gram823_run8.bind (run row36647Orientation.signs 7 0x4296217692546152405121767165)) = box36647_15_gram823_run16 := by decide +kernel

private theorem box36647_15_gram823_run : box36647_15_gram815_right.bind (run row36647Orientation.signs 23 0x42962176925461524051217671656152425121766194915471545062615260527465426595645062a05260525041) = box36647_15_gram823_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x42962176925461524051217671656152425121766194915471545062615260527465426595645062a05260525041 box36647_15_gram823_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x429621769254615240512176716561524251217661949154715450626152 box36647_15_gram823_run8_eq (box36647_15_gram823_run16_eq))

private def box36647_15_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram823_run16 0 0 5 6 (188816934543098) false).map Grid.toRows)
private def box36647_15_gram823_left : Option (Grid 11) := box36647_15_gram823_leftRows.map Grid.ofRows
private theorem box36647_15_gram823_left_eq : splitChild? row36647Orientation.signs box36647_15_gram823_run16 0 0 5 6 (188816934543098) false = box36647_15_gram823_left := by decide +kernel

private def box36647_15_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram823_run16 0 0 5 6 (188816934543098) true).map Grid.toRows)
private def box36647_15_gram823_right : Option (Grid 11) := box36647_15_gram823_rightRows.map Grid.ofRows
private theorem box36647_15_gram823_right_eq : splitChild? row36647Orientation.signs box36647_15_gram823_run16 0 0 5 6 (188816934543098) true = box36647_15_gram823_right := by decide +kernel

private def box36647_15_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram823_left.bind (run row36647Orientation.signs 8 0xa098809590859854a961a0619041a0215021402185a94296986492649164925491542154a962956264526152854282964296a175716586a4a9649864926492542154a752a45264526152a765a465a2654265216595646452))).map Grid.toRows)
private def box36647_15_gram824_run0 : Option (Grid 11) := box36647_15_gram824_run0Rows.map Grid.ofRows
private theorem box36647_15_gram824_run0_eq : (box36647_15_gram823_left.bind (run row36647Orientation.signs 8 0xa098809590859854a961a0619041a0215021402185a94296986492649164925491542154a962956264526152854282964296a175716586a4a9649864926492542154a752a45264526152a765a465a2654265216595646452)) = box36647_15_gram824_run0 := by decide +kernel

private def box36647_15_gram824_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram824_run0.bind (run row36647Orientation.signs 8 0xa098809590859854a961a0619041a0215021402185a94296986492649164925491542154a962956264526152854282964296a175716586a4a9649864926492542154a752a4526452))).map Grid.toRows)
private def box36647_15_gram824_run8 : Option (Grid 11) := box36647_15_gram824_run8Rows.map Grid.ofRows
private theorem box36647_15_gram824_run8_eq : (box36647_15_gram824_run0.bind (run row36647Orientation.signs 8 0xa098809590859854a961a0619041a0215021402185a94296986492649164925491542154a962956264526152854282964296a175716586a4a9649864926492542154a752a4526452)) = box36647_15_gram824_run8 := by decide +kernel

private def box36647_15_gram824_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram824_run8.bind (run row36647Orientation.signs 8 0xa098809590859854a961a0619041a0215021402185a94296986492649164925491542154a962956264526152854282964296a175716586a4))).map Grid.toRows)
private def box36647_15_gram824_run16 : Option (Grid 11) := box36647_15_gram824_run16Rows.map Grid.ofRows
private theorem box36647_15_gram824_run16_eq : (box36647_15_gram824_run8.bind (run row36647Orientation.signs 8 0xa098809590859854a961a0619041a0215021402185a94296986492649164925491542154a962956264526152854282964296a175716586a4)) = box36647_15_gram824_run16 := by decide +kernel

private def box36647_15_gram824_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram824_run16.bind (run row36647Orientation.signs 8 0xa098809590859854a961a0619041a0215021402185a94296986492649164925491542154a9629562))).map Grid.toRows)
private def box36647_15_gram824_run24 : Option (Grid 11) := box36647_15_gram824_run24Rows.map Grid.ofRows
private theorem box36647_15_gram824_run24_eq : (box36647_15_gram824_run16.bind (run row36647Orientation.signs 8 0xa098809590859854a961a0619041a0215021402185a94296986492649164925491542154a9629562)) = box36647_15_gram824_run24 := by decide +kernel

private def box36647_15_gram824_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram824_run24.bind (run row36647Orientation.signs 8 0xa098809590859854a961a0619041a0215021402185a94296))).map Grid.toRows)
private def box36647_15_gram824_run32 : Option (Grid 11) := box36647_15_gram824_run32Rows.map Grid.ofRows
private theorem box36647_15_gram824_run32_eq : (box36647_15_gram824_run24.bind (run row36647Orientation.signs 8 0xa098809590859854a961a0619041a0215021402185a94296)) = box36647_15_gram824_run32 := by decide +kernel

private def box36647_15_gram824_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram824_run32.bind (run row36647Orientation.signs 4 0xa098809590859854))).map Grid.toRows)
private def box36647_15_gram824_run40 : Option (Grid 11) := box36647_15_gram824_run40Rows.map Grid.ofRows
private theorem box36647_15_gram824_run40_eq : (box36647_15_gram824_run32.bind (run row36647Orientation.signs 4 0xa098809590859854)) = box36647_15_gram824_run40 := by decide +kernel

private theorem box36647_15_gram824_run : box36647_15_gram823_left.bind (run row36647Orientation.signs 44 0xa098809590859854a961a0619041a0215021402185a94296986492649164925491542154a962956264526152854282964296a175716586a4a9649864926492542154a752a45264526152a765a465a2654265216595646452) = box36647_15_gram824_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0xa098809590859854a961a0619041a0215021402185a94296986492649164925491542154a962956264526152854282964296a175716586a4a9649864926492542154a752a45264526152a765a465a2654265216595646452 box36647_15_gram824_run0_eq (run_from_eq row36647Orientation.signs 8 28 0xa098809590859854a961a0619041a0215021402185a94296986492649164925491542154a962956264526152854282964296a175716586a4a9649864926492542154a752a4526452 box36647_15_gram824_run8_eq (run_from_eq row36647Orientation.signs 8 20 0xa098809590859854a961a0619041a0215021402185a94296986492649164925491542154a962956264526152854282964296a175716586a4 box36647_15_gram824_run16_eq (run_from_eq row36647Orientation.signs 8 12 0xa098809590859854a961a0619041a0215021402185a94296986492649164925491542154a9629562 box36647_15_gram824_run24_eq (run_from_eq row36647Orientation.signs 8 4 0xa098809590859854a961a0619041a0215021402185a94296 box36647_15_gram824_run32_eq (box36647_15_gram824_run40_eq)))))

def box36647_15_gram824 : Tree 11 := .close 44 0xa098809590859854a961a0619041a0215021402185a94296986492649164925491542154a962956264526152854282964296a175716586a4a9649864926492542154a752a45264526152a765a465a2654265216595646452
private theorem box36647_15_gram824_checked : box36647_15_gram824.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram823_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram824_run (by decide +kernel)

private def box36647_15_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram823_right.bind (run row36647Orientation.signs 8 0xa482823082a742969276807676a5a46586a492546072a7527652a4526452874232a17041327082303197429695769276217676a582a572a57495a275a175a765a4657465a265716561949564925491549372956261527041))).map Grid.toRows)
private def box36647_15_gram825_run0 : Option (Grid 11) := box36647_15_gram825_run0Rows.map Grid.ofRows
private theorem box36647_15_gram825_run0_eq : (box36647_15_gram823_right.bind (run row36647Orientation.signs 8 0xa482823082a742969276807676a5a46586a492546072a7527652a4526452874232a17041327082303197429695769276217676a582a572a57495a275a175a765a4657465a265716561949564925491549372956261527041)) = box36647_15_gram825_run0 := by decide +kernel

private def box36647_15_gram825_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram825_run0.bind (run row36647Orientation.signs 8 0xa482823082a742969276807676a5a46586a492546072a7527652a4526452874232a17041327082303197429695769276217676a582a572a57495a275a175a765a4657465a2657165))).map Grid.toRows)
private def box36647_15_gram825_run8 : Option (Grid 11) := box36647_15_gram825_run8Rows.map Grid.ofRows
private theorem box36647_15_gram825_run8_eq : (box36647_15_gram825_run0.bind (run row36647Orientation.signs 8 0xa482823082a742969276807676a5a46586a492546072a7527652a4526452874232a17041327082303197429695769276217676a582a572a57495a275a175a765a4657465a2657165)) = box36647_15_gram825_run8 := by decide +kernel

private def box36647_15_gram825_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram825_run8.bind (run row36647Orientation.signs 8 0xa482823082a742969276807676a5a46586a492546072a7527652a4526452874232a17041327082303197429695769276217676a582a572a5))).map Grid.toRows)
private def box36647_15_gram825_run16 : Option (Grid 11) := box36647_15_gram825_run16Rows.map Grid.ofRows
private theorem box36647_15_gram825_run16_eq : (box36647_15_gram825_run8.bind (run row36647Orientation.signs 8 0xa482823082a742969276807676a5a46586a492546072a7527652a4526452874232a17041327082303197429695769276217676a582a572a5)) = box36647_15_gram825_run16 := by decide +kernel

private def box36647_15_gram825_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram825_run16.bind (run row36647Orientation.signs 8 0xa482823082a742969276807676a5a46586a492546072a7527652a4526452874232a1704132708230))).map Grid.toRows)
private def box36647_15_gram825_run24 : Option (Grid 11) := box36647_15_gram825_run24Rows.map Grid.ofRows
private theorem box36647_15_gram825_run24_eq : (box36647_15_gram825_run16.bind (run row36647Orientation.signs 8 0xa482823082a742969276807676a5a46586a492546072a7527652a4526452874232a1704132708230)) = box36647_15_gram825_run24 := by decide +kernel

private def box36647_15_gram825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram825_run24.bind (run row36647Orientation.signs 8 0xa482823082a742969276807676a5a46586a492546072a752))).map Grid.toRows)
private def box36647_15_gram825_run32 : Option (Grid 11) := box36647_15_gram825_run32Rows.map Grid.ofRows
private theorem box36647_15_gram825_run32_eq : (box36647_15_gram825_run24.bind (run row36647Orientation.signs 8 0xa482823082a742969276807676a5a46586a492546072a752)) = box36647_15_gram825_run32 := by decide +kernel

private def box36647_15_gram825_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram825_run32.bind (run row36647Orientation.signs 4 0xa482823082a74296))).map Grid.toRows)
private def box36647_15_gram825_run40 : Option (Grid 11) := box36647_15_gram825_run40Rows.map Grid.ofRows
private theorem box36647_15_gram825_run40_eq : (box36647_15_gram825_run32.bind (run row36647Orientation.signs 4 0xa482823082a74296)) = box36647_15_gram825_run40 := by decide +kernel

private theorem box36647_15_gram825_run : box36647_15_gram823_right.bind (run row36647Orientation.signs 44 0xa482823082a742969276807676a5a46586a492546072a7527652a4526452874232a17041327082303197429695769276217676a582a572a57495a275a175a765a4657465a265716561949564925491549372956261527041) = box36647_15_gram825_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0xa482823082a742969276807676a5a46586a492546072a7527652a4526452874232a17041327082303197429695769276217676a582a572a57495a275a175a765a4657465a265716561949564925491549372956261527041 box36647_15_gram825_run0_eq (run_from_eq row36647Orientation.signs 8 28 0xa482823082a742969276807676a5a46586a492546072a7527652a4526452874232a17041327082303197429695769276217676a582a572a57495a275a175a765a4657465a2657165 box36647_15_gram825_run8_eq (run_from_eq row36647Orientation.signs 8 20 0xa482823082a742969276807676a5a46586a492546072a7527652a4526452874232a17041327082303197429695769276217676a582a572a5 box36647_15_gram825_run16_eq (run_from_eq row36647Orientation.signs 8 12 0xa482823082a742969276807676a5a46586a492546072a7527652a4526452874232a1704132708230 box36647_15_gram825_run24_eq (run_from_eq row36647Orientation.signs 8 4 0xa482823082a742969276807676a5a46586a492546072a752 box36647_15_gram825_run32_eq (box36647_15_gram825_run40_eq)))))

def box36647_15_gram825 : Tree 11 := .close 44 0xa482823082a742969276807676a5a46586a492546072a7527652a4526452874232a17041327082303197429695769276217676a582a572a57495a275a175a765a4657465a265716561949564925491549372956261527041
private theorem box36647_15_gram825_checked : box36647_15_gram825.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram823_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram825_run (by decide +kernel)

def box36647_15_gram823 : Tree 11 := .split 23 0x42962176925461524051217671656152425121766194915471545062615260527465426595645062a05260525041 5 6 (188816934543098) box36647_15_gram824 box36647_15_gram825
private theorem box36647_15_gram823_checked : box36647_15_gram823.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram815_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram823_run box36647_15_gram823_left_eq box36647_15_gram823_right_eq box36647_15_gram824_checked box36647_15_gram825_checked

def box36647_15_gram815 : Tree 11 := .split 8 0x76a5a752427621a57495a26595647652 4 5 (16915968338578) box36647_15_gram816 box36647_15_gram823
private theorem box36647_15_gram815_checked : box36647_15_gram815.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram805_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram815_run box36647_15_gram815_left_eq box36647_15_gram815_right_eq box36647_15_gram816_checked box36647_15_gram823_checked

def box36647_15_gram805 : Tree 11 := .split 0 0x0 5 6 (176538294099918) box36647_15_gram806 box36647_15_gram815
private theorem box36647_15_gram805_checked : box36647_15_gram805.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram804_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram805_run box36647_15_gram805_left_eq box36647_15_gram805_right_eq box36647_15_gram806_checked box36647_15_gram815_checked

private def box36647_15_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram804_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_15_gram826_run0 : Option (Grid 11) := box36647_15_gram826_run0Rows.map Grid.ofRows
private theorem box36647_15_gram826_run0_eq : (box36647_15_gram804_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_15_gram826_run0 := by decide +kernel

private theorem box36647_15_gram826_run : box36647_15_gram804_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_15_gram826_run0 :=
  box36647_15_gram826_run0_eq

private def box36647_15_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram826_run0 0 0 5 6 (176538294099918) false).map Grid.toRows)
private def box36647_15_gram826_left : Option (Grid 11) := box36647_15_gram826_leftRows.map Grid.ofRows
private theorem box36647_15_gram826_left_eq : splitChild? row36647Orientation.signs box36647_15_gram826_run0 0 0 5 6 (176538294099918) false = box36647_15_gram826_left := by decide +kernel

private def box36647_15_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram826_run0 0 0 5 6 (176538294099918) true).map Grid.toRows)
private def box36647_15_gram826_right : Option (Grid 11) := box36647_15_gram826_rightRows.map Grid.ofRows
private theorem box36647_15_gram826_right_eq : splitChild? row36647Orientation.signs box36647_15_gram826_run0 0 0 5 6 (176538294099918) true = box36647_15_gram826_right := by decide +kernel

private def box36647_15_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram826_left.bind (run row36647Orientation.signs 4 0x2154506260524265))).map Grid.toRows)
private def box36647_15_gram827_run0 : Option (Grid 11) := box36647_15_gram827_run0Rows.map Grid.ofRows
private theorem box36647_15_gram827_run0_eq : (box36647_15_gram826_left.bind (run row36647Orientation.signs 4 0x2154506260524265)) = box36647_15_gram827_run0 := by decide +kernel

private theorem box36647_15_gram827_run : box36647_15_gram826_left.bind (run row36647Orientation.signs 4 0x2154506260524265) = box36647_15_gram827_run0 :=
  box36647_15_gram827_run0_eq

private def box36647_15_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram827_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram827_left : Option (Grid 11) := box36647_15_gram827_leftRows.map Grid.ofRows
private theorem box36647_15_gram827_left_eq : splitChild? row36647Orientation.signs box36647_15_gram827_run0 0 0 4 5 (16915968338578) false = box36647_15_gram827_left := by decide +kernel

private def box36647_15_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram827_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram827_right : Option (Grid 11) := box36647_15_gram827_rightRows.map Grid.ofRows
private theorem box36647_15_gram827_right_eq : splitChild? row36647Orientation.signs box36647_15_gram827_run0 0 0 4 5 (16915968338578) true = box36647_15_gram827_right := by decide +kernel

private def box36647_15_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram827_left.bind (run row36647Orientation.signs 8 0x10655064605454626152605265425042421042654052425140515041))).map Grid.toRows)
private def box36647_15_gram828_run0 : Option (Grid 11) := box36647_15_gram828_run0Rows.map Grid.ofRows
private theorem box36647_15_gram828_run0_eq : (box36647_15_gram827_left.bind (run row36647Orientation.signs 8 0x10655064605454626152605265425042421042654052425140515041)) = box36647_15_gram828_run0 := by decide +kernel

private def box36647_15_gram828_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram828_run0.bind (run row36647Orientation.signs 6 0x106550646054546261526052))).map Grid.toRows)
private def box36647_15_gram828_run8 : Option (Grid 11) := box36647_15_gram828_run8Rows.map Grid.ofRows
private theorem box36647_15_gram828_run8_eq : (box36647_15_gram828_run0.bind (run row36647Orientation.signs 6 0x106550646054546261526052)) = box36647_15_gram828_run8 := by decide +kernel

private theorem box36647_15_gram828_run : box36647_15_gram827_left.bind (run row36647Orientation.signs 14 0x10655064605454626152605265425042421042654052425140515041) = box36647_15_gram828_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x10655064605454626152605265425042421042654052425140515041 box36647_15_gram828_run0_eq (box36647_15_gram828_run8_eq)

def box36647_15_gram828 : Tree 11 := .close 14 0x10655064605454626152605265425042421042654052425140515041
private theorem box36647_15_gram828_checked : box36647_15_gram828.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram827_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram828_run (by decide +kernel)

private def box36647_15_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram827_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_15_gram829_run0 : Option (Grid 11) := box36647_15_gram829_run0Rows.map Grid.ofRows
private theorem box36647_15_gram829_run0_eq : (box36647_15_gram827_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_15_gram829_run0 := by decide +kernel

private theorem box36647_15_gram829_run : box36647_15_gram827_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_15_gram829_run0 :=
  box36647_15_gram829_run0_eq

def box36647_15_gram829 : Tree 11 := .close 2 0x65424251
private theorem box36647_15_gram829_checked : box36647_15_gram829.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram827_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram829_run (by decide +kernel)

def box36647_15_gram827 : Tree 11 := .split 4 0x2154506260524265 4 5 (16915968338578) box36647_15_gram828 box36647_15_gram829
private theorem box36647_15_gram827_checked : box36647_15_gram827.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram826_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram827_run box36647_15_gram827_left_eq box36647_15_gram827_right_eq box36647_15_gram828_checked box36647_15_gram829_checked

private def box36647_15_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram826_right.bind (run row36647Orientation.signs 2 0x21544265))).map Grid.toRows)
private def box36647_15_gram830_run0 : Option (Grid 11) := box36647_15_gram830_run0Rows.map Grid.ofRows
private theorem box36647_15_gram830_run0_eq : (box36647_15_gram826_right.bind (run row36647Orientation.signs 2 0x21544265)) = box36647_15_gram830_run0 := by decide +kernel

private theorem box36647_15_gram830_run : box36647_15_gram826_right.bind (run row36647Orientation.signs 2 0x21544265) = box36647_15_gram830_run0 :=
  box36647_15_gram830_run0_eq

private def box36647_15_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram830_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram830_left : Option (Grid 11) := box36647_15_gram830_leftRows.map Grid.ofRows
private theorem box36647_15_gram830_left_eq : splitChild? row36647Orientation.signs box36647_15_gram830_run0 0 0 4 5 (16915968338578) false = box36647_15_gram830_left := by decide +kernel

private def box36647_15_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram830_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram830_right : Option (Grid 11) := box36647_15_gram830_rightRows.map Grid.ofRows
private theorem box36647_15_gram830_right_eq : splitChild? row36647Orientation.signs box36647_15_gram830_run0 0 0 4 5 (16915968338578) true = box36647_15_gram830_right := by decide +kernel

private def box36647_15_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram830_left.bind (run row36647Orientation.signs 8 0x526464526542421042656452654240514210405250424210426521544052425140515041))).map Grid.toRows)
private def box36647_15_gram831_run0 : Option (Grid 11) := box36647_15_gram831_run0Rows.map Grid.ofRows
private theorem box36647_15_gram831_run0_eq : (box36647_15_gram830_left.bind (run row36647Orientation.signs 8 0x526464526542421042656452654240514210405250424210426521544052425140515041)) = box36647_15_gram831_run0 := by decide +kernel

private def box36647_15_gram831_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram831_run0.bind (run row36647Orientation.signs 8 0x5264645265424210426564526542405142104052))).map Grid.toRows)
private def box36647_15_gram831_run8 : Option (Grid 11) := box36647_15_gram831_run8Rows.map Grid.ofRows
private theorem box36647_15_gram831_run8_eq : (box36647_15_gram831_run0.bind (run row36647Orientation.signs 8 0x5264645265424210426564526542405142104052)) = box36647_15_gram831_run8 := by decide +kernel

private def box36647_15_gram831_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram831_run8.bind (run row36647Orientation.signs 2 0x52646452))).map Grid.toRows)
private def box36647_15_gram831_run16 : Option (Grid 11) := box36647_15_gram831_run16Rows.map Grid.ofRows
private theorem box36647_15_gram831_run16_eq : (box36647_15_gram831_run8.bind (run row36647Orientation.signs 2 0x52646452)) = box36647_15_gram831_run16 := by decide +kernel

private theorem box36647_15_gram831_run : box36647_15_gram830_left.bind (run row36647Orientation.signs 18 0x526464526542421042656452654240514210405250424210426521544052425140515041) = box36647_15_gram831_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x526464526542421042656452654240514210405250424210426521544052425140515041 box36647_15_gram831_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x5264645265424210426564526542405142104052 box36647_15_gram831_run8_eq (box36647_15_gram831_run16_eq))

def box36647_15_gram831 : Tree 11 := .close 18 0x526464526542421042656452654240514210405250424210426521544052425140515041
private theorem box36647_15_gram831_checked : box36647_15_gram831.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram830_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram831_run (by decide +kernel)

private def box36647_15_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram830_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_15_gram832_run0 : Option (Grid 11) := box36647_15_gram832_run0Rows.map Grid.ofRows
private theorem box36647_15_gram832_run0_eq : (box36647_15_gram830_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_15_gram832_run0 := by decide +kernel

private theorem box36647_15_gram832_run : box36647_15_gram830_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_15_gram832_run0 :=
  box36647_15_gram832_run0_eq

def box36647_15_gram832 : Tree 11 := .close 2 0x65424251
private theorem box36647_15_gram832_checked : box36647_15_gram832.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram830_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram832_run (by decide +kernel)

def box36647_15_gram830 : Tree 11 := .split 2 0x21544265 4 5 (16915968338578) box36647_15_gram831 box36647_15_gram832
private theorem box36647_15_gram830_checked : box36647_15_gram830.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram826_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram830_run box36647_15_gram830_left_eq box36647_15_gram830_right_eq box36647_15_gram831_checked box36647_15_gram832_checked

def box36647_15_gram826 : Tree 11 := .split 1 0x4296 5 6 (176538294099918) box36647_15_gram827 box36647_15_gram830
private theorem box36647_15_gram826_checked : box36647_15_gram826.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram804_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram826_run box36647_15_gram826_left_eq box36647_15_gram826_right_eq box36647_15_gram827_checked box36647_15_gram830_checked

def box36647_15_gram804 : Tree 11 := .split 0 0x0 4 6 (-127423732327198) box36647_15_gram805 box36647_15_gram826
private theorem box36647_15_gram804_checked : box36647_15_gram804.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram803_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram804_run box36647_15_gram804_left_eq box36647_15_gram804_right_eq box36647_15_gram805_checked box36647_15_gram826_checked

private theorem box36647_15_gram833_run : box36647_15_gram803_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram803_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram803_right

private def box36647_15_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram803_right 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram833_left : Option (Grid 11) := box36647_15_gram833_leftRows.map Grid.ofRows
private theorem box36647_15_gram833_left_eq : splitChild? row36647Orientation.signs box36647_15_gram803_right 0 0 4 6 (-127423732327198) false = box36647_15_gram833_left := by decide +kernel

private def box36647_15_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram803_right 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram833_right : Option (Grid 11) := box36647_15_gram833_rightRows.map Grid.ofRows
private theorem box36647_15_gram833_right_eq : splitChild? row36647Orientation.signs box36647_15_gram803_right 0 0 4 6 (-127423732327198) true = box36647_15_gram833_right := by decide +kernel

private theorem box36647_15_gram834_run : box36647_15_gram833_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram833_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram833_left

private def box36647_15_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram833_left 0 0 5 6 (176538294099918) false).map Grid.toRows)
private def box36647_15_gram834_left : Option (Grid 11) := box36647_15_gram834_leftRows.map Grid.ofRows
private theorem box36647_15_gram834_left_eq : splitChild? row36647Orientation.signs box36647_15_gram833_left 0 0 5 6 (176538294099918) false = box36647_15_gram834_left := by decide +kernel

private def box36647_15_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram833_left 0 0 5 6 (176538294099918) true).map Grid.toRows)
private def box36647_15_gram834_right : Option (Grid 11) := box36647_15_gram834_rightRows.map Grid.ofRows
private theorem box36647_15_gram834_right_eq : splitChild? row36647Orientation.signs box36647_15_gram833_left 0 0 5 6 (176538294099918) true = box36647_15_gram834_right := by decide +kernel

private def box36647_15_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram834_left.bind (run row36647Orientation.signs 5 0x426542a621a5a465a265))).map Grid.toRows)
private def box36647_15_gram835_run0 : Option (Grid 11) := box36647_15_gram835_run0Rows.map Grid.ofRows
private theorem box36647_15_gram835_run0_eq : (box36647_15_gram834_left.bind (run row36647Orientation.signs 5 0x426542a621a5a465a265)) = box36647_15_gram835_run0 := by decide +kernel

private theorem box36647_15_gram835_run : box36647_15_gram834_left.bind (run row36647Orientation.signs 5 0x426542a621a5a465a265) = box36647_15_gram835_run0 :=
  box36647_15_gram835_run0_eq

private def box36647_15_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram835_run0 0 0 4 5 (41473249224938) false).map Grid.toRows)
private def box36647_15_gram835_left : Option (Grid 11) := box36647_15_gram835_leftRows.map Grid.ofRows
private theorem box36647_15_gram835_left_eq : splitChild? row36647Orientation.signs box36647_15_gram835_run0 0 0 4 5 (41473249224938) false = box36647_15_gram835_left := by decide +kernel

private def box36647_15_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram835_run0 0 0 4 5 (41473249224938) true).map Grid.toRows)
private def box36647_15_gram835_right : Option (Grid 11) := box36647_15_gram835_rightRows.map Grid.ofRows
private theorem box36647_15_gram835_right_eq : splitChild? row36647Orientation.signs box36647_15_gram835_run0 0 0 4 5 (41473249224938) true = box36647_15_gram835_right := by decide +kernel

private def box36647_15_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram835_left.bind (run row36647Orientation.signs 3 0x526464524251))).map Grid.toRows)
private def box36647_15_gram836_run0 : Option (Grid 11) := box36647_15_gram836_run0Rows.map Grid.ofRows
private theorem box36647_15_gram836_run0_eq : (box36647_15_gram835_left.bind (run row36647Orientation.signs 3 0x526464524251)) = box36647_15_gram836_run0 := by decide +kernel

private theorem box36647_15_gram836_run : box36647_15_gram835_left.bind (run row36647Orientation.signs 3 0x526464524251) = box36647_15_gram836_run0 :=
  box36647_15_gram836_run0_eq

def box36647_15_gram836 : Tree 11 := .close 3 0x526464524251
private theorem box36647_15_gram836_checked : box36647_15_gram836.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram835_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram836_run (by decide +kernel)

private def box36647_15_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram835_right.bind (run row36647Orientation.signs 3 0x526465424251))).map Grid.toRows)
private def box36647_15_gram837_run0 : Option (Grid 11) := box36647_15_gram837_run0Rows.map Grid.ofRows
private theorem box36647_15_gram837_run0_eq : (box36647_15_gram835_right.bind (run row36647Orientation.signs 3 0x526465424251)) = box36647_15_gram837_run0 := by decide +kernel

private theorem box36647_15_gram837_run : box36647_15_gram835_right.bind (run row36647Orientation.signs 3 0x526465424251) = box36647_15_gram837_run0 :=
  box36647_15_gram837_run0_eq

def box36647_15_gram837 : Tree 11 := .close 3 0x526465424251
private theorem box36647_15_gram837_checked : box36647_15_gram837.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram835_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram837_run (by decide +kernel)

def box36647_15_gram835 : Tree 11 := .split 5 0x426542a621a5a465a265 4 5 (41473249224938) box36647_15_gram836 box36647_15_gram837
private theorem box36647_15_gram835_checked : box36647_15_gram835.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram834_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram835_run box36647_15_gram835_left_eq box36647_15_gram835_right_eq box36647_15_gram836_checked box36647_15_gram837_checked

private def box36647_15_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram834_right.bind (run row36647Orientation.signs 8 0x429692642154219442514296217661949154715495627462926492549562425142962176619492549154715495627462615242514296217661949254915495626152425142962176619492549154956292544296925471a2615242519276427676a5a75221a57495a7657465a2659564))).map Grid.toRows)
private def box36647_15_gram838_run0 : Option (Grid 11) := box36647_15_gram838_run0Rows.map Grid.ofRows
private theorem box36647_15_gram838_run0_eq : (box36647_15_gram834_right.bind (run row36647Orientation.signs 8 0x429692642154219442514296217661949154715495627462926492549562425142962176619492549154715495627462615242514296217661949254915495626152425142962176619492549154956292544296925471a2615242519276427676a5a75221a57495a7657465a2659564)) = box36647_15_gram838_run0 := by decide +kernel

private def box36647_15_gram838_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram838_run0.bind (run row36647Orientation.signs 8 0x429692642154219442514296217661949154715495627462926492549562425142962176619492549154715495627462615242514296217661949254915495626152425142962176619492549154956292544296925471a26152425192764276))).map Grid.toRows)
private def box36647_15_gram838_run8 : Option (Grid 11) := box36647_15_gram838_run8Rows.map Grid.ofRows
private theorem box36647_15_gram838_run8_eq : (box36647_15_gram838_run0.bind (run row36647Orientation.signs 8 0x429692642154219442514296217661949154715495627462926492549562425142962176619492549154715495627462615242514296217661949254915495626152425142962176619492549154956292544296925471a26152425192764276)) = box36647_15_gram838_run8 := by decide +kernel

private def box36647_15_gram838_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram838_run8.bind (run row36647Orientation.signs 8 0x4296926421542194425142962176619491547154956274629264925495624251429621766194925491547154956274626152425142962176619492549154956261524251429621766194925491549562))).map Grid.toRows)
private def box36647_15_gram838_run16 : Option (Grid 11) := box36647_15_gram838_run16Rows.map Grid.ofRows
private theorem box36647_15_gram838_run16_eq : (box36647_15_gram838_run8.bind (run row36647Orientation.signs 8 0x4296926421542194425142962176619491547154956274629264925495624251429621766194925491547154956274626152425142962176619492549154956261524251429621766194925491549562)) = box36647_15_gram838_run16 := by decide +kernel

private def box36647_15_gram838_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram838_run16.bind (run row36647Orientation.signs 8 0x42969264215421944251429621766194915471549562746292649254956242514296217661949254915471549562746261524251429621766194925491549562))).map Grid.toRows)
private def box36647_15_gram838_run24 : Option (Grid 11) := box36647_15_gram838_run24Rows.map Grid.ofRows
private theorem box36647_15_gram838_run24_eq : (box36647_15_gram838_run16.bind (run row36647Orientation.signs 8 0x42969264215421944251429621766194915471549562746292649254956242514296217661949254915471549562746261524251429621766194925491549562)) = box36647_15_gram838_run24 := by decide +kernel

private def box36647_15_gram838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram838_run24.bind (run row36647Orientation.signs 8 0x429692642154219442514296217661949154715495627462926492549562425142962176619492549154715495627462))).map Grid.toRows)
private def box36647_15_gram838_run32 : Option (Grid 11) := box36647_15_gram838_run32Rows.map Grid.ofRows
private theorem box36647_15_gram838_run32_eq : (box36647_15_gram838_run24.bind (run row36647Orientation.signs 8 0x429692642154219442514296217661949154715495627462926492549562425142962176619492549154715495627462)) = box36647_15_gram838_run32 := by decide +kernel

private def box36647_15_gram838_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram838_run32.bind (run row36647Orientation.signs 8 0x4296926421542194425142962176619491547154956274629264925495624251))).map Grid.toRows)
private def box36647_15_gram838_run40 : Option (Grid 11) := box36647_15_gram838_run40Rows.map Grid.ofRows
private theorem box36647_15_gram838_run40_eq : (box36647_15_gram838_run32.bind (run row36647Orientation.signs 8 0x4296926421542194425142962176619491547154956274629264925495624251)) = box36647_15_gram838_run40 := by decide +kernel

private def box36647_15_gram838_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram838_run40.bind (run row36647Orientation.signs 8 0x42969264215421944251429621766194))).map Grid.toRows)
private def box36647_15_gram838_run48 : Option (Grid 11) := box36647_15_gram838_run48Rows.map Grid.ofRows
private theorem box36647_15_gram838_run48_eq : (box36647_15_gram838_run40.bind (run row36647Orientation.signs 8 0x42969264215421944251429621766194)) = box36647_15_gram838_run48 := by decide +kernel

private theorem box36647_15_gram838_run : box36647_15_gram834_right.bind (run row36647Orientation.signs 56 0x429692642154219442514296217661949154715495627462926492549562425142962176619492549154715495627462615242514296217661949254915495626152425142962176619492549154956292544296925471a2615242519276427676a5a75221a57495a7657465a2659564) = box36647_15_gram838_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x429692642154219442514296217661949154715495627462926492549562425142962176619492549154715495627462615242514296217661949254915495626152425142962176619492549154956292544296925471a2615242519276427676a5a75221a57495a7657465a2659564 box36647_15_gram838_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x429692642154219442514296217661949154715495627462926492549562425142962176619492549154715495627462615242514296217661949254915495626152425142962176619492549154956292544296925471a26152425192764276 box36647_15_gram838_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x4296926421542194425142962176619491547154956274629264925495624251429621766194925491547154956274626152425142962176619492549154956261524251429621766194925491549562 box36647_15_gram838_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x42969264215421944251429621766194915471549562746292649254956242514296217661949254915471549562746261524251429621766194925491549562 box36647_15_gram838_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x429692642154219442514296217661949154715495627462926492549562425142962176619492549154715495627462 box36647_15_gram838_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x4296926421542194425142962176619491547154956274629264925495624251 box36647_15_gram838_run40_eq (box36647_15_gram838_run48_eq))))))

private def box36647_15_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram838_run48 0 0 4 5 (41473249224938) false).map Grid.toRows)
private def box36647_15_gram838_left : Option (Grid 11) := box36647_15_gram838_leftRows.map Grid.ofRows
private theorem box36647_15_gram838_left_eq : splitChild? row36647Orientation.signs box36647_15_gram838_run48 0 0 4 5 (41473249224938) false = box36647_15_gram838_left := by decide +kernel

private def box36647_15_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram838_run48 0 0 4 5 (41473249224938) true).map Grid.toRows)
private def box36647_15_gram838_right : Option (Grid 11) := box36647_15_gram838_rightRows.map Grid.ofRows
private theorem box36647_15_gram838_right_eq : splitChild? row36647Orientation.signs box36647_15_gram838_run48 0 0 4 5 (41473249224938) true = box36647_15_gram838_right := by decide +kernel

private def box36647_15_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram838_left.bind (run row36647Orientation.signs 5 0x62959264645265424251))).map Grid.toRows)
private def box36647_15_gram839_run0 : Option (Grid 11) := box36647_15_gram839_run0Rows.map Grid.ofRows
private theorem box36647_15_gram839_run0_eq : (box36647_15_gram838_left.bind (run row36647Orientation.signs 5 0x62959264645265424251)) = box36647_15_gram839_run0 := by decide +kernel

private theorem box36647_15_gram839_run : box36647_15_gram838_left.bind (run row36647Orientation.signs 5 0x62959264645265424251) = box36647_15_gram839_run0 :=
  box36647_15_gram839_run0_eq

def box36647_15_gram839 : Tree 11 := .close 5 0x62959264645265424251
private theorem box36647_15_gram839_checked : box36647_15_gram839.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram838_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram839_run (by decide +kernel)

private def box36647_15_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram838_right.bind (run row36647Orientation.signs 1 0x5241))).map Grid.toRows)
private def box36647_15_gram840_run0 : Option (Grid 11) := box36647_15_gram840_run0Rows.map Grid.ofRows
private theorem box36647_15_gram840_run0_eq : (box36647_15_gram838_right.bind (run row36647Orientation.signs 1 0x5241)) = box36647_15_gram840_run0 := by decide +kernel

private theorem box36647_15_gram840_run : box36647_15_gram838_right.bind (run row36647Orientation.signs 1 0x5241) = box36647_15_gram840_run0 :=
  box36647_15_gram840_run0_eq

def box36647_15_gram840 : Tree 11 := .close 1 0x5241
private theorem box36647_15_gram840_checked : box36647_15_gram840.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram838_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram840_run (by decide +kernel)

def box36647_15_gram838 : Tree 11 := .split 56 0x429692642154219442514296217661949154715495627462926492549562425142962176619492549154715495627462615242514296217661949254915495626152425142962176619492549154956292544296925471a2615242519276427676a5a75221a57495a7657465a2659564 4 5 (41473249224938) box36647_15_gram839 box36647_15_gram840
private theorem box36647_15_gram838_checked : box36647_15_gram838.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram834_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram838_run box36647_15_gram838_left_eq box36647_15_gram838_right_eq box36647_15_gram839_checked box36647_15_gram840_checked

def box36647_15_gram834 : Tree 11 := .split 0 0x0 5 6 (176538294099918) box36647_15_gram835 box36647_15_gram838
private theorem box36647_15_gram834_checked : box36647_15_gram834.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram833_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram834_run box36647_15_gram834_left_eq box36647_15_gram834_right_eq box36647_15_gram835_checked box36647_15_gram838_checked

private def box36647_15_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram833_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_15_gram841_run0 : Option (Grid 11) := box36647_15_gram841_run0Rows.map Grid.ofRows
private theorem box36647_15_gram841_run0_eq : (box36647_15_gram833_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_15_gram841_run0 := by decide +kernel

private theorem box36647_15_gram841_run : box36647_15_gram833_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_15_gram841_run0 :=
  box36647_15_gram841_run0_eq

private def box36647_15_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram841_run0 0 0 5 6 (176538294099918) false).map Grid.toRows)
private def box36647_15_gram841_left : Option (Grid 11) := box36647_15_gram841_leftRows.map Grid.ofRows
private theorem box36647_15_gram841_left_eq : splitChild? row36647Orientation.signs box36647_15_gram841_run0 0 0 5 6 (176538294099918) false = box36647_15_gram841_left := by decide +kernel

private def box36647_15_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram841_run0 0 0 5 6 (176538294099918) true).map Grid.toRows)
private def box36647_15_gram841_right : Option (Grid 11) := box36647_15_gram841_rightRows.map Grid.ofRows
private theorem box36647_15_gram841_right_eq : splitChild? row36647Orientation.signs box36647_15_gram841_run0 0 0 5 6 (176538294099918) true = box36647_15_gram841_right := by decide +kernel

private def box36647_15_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram841_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265))).map Grid.toRows)
private def box36647_15_gram842_run0 : Option (Grid 11) := box36647_15_gram842_run0Rows.map Grid.ofRows
private theorem box36647_15_gram842_run0_eq : (box36647_15_gram841_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265)) = box36647_15_gram842_run0 := by decide +kernel

private theorem box36647_15_gram842_run : box36647_15_gram841_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265) = box36647_15_gram842_run0 :=
  box36647_15_gram842_run0_eq

def box36647_15_gram842 : Tree 11 := .close 5 0x6542425121a5a2654265
private theorem box36647_15_gram842_checked : box36647_15_gram842.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram841_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram842_run (by decide +kernel)

private def box36647_15_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram841_right.bind (run row36647Orientation.signs 8 0x52644251427621a57495a26595647652))).map Grid.toRows)
private def box36647_15_gram843_run0 : Option (Grid 11) := box36647_15_gram843_run0Rows.map Grid.ofRows
private theorem box36647_15_gram843_run0_eq : (box36647_15_gram841_right.bind (run row36647Orientation.signs 8 0x52644251427621a57495a26595647652)) = box36647_15_gram843_run0 := by decide +kernel

private theorem box36647_15_gram843_run : box36647_15_gram841_right.bind (run row36647Orientation.signs 8 0x52644251427621a57495a26595647652) = box36647_15_gram843_run0 :=
  box36647_15_gram843_run0_eq

def box36647_15_gram843 : Tree 11 := .close 8 0x52644251427621a57495a26595647652
private theorem box36647_15_gram843_checked : box36647_15_gram843.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram841_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram843_run (by decide +kernel)

def box36647_15_gram841 : Tree 11 := .split 1 0x4296 5 6 (176538294099918) box36647_15_gram842 box36647_15_gram843
private theorem box36647_15_gram841_checked : box36647_15_gram841.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram833_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram841_run box36647_15_gram841_left_eq box36647_15_gram841_right_eq box36647_15_gram842_checked box36647_15_gram843_checked

def box36647_15_gram833 : Tree 11 := .split 0 0x0 4 6 (-127423732327198) box36647_15_gram834 box36647_15_gram841
private theorem box36647_15_gram833_checked : box36647_15_gram833.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram803_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram833_run box36647_15_gram833_left_eq box36647_15_gram833_right_eq box36647_15_gram834_checked box36647_15_gram841_checked

def box36647_15_gram803 : Tree 11 := .split 4 0x5062605250624296 4 5 (29194608781758) box36647_15_gram804 box36647_15_gram833
theorem box36647_15_gram803_checked : box36647_15_gram803.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram773_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram803_run box36647_15_gram803_left_eq box36647_15_gram803_right_eq box36647_15_gram804_checked box36647_15_gram833_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
