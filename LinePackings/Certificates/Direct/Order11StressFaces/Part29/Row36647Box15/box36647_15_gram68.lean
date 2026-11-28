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
private def box36647_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram56_right.bind (run row36647Orientation.signs 2 0x43a8a465))).map Grid.toRows)
private def box36647_15_gram68_run0 : Option (Grid 11) := box36647_15_gram68_run0Rows.map Grid.ofRows
private theorem box36647_15_gram68_run0_eq : (box36647_15_gram56_right.bind (run row36647Orientation.signs 2 0x43a8a465)) = box36647_15_gram68_run0 := by decide +kernel

private theorem box36647_15_gram68_run : box36647_15_gram56_right.bind (run row36647Orientation.signs 2 0x43a8a465) = box36647_15_gram68_run0 :=
  box36647_15_gram68_run0_eq

private def box36647_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram68_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram68_left : Option (Grid 11) := box36647_15_gram68_leftRows.map Grid.ofRows
private theorem box36647_15_gram68_left_eq : splitChild? row36647Orientation.signs box36647_15_gram68_run0 0 0 4 5 (16915968338578) false = box36647_15_gram68_left := by decide +kernel

private def box36647_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram68_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram68_right : Option (Grid 11) := box36647_15_gram68_rightRows.map Grid.ofRows
private theorem box36647_15_gram68_right_eq : splitChild? row36647Orientation.signs box36647_15_gram68_run0 0 0 4 5 (16915968338578) true = box36647_15_gram68_right := by decide +kernel

private def box36647_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram68_left.bind (run row36647Orientation.signs 2 0x91545041))).map Grid.toRows)
private def box36647_15_gram69_run0 : Option (Grid 11) := box36647_15_gram69_run0Rows.map Grid.ofRows
private theorem box36647_15_gram69_run0_eq : (box36647_15_gram68_left.bind (run row36647Orientation.signs 2 0x91545041)) = box36647_15_gram69_run0 := by decide +kernel

private theorem box36647_15_gram69_run : box36647_15_gram68_left.bind (run row36647Orientation.signs 2 0x91545041) = box36647_15_gram69_run0 :=
  box36647_15_gram69_run0_eq

private def box36647_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram69_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram69_left : Option (Grid 11) := box36647_15_gram69_leftRows.map Grid.ofRows
private theorem box36647_15_gram69_left_eq : splitChild? row36647Orientation.signs box36647_15_gram69_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram69_left := by decide +kernel

private def box36647_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram69_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram69_right : Option (Grid 11) := box36647_15_gram69_rightRows.map Grid.ofRows
private theorem box36647_15_gram69_right_eq : splitChild? row36647Orientation.signs box36647_15_gram69_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram69_right := by decide +kernel

private def box36647_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram69_left.bind (run row36647Orientation.signs 8 0x327072547495954186a498648564925491547054a465426586a486946194a9649564))).map Grid.toRows)
private def box36647_15_gram70_run0 : Option (Grid 11) := box36647_15_gram70_run0Rows.map Grid.ofRows
private theorem box36647_15_gram70_run0_eq : (box36647_15_gram69_left.bind (run row36647Orientation.signs 8 0x327072547495954186a498648564925491547054a465426586a486946194a9649564)) = box36647_15_gram70_run0 := by decide +kernel

private def box36647_15_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram70_run0.bind (run row36647Orientation.signs 8 0x327072547495954186a49864856492549154))).map Grid.toRows)
private def box36647_15_gram70_run8 : Option (Grid 11) := box36647_15_gram70_run8Rows.map Grid.ofRows
private theorem box36647_15_gram70_run8_eq : (box36647_15_gram70_run0.bind (run row36647Orientation.signs 8 0x327072547495954186a49864856492549154)) = box36647_15_gram70_run8 := by decide +kernel

private def box36647_15_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram70_run8.bind (run row36647Orientation.signs 1 0x3270))).map Grid.toRows)
private def box36647_15_gram70_run16 : Option (Grid 11) := box36647_15_gram70_run16Rows.map Grid.ofRows
private theorem box36647_15_gram70_run16_eq : (box36647_15_gram70_run8.bind (run row36647Orientation.signs 1 0x3270)) = box36647_15_gram70_run16 := by decide +kernel

private theorem box36647_15_gram70_run : box36647_15_gram69_left.bind (run row36647Orientation.signs 17 0x327072547495954186a498648564925491547054a465426586a486946194a9649564) = box36647_15_gram70_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x327072547495954186a498648564925491547054a465426586a486946194a9649564 box36647_15_gram70_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x327072547495954186a49864856492549154 box36647_15_gram70_run8_eq (box36647_15_gram70_run16_eq))

private def box36647_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram70_run16 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram70_left : Option (Grid 11) := box36647_15_gram70_leftRows.map Grid.ofRows
private theorem box36647_15_gram70_left_eq : splitChild? row36647Orientation.signs box36647_15_gram70_run16 0 0 5 6 (90587810997658) false = box36647_15_gram70_left := by decide +kernel

private def box36647_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram70_run16 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram70_right : Option (Grid 11) := box36647_15_gram70_rightRows.map Grid.ofRows
private theorem box36647_15_gram70_right_eq : splitChild? row36647Orientation.signs box36647_15_gram70_run16 0 0 5 6 (90587810997658) true = box36647_15_gram70_right := by decide +kernel

private def box36647_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram70_left.bind (run row36647Orientation.signs 8 0x874287323270823082a932987254708382738073749280929372984287429041327082a992a6a984a9649864865472547054827387424051502182a985a682a57495a465a2654265216595648564))).map Grid.toRows)
private def box36647_15_gram71_run0 : Option (Grid 11) := box36647_15_gram71_run0Rows.map Grid.ofRows
private theorem box36647_15_gram71_run0_eq : (box36647_15_gram70_left.bind (run row36647Orientation.signs 8 0x874287323270823082a932987254708382738073749280929372984287429041327082a992a6a984a9649864865472547054827387424051502182a985a682a57495a465a2654265216595648564)) = box36647_15_gram71_run0 := by decide +kernel

private def box36647_15_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram71_run0.bind (run row36647Orientation.signs 8 0x874287323270823082a932987254708382738073749280929372984287429041327082a992a6a984a9649864865472547054827387424051502182a985a6))).map Grid.toRows)
private def box36647_15_gram71_run8 : Option (Grid 11) := box36647_15_gram71_run8Rows.map Grid.ofRows
private theorem box36647_15_gram71_run8_eq : (box36647_15_gram71_run0.bind (run row36647Orientation.signs 8 0x874287323270823082a932987254708382738073749280929372984287429041327082a992a6a984a9649864865472547054827387424051502182a985a6)) = box36647_15_gram71_run8 := by decide +kernel

private def box36647_15_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram71_run8.bind (run row36647Orientation.signs 8 0x874287323270823082a932987254708382738073749280929372984287429041327082a992a6a984a96498648654))).map Grid.toRows)
private def box36647_15_gram71_run16 : Option (Grid 11) := box36647_15_gram71_run16Rows.map Grid.ofRows
private theorem box36647_15_gram71_run16_eq : (box36647_15_gram71_run8.bind (run row36647Orientation.signs 8 0x874287323270823082a932987254708382738073749280929372984287429041327082a992a6a984a96498648654)) = box36647_15_gram71_run16 := by decide +kernel

private def box36647_15_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram71_run16.bind (run row36647Orientation.signs 8 0x874287323270823082a93298725470838273807374928092937298428742))).map Grid.toRows)
private def box36647_15_gram71_run24 : Option (Grid 11) := box36647_15_gram71_run24Rows.map Grid.ofRows
private theorem box36647_15_gram71_run24_eq : (box36647_15_gram71_run16.bind (run row36647Orientation.signs 8 0x874287323270823082a93298725470838273807374928092937298428742)) = box36647_15_gram71_run24 := by decide +kernel

private def box36647_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram71_run24.bind (run row36647Orientation.signs 7 0x874287323270823082a932987254))).map Grid.toRows)
private def box36647_15_gram71_run32 : Option (Grid 11) := box36647_15_gram71_run32Rows.map Grid.ofRows
private theorem box36647_15_gram71_run32_eq : (box36647_15_gram71_run24.bind (run row36647Orientation.signs 7 0x874287323270823082a932987254)) = box36647_15_gram71_run32 := by decide +kernel

private theorem box36647_15_gram71_run : box36647_15_gram70_left.bind (run row36647Orientation.signs 39 0x874287323270823082a932987254708382738073749280929372984287429041327082a992a6a984a9649864865472547054827387424051502182a985a682a57495a465a2654265216595648564) = box36647_15_gram71_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x874287323270823082a932987254708382738073749280929372984287429041327082a992a6a984a9649864865472547054827387424051502182a985a682a57495a465a2654265216595648564 box36647_15_gram71_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x874287323270823082a932987254708382738073749280929372984287429041327082a992a6a984a9649864865472547054827387424051502182a985a6 box36647_15_gram71_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x874287323270823082a932987254708382738073749280929372984287429041327082a992a6a984a96498648654 box36647_15_gram71_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x874287323270823082a93298725470838273807374928092937298428742 box36647_15_gram71_run24_eq (box36647_15_gram71_run32_eq))))

def box36647_15_gram71 : Tree 11 := .close 39 0x874287323270823082a932987254708382738073749280929372984287429041327082a992a6a984a9649864865472547054827387424051502182a985a682a57495a465a2654265216595648564
private theorem box36647_15_gram71_checked : box36647_15_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram71_run (by decide +kernel)

private def box36647_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram70_right.bind (run row36647Orientation.signs 8 0x874287323270823082a932747254708380737492438287428290986472548273749280928742904182a992a686a4a984a9649864865472544051502185a682a57495a465a265426521659564))).map Grid.toRows)
private def box36647_15_gram72_run0 : Option (Grid 11) := box36647_15_gram72_run0Rows.map Grid.ofRows
private theorem box36647_15_gram72_run0_eq : (box36647_15_gram70_right.bind (run row36647Orientation.signs 8 0x874287323270823082a932747254708380737492438287428290986472548273749280928742904182a992a686a4a984a9649864865472544051502185a682a57495a465a265426521659564)) = box36647_15_gram72_run0 := by decide +kernel

private def box36647_15_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram72_run0.bind (run row36647Orientation.signs 8 0x874287323270823082a932747254708380737492438287428290986472548273749280928742904182a992a686a4a984a96498648654725440515021))).map Grid.toRows)
private def box36647_15_gram72_run8 : Option (Grid 11) := box36647_15_gram72_run8Rows.map Grid.ofRows
private theorem box36647_15_gram72_run8_eq : (box36647_15_gram72_run0.bind (run row36647Orientation.signs 8 0x874287323270823082a932747254708380737492438287428290986472548273749280928742904182a992a686a4a984a96498648654725440515021)) = box36647_15_gram72_run8 := by decide +kernel

private def box36647_15_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram72_run8.bind (run row36647Orientation.signs 8 0x874287323270823082a932747254708380737492438287428290986472548273749280928742904182a992a6))).map Grid.toRows)
private def box36647_15_gram72_run16 : Option (Grid 11) := box36647_15_gram72_run16Rows.map Grid.ofRows
private theorem box36647_15_gram72_run16_eq : (box36647_15_gram72_run8.bind (run row36647Orientation.signs 8 0x874287323270823082a932747254708380737492438287428290986472548273749280928742904182a992a6)) = box36647_15_gram72_run16 := by decide +kernel

private def box36647_15_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram72_run16.bind (run row36647Orientation.signs 8 0x874287323270823082a9327472547083807374924382874282909864))).map Grid.toRows)
private def box36647_15_gram72_run24 : Option (Grid 11) := box36647_15_gram72_run24Rows.map Grid.ofRows
private theorem box36647_15_gram72_run24_eq : (box36647_15_gram72_run16.bind (run row36647Orientation.signs 8 0x874287323270823082a9327472547083807374924382874282909864)) = box36647_15_gram72_run24 := by decide +kernel

private def box36647_15_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram72_run24.bind (run row36647Orientation.signs 6 0x874287323270823082a93274))).map Grid.toRows)
private def box36647_15_gram72_run32 : Option (Grid 11) := box36647_15_gram72_run32Rows.map Grid.ofRows
private theorem box36647_15_gram72_run32_eq : (box36647_15_gram72_run24.bind (run row36647Orientation.signs 6 0x874287323270823082a93274)) = box36647_15_gram72_run32 := by decide +kernel

private theorem box36647_15_gram72_run : box36647_15_gram70_right.bind (run row36647Orientation.signs 38 0x874287323270823082a932747254708380737492438287428290986472548273749280928742904182a992a686a4a984a9649864865472544051502185a682a57495a465a265426521659564) = box36647_15_gram72_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x874287323270823082a932747254708380737492438287428290986472548273749280928742904182a992a686a4a984a9649864865472544051502185a682a57495a465a265426521659564 box36647_15_gram72_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x874287323270823082a932747254708380737492438287428290986472548273749280928742904182a992a686a4a984a96498648654725440515021 box36647_15_gram72_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x874287323270823082a932747254708380737492438287428290986472548273749280928742904182a992a6 box36647_15_gram72_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x874287323270823082a9327472547083807374924382874282909864 box36647_15_gram72_run24_eq (box36647_15_gram72_run32_eq))))

def box36647_15_gram72 : Tree 11 := .close 38 0x874287323270823082a932747254708380737492438287428290986472548273749280928742904182a992a686a4a984a9649864865472544051502185a682a57495a465a265426521659564
private theorem box36647_15_gram72_checked : box36647_15_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram72_run (by decide +kernel)

def box36647_15_gram70 : Tree 11 := .split 17 0x327072547495954186a498648564925491547054a465426586a486946194a9649564 5 6 (90587810997658) box36647_15_gram71 box36647_15_gram72
private theorem box36647_15_gram70_checked : box36647_15_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram70_run box36647_15_gram70_left_eq box36647_15_gram70_right_eq box36647_15_gram71_checked box36647_15_gram72_checked

private def box36647_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram69_right.bind (run row36647Orientation.signs 7 0x8194986486a49154a46561949564))).map Grid.toRows)
private def box36647_15_gram73_run0 : Option (Grid 11) := box36647_15_gram73_run0Rows.map Grid.ofRows
private theorem box36647_15_gram73_run0_eq : (box36647_15_gram69_right.bind (run row36647Orientation.signs 7 0x8194986486a49154a46561949564)) = box36647_15_gram73_run0 := by decide +kernel

private theorem box36647_15_gram73_run : box36647_15_gram69_right.bind (run row36647Orientation.signs 7 0x8194986486a49154a46561949564) = box36647_15_gram73_run0 :=
  box36647_15_gram73_run0_eq

private def box36647_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram73_run0 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram73_left : Option (Grid 11) := box36647_15_gram73_leftRows.map Grid.ofRows
private theorem box36647_15_gram73_left_eq : splitChild? row36647Orientation.signs box36647_15_gram73_run0 0 0 5 6 (90587810997658) false = box36647_15_gram73_left := by decide +kernel

private def box36647_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram73_run0 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram73_right : Option (Grid 11) := box36647_15_gram73_rightRows.map Grid.ofRows
private theorem box36647_15_gram73_right_eq : splitChild? row36647Orientation.signs box36647_15_gram73_run0 0 0 5 6 (90587810997658) true = box36647_15_gram73_right := by decide +kernel

private def box36647_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram73_left.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742725470838273749280928742904182a992a6a964725491544051502182a57495a465a2654265216595648564))).map Grid.toRows)
private def box36647_15_gram74_run0 : Option (Grid 11) := box36647_15_gram74_run0Rows.map Grid.ofRows
private theorem box36647_15_gram74_run0_eq : (box36647_15_gram73_left.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742725470838273749280928742904182a992a6a964725491544051502182a57495a465a2654265216595648564)) = box36647_15_gram74_run0 := by decide +kernel

private def box36647_15_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram74_run0.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742725470838273749280928742904182a992a6a9647254915440515021))).map Grid.toRows)
private def box36647_15_gram74_run8 : Option (Grid 11) := box36647_15_gram74_run8Rows.map Grid.ofRows
private theorem box36647_15_gram74_run8_eq : (box36647_15_gram74_run0.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742725470838273749280928742904182a992a6a9647254915440515021)) = box36647_15_gram74_run8 := by decide +kernel

private def box36647_15_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram74_run8.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742725470838273749280928742))).map Grid.toRows)
private def box36647_15_gram74_run16 : Option (Grid 11) := box36647_15_gram74_run16Rows.map Grid.ofRows
private theorem box36647_15_gram74_run16_eq : (box36647_15_gram74_run8.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742725470838273749280928742)) = box36647_15_gram74_run16 := by decide +kernel

private def box36647_15_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram74_run16.bind (run row36647Orientation.signs 6 0x521050977083807380929072))).map Grid.toRows)
private def box36647_15_gram74_run24 : Option (Grid 11) := box36647_15_gram74_run24Rows.map Grid.ofRows
private theorem box36647_15_gram74_run24_eq : (box36647_15_gram74_run16.bind (run row36647Orientation.signs 6 0x521050977083807380929072)) = box36647_15_gram74_run24 := by decide +kernel

private theorem box36647_15_gram74_run : box36647_15_gram73_left.bind (run row36647Orientation.signs 30 0x52105097708380738092907298428742725470838273749280928742904182a992a6a964725491544051502182a57495a465a2654265216595648564) = box36647_15_gram74_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x52105097708380738092907298428742725470838273749280928742904182a992a6a964725491544051502182a57495a465a2654265216595648564 box36647_15_gram74_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x52105097708380738092907298428742725470838273749280928742904182a992a6a9647254915440515021 box36647_15_gram74_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x52105097708380738092907298428742725470838273749280928742 box36647_15_gram74_run16_eq (box36647_15_gram74_run24_eq)))

def box36647_15_gram74 : Tree 11 := .close 30 0x52105097708380738092907298428742725470838273749280928742904182a992a6a964725491544051502182a57495a465a2654265216595648564
private theorem box36647_15_gram74_checked : box36647_15_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram73_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram74_run (by decide +kernel)

private def box36647_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram73_right.bind (run row36647Orientation.signs 8 0xa6828672873286a1769081608230321082a93254708380738092438260529842874232708230312053975097327470838073809293824382437287428290327082a998647083827380928742904182a986a4a9649254725480614051502182a57495a465a2654265a16521659564856461526052))).map Grid.toRows)
private def box36647_15_gram75_run0 : Option (Grid 11) := box36647_15_gram75_run0Rows.map Grid.ofRows
private theorem box36647_15_gram75_run0_eq : (box36647_15_gram73_right.bind (run row36647Orientation.signs 8 0xa6828672873286a1769081608230321082a93254708380738092438260529842874232708230312053975097327470838073809293824382437287428290327082a998647083827380928742904182a986a4a9649254725480614051502182a57495a465a2654265a16521659564856461526052)) = box36647_15_gram75_run0 := by decide +kernel

private def box36647_15_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram75_run0.bind (run row36647Orientation.signs 8 0xa6828672873286a1769081608230321082a93254708380738092438260529842874232708230312053975097327470838073809293824382437287428290327082a998647083827380928742904182a986a4a9649254725480614051502182a57495a465))).map Grid.toRows)
private def box36647_15_gram75_run8 : Option (Grid 11) := box36647_15_gram75_run8Rows.map Grid.ofRows
private theorem box36647_15_gram75_run8_eq : (box36647_15_gram75_run0.bind (run row36647Orientation.signs 8 0xa6828672873286a1769081608230321082a93254708380738092438260529842874232708230312053975097327470838073809293824382437287428290327082a998647083827380928742904182a986a4a9649254725480614051502182a57495a465)) = box36647_15_gram75_run8 := by decide +kernel

private def box36647_15_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram75_run8.bind (run row36647Orientation.signs 8 0xa6828672873286a1769081608230321082a93254708380738092438260529842874232708230312053975097327470838073809293824382437287428290327082a998647083827380928742904182a986a4a964))).map Grid.toRows)
private def box36647_15_gram75_run16 : Option (Grid 11) := box36647_15_gram75_run16Rows.map Grid.ofRows
private theorem box36647_15_gram75_run16_eq : (box36647_15_gram75_run8.bind (run row36647Orientation.signs 8 0xa6828672873286a1769081608230321082a93254708380738092438260529842874232708230312053975097327470838073809293824382437287428290327082a998647083827380928742904182a986a4a964)) = box36647_15_gram75_run16 := by decide +kernel

private def box36647_15_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram75_run16.bind (run row36647Orientation.signs 8 0xa6828672873286a1769081608230321082a93254708380738092438260529842874232708230312053975097327470838073809293824382437287428290327082a99864))).map Grid.toRows)
private def box36647_15_gram75_run24 : Option (Grid 11) := box36647_15_gram75_run24Rows.map Grid.ofRows
private theorem box36647_15_gram75_run24_eq : (box36647_15_gram75_run16.bind (run row36647Orientation.signs 8 0xa6828672873286a1769081608230321082a93254708380738092438260529842874232708230312053975097327470838073809293824382437287428290327082a99864)) = box36647_15_gram75_run24 := by decide +kernel

private def box36647_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram75_run24.bind (run row36647Orientation.signs 8 0xa6828672873286a1769081608230321082a932547083807380924382605298428742327082303120539750973274708380738092))).map Grid.toRows)
private def box36647_15_gram75_run32 : Option (Grid 11) := box36647_15_gram75_run32Rows.map Grid.ofRows
private theorem box36647_15_gram75_run32_eq : (box36647_15_gram75_run24.bind (run row36647Orientation.signs 8 0xa6828672873286a1769081608230321082a932547083807380924382605298428742327082303120539750973274708380738092)) = box36647_15_gram75_run32 := by decide +kernel

private def box36647_15_gram75_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram75_run32.bind (run row36647Orientation.signs 8 0xa6828672873286a1769081608230321082a9325470838073809243826052984287423270))).map Grid.toRows)
private def box36647_15_gram75_run40 : Option (Grid 11) := box36647_15_gram75_run40Rows.map Grid.ofRows
private theorem box36647_15_gram75_run40_eq : (box36647_15_gram75_run32.bind (run row36647Orientation.signs 8 0xa6828672873286a1769081608230321082a9325470838073809243826052984287423270)) = box36647_15_gram75_run40 := by decide +kernel

private def box36647_15_gram75_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram75_run40.bind (run row36647Orientation.signs 8 0xa6828672873286a1769081608230321082a93254))).map Grid.toRows)
private def box36647_15_gram75_run48 : Option (Grid 11) := box36647_15_gram75_run48Rows.map Grid.ofRows
private theorem box36647_15_gram75_run48_eq : (box36647_15_gram75_run40.bind (run row36647Orientation.signs 8 0xa6828672873286a1769081608230321082a93254)) = box36647_15_gram75_run48 := by decide +kernel

private def box36647_15_gram75_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram75_run48.bind (run row36647Orientation.signs 2 0xa6828672))).map Grid.toRows)
private def box36647_15_gram75_run56 : Option (Grid 11) := box36647_15_gram75_run56Rows.map Grid.ofRows
private theorem box36647_15_gram75_run56_eq : (box36647_15_gram75_run48.bind (run row36647Orientation.signs 2 0xa6828672)) = box36647_15_gram75_run56 := by decide +kernel

private theorem box36647_15_gram75_run : box36647_15_gram73_right.bind (run row36647Orientation.signs 58 0xa6828672873286a1769081608230321082a93254708380738092438260529842874232708230312053975097327470838073809293824382437287428290327082a998647083827380928742904182a986a4a9649254725480614051502182a57495a465a2654265a16521659564856461526052) = box36647_15_gram75_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0xa6828672873286a1769081608230321082a93254708380738092438260529842874232708230312053975097327470838073809293824382437287428290327082a998647083827380928742904182a986a4a9649254725480614051502182a57495a465a2654265a16521659564856461526052 box36647_15_gram75_run0_eq (run_from_eq row36647Orientation.signs 8 42 0xa6828672873286a1769081608230321082a93254708380738092438260529842874232708230312053975097327470838073809293824382437287428290327082a998647083827380928742904182a986a4a9649254725480614051502182a57495a465 box36647_15_gram75_run8_eq (run_from_eq row36647Orientation.signs 8 34 0xa6828672873286a1769081608230321082a93254708380738092438260529842874232708230312053975097327470838073809293824382437287428290327082a998647083827380928742904182a986a4a964 box36647_15_gram75_run16_eq (run_from_eq row36647Orientation.signs 8 26 0xa6828672873286a1769081608230321082a93254708380738092438260529842874232708230312053975097327470838073809293824382437287428290327082a99864 box36647_15_gram75_run24_eq (run_from_eq row36647Orientation.signs 8 18 0xa6828672873286a1769081608230321082a932547083807380924382605298428742327082303120539750973274708380738092 box36647_15_gram75_run32_eq (run_from_eq row36647Orientation.signs 8 10 0xa6828672873286a1769081608230321082a9325470838073809243826052984287423270 box36647_15_gram75_run40_eq (run_from_eq row36647Orientation.signs 8 2 0xa6828672873286a1769081608230321082a93254 box36647_15_gram75_run48_eq (box36647_15_gram75_run56_eq)))))))

def box36647_15_gram75 : Tree 11 := .close 58 0xa6828672873286a1769081608230321082a93254708380738092438260529842874232708230312053975097327470838073809293824382437287428290327082a998647083827380928742904182a986a4a9649254725480614051502182a57495a465a2654265a16521659564856461526052
private theorem box36647_15_gram75_checked : box36647_15_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram73_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram75_run (by decide +kernel)

def box36647_15_gram73 : Tree 11 := .split 7 0x8194986486a49154a46561949564 5 6 (90587810997658) box36647_15_gram74 box36647_15_gram75
private theorem box36647_15_gram73_checked : box36647_15_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram73_run box36647_15_gram73_left_eq box36647_15_gram73_right_eq box36647_15_gram74_checked box36647_15_gram75_checked

def box36647_15_gram69 : Tree 11 := .split 2 0x91545041 4 6 (-164259653656738) box36647_15_gram70 box36647_15_gram73
private theorem box36647_15_gram69_checked : box36647_15_gram69.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram69_run box36647_15_gram69_left_eq box36647_15_gram69_right_eq box36647_15_gram70_checked box36647_15_gram73_checked

private def box36647_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram68_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram76_run0 : Option (Grid 11) := box36647_15_gram76_run0Rows.map Grid.ofRows
private theorem box36647_15_gram76_run0_eq : (box36647_15_gram68_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram76_run0 := by decide +kernel

private theorem box36647_15_gram76_run : box36647_15_gram68_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_15_gram76_run0 :=
  box36647_15_gram76_run0_eq

private def box36647_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram76_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram76_left : Option (Grid 11) := box36647_15_gram76_leftRows.map Grid.ofRows
private theorem box36647_15_gram76_left_eq : splitChild? row36647Orientation.signs box36647_15_gram76_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram76_left := by decide +kernel

private def box36647_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram76_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram76_right : Option (Grid 11) := box36647_15_gram76_rightRows.map Grid.ofRows
private theorem box36647_15_gram76_right_eq : splitChild? row36647Orientation.signs box36647_15_gram76_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram76_right := by decide +kernel

private def box36647_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram76_left.bind (run row36647Orientation.signs 2 0x85648694))).map Grid.toRows)
private def box36647_15_gram77_run0 : Option (Grid 11) := box36647_15_gram77_run0Rows.map Grid.ofRows
private theorem box36647_15_gram77_run0_eq : (box36647_15_gram76_left.bind (run row36647Orientation.signs 2 0x85648694)) = box36647_15_gram77_run0 := by decide +kernel

private theorem box36647_15_gram77_run : box36647_15_gram76_left.bind (run row36647Orientation.signs 2 0x85648694) = box36647_15_gram77_run0 :=
  box36647_15_gram77_run0_eq

private def box36647_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram77_run0 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram77_left : Option (Grid 11) := box36647_15_gram77_leftRows.map Grid.ofRows
private theorem box36647_15_gram77_left_eq : splitChild? row36647Orientation.signs box36647_15_gram77_run0 0 0 5 6 (90587810997658) false = box36647_15_gram77_left := by decide +kernel

private def box36647_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram77_run0 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram77_right : Option (Grid 11) := box36647_15_gram77_rightRows.map Grid.ofRows
private theorem box36647_15_gram77_right_eq : splitChild? row36647Orientation.signs box36647_15_gram77_run0 0 0 5 6 (90587810997658) true = box36647_15_gram77_right := by decide +kernel

private def box36647_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram77_left.bind (run row36647Orientation.signs 8 0x217021505097715470838073807287427083827374928092874282a998647254827374928742904182a586a4a9649254725491544051502185a67495a465a26542652165956485646154))).map Grid.toRows)
private def box36647_15_gram78_run0 : Option (Grid 11) := box36647_15_gram78_run0Rows.map Grid.ofRows
private theorem box36647_15_gram78_run0_eq : (box36647_15_gram77_left.bind (run row36647Orientation.signs 8 0x217021505097715470838073807287427083827374928092874282a998647254827374928742904182a586a4a9649254725491544051502185a67495a465a26542652165956485646154)) = box36647_15_gram78_run0 := by decide +kernel

private def box36647_15_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram78_run0.bind (run row36647Orientation.signs 8 0x217021505097715470838073807287427083827374928092874282a998647254827374928742904182a586a4a9649254725491544051502185a6))).map Grid.toRows)
private def box36647_15_gram78_run8 : Option (Grid 11) := box36647_15_gram78_run8Rows.map Grid.ofRows
private theorem box36647_15_gram78_run8_eq : (box36647_15_gram78_run0.bind (run row36647Orientation.signs 8 0x217021505097715470838073807287427083827374928092874282a998647254827374928742904182a586a4a9649254725491544051502185a6)) = box36647_15_gram78_run8 := by decide +kernel

private def box36647_15_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram78_run8.bind (run row36647Orientation.signs 8 0x217021505097715470838073807287427083827374928092874282a998647254827374928742904182a5))).map Grid.toRows)
private def box36647_15_gram78_run16 : Option (Grid 11) := box36647_15_gram78_run16Rows.map Grid.ofRows
private theorem box36647_15_gram78_run16_eq : (box36647_15_gram78_run8.bind (run row36647Orientation.signs 8 0x217021505097715470838073807287427083827374928092874282a998647254827374928742904182a5)) = box36647_15_gram78_run16 := by decide +kernel

private def box36647_15_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram78_run16.bind (run row36647Orientation.signs 8 0x2170215050977154708380738072874270838273749280928742))).map Grid.toRows)
private def box36647_15_gram78_run24 : Option (Grid 11) := box36647_15_gram78_run24Rows.map Grid.ofRows
private theorem box36647_15_gram78_run24_eq : (box36647_15_gram78_run16.bind (run row36647Orientation.signs 8 0x2170215050977154708380738072874270838273749280928742)) = box36647_15_gram78_run24 := by decide +kernel

private def box36647_15_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram78_run24.bind (run row36647Orientation.signs 5 0x21702150509771547083))).map Grid.toRows)
private def box36647_15_gram78_run32 : Option (Grid 11) := box36647_15_gram78_run32Rows.map Grid.ofRows
private theorem box36647_15_gram78_run32_eq : (box36647_15_gram78_run24.bind (run row36647Orientation.signs 5 0x21702150509771547083)) = box36647_15_gram78_run32 := by decide +kernel

private theorem box36647_15_gram78_run : box36647_15_gram77_left.bind (run row36647Orientation.signs 37 0x217021505097715470838073807287427083827374928092874282a998647254827374928742904182a586a4a9649254725491544051502185a67495a465a26542652165956485646154) = box36647_15_gram78_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x217021505097715470838073807287427083827374928092874282a998647254827374928742904182a586a4a9649254725491544051502185a67495a465a26542652165956485646154 box36647_15_gram78_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x217021505097715470838073807287427083827374928092874282a998647254827374928742904182a586a4a9649254725491544051502185a6 box36647_15_gram78_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x217021505097715470838073807287427083827374928092874282a998647254827374928742904182a5 box36647_15_gram78_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x2170215050977154708380738072874270838273749280928742 box36647_15_gram78_run24_eq (box36647_15_gram78_run32_eq))))

def box36647_15_gram78 : Tree 11 := .close 37 0x217021505097715470838073807287427083827374928092874282a998647254827374928742904182a586a4a9649254725491544051502185a67495a465a26542652165956485646154
private theorem box36647_15_gram78_checked : box36647_15_gram78.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram78_run (by decide +kernel)

private def box36647_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram77_right.bind (run row36647Orientation.signs 8 0x806598646052506185a682a686a4a98492547254605250217495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_15_gram79_run0 : Option (Grid 11) := box36647_15_gram79_run0Rows.map Grid.ofRows
private theorem box36647_15_gram79_run0_eq : (box36647_15_gram77_right.bind (run row36647Orientation.signs 8 0x806598646052506185a682a686a4a98492547254605250217495a465a26542652165956461546152)) = box36647_15_gram79_run0 := by decide +kernel

private def box36647_15_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram79_run0.bind (run row36647Orientation.signs 8 0x806598646052506185a682a686a4a9849254725460525021))).map Grid.toRows)
private def box36647_15_gram79_run8 : Option (Grid 11) := box36647_15_gram79_run8Rows.map Grid.ofRows
private theorem box36647_15_gram79_run8_eq : (box36647_15_gram79_run0.bind (run row36647Orientation.signs 8 0x806598646052506185a682a686a4a9849254725460525021)) = box36647_15_gram79_run8 := by decide +kernel

private def box36647_15_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram79_run8.bind (run row36647Orientation.signs 4 0x8065986460525061))).map Grid.toRows)
private def box36647_15_gram79_run16 : Option (Grid 11) := box36647_15_gram79_run16Rows.map Grid.ofRows
private theorem box36647_15_gram79_run16_eq : (box36647_15_gram79_run8.bind (run row36647Orientation.signs 4 0x8065986460525061)) = box36647_15_gram79_run16 := by decide +kernel

private theorem box36647_15_gram79_run : box36647_15_gram77_right.bind (run row36647Orientation.signs 20 0x806598646052506185a682a686a4a98492547254605250217495a465a26542652165956461546152) = box36647_15_gram79_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x806598646052506185a682a686a4a98492547254605250217495a465a26542652165956461546152 box36647_15_gram79_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x806598646052506185a682a686a4a9849254725460525021 box36647_15_gram79_run8_eq (box36647_15_gram79_run16_eq))

private def box36647_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram79_run16 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram79_left : Option (Grid 11) := box36647_15_gram79_leftRows.map Grid.ofRows
private theorem box36647_15_gram79_left_eq : splitChild? row36647Orientation.signs box36647_15_gram79_run16 0 0 4 5 (23055288560168) false = box36647_15_gram79_left := by decide +kernel

private def box36647_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram79_run16 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram79_right : Option (Grid 11) := box36647_15_gram79_rightRows.map Grid.ofRows
private theorem box36647_15_gram79_right_eq : splitChild? row36647Orientation.signs box36647_15_gram79_run16 0 0 4 5 (23055288560168) true = box36647_15_gram79_right := by decide +kernel

private def box36647_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram79_left.bind (run row36647Orientation.signs 8 0x72313270217021307120312032a5a38453747154708380737492809243824372907287425342327082a943a8a984a384a9649254725421547083827374928092437287429041327082a57495a4654265956485649254725491547083874242514051))).map Grid.toRows)
private def box36647_15_gram80_run0 : Option (Grid 11) := box36647_15_gram80_run0Rows.map Grid.ofRows
private theorem box36647_15_gram80_run0_eq : (box36647_15_gram79_left.bind (run row36647Orientation.signs 8 0x72313270217021307120312032a5a38453747154708380737492809243824372907287425342327082a943a8a984a384a9649254725421547083827374928092437287429041327082a57495a4654265956485649254725491547083874242514051)) = box36647_15_gram80_run0 := by decide +kernel

private def box36647_15_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram80_run0.bind (run row36647Orientation.signs 8 0x72313270217021307120312032a5a38453747154708380737492809243824372907287425342327082a943a8a984a384a9649254725421547083827374928092437287429041327082a57495a46542659564))).map Grid.toRows)
private def box36647_15_gram80_run8 : Option (Grid 11) := box36647_15_gram80_run8Rows.map Grid.ofRows
private theorem box36647_15_gram80_run8_eq : (box36647_15_gram80_run0.bind (run row36647Orientation.signs 8 0x72313270217021307120312032a5a38453747154708380737492809243824372907287425342327082a943a8a984a384a9649254725421547083827374928092437287429041327082a57495a46542659564)) = box36647_15_gram80_run8 := by decide +kernel

private def box36647_15_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram80_run8.bind (run row36647Orientation.signs 8 0x72313270217021307120312032a5a38453747154708380737492809243824372907287425342327082a943a8a984a384a96492547254215470838273749280924372))).map Grid.toRows)
private def box36647_15_gram80_run16 : Option (Grid 11) := box36647_15_gram80_run16Rows.map Grid.ofRows
private theorem box36647_15_gram80_run16_eq : (box36647_15_gram80_run8.bind (run row36647Orientation.signs 8 0x72313270217021307120312032a5a38453747154708380737492809243824372907287425342327082a943a8a984a384a96492547254215470838273749280924372)) = box36647_15_gram80_run16 := by decide +kernel

private def box36647_15_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram80_run16.bind (run row36647Orientation.signs 8 0x72313270217021307120312032a5a38453747154708380737492809243824372907287425342327082a943a8a984a384a964))).map Grid.toRows)
private def box36647_15_gram80_run24 : Option (Grid 11) := box36647_15_gram80_run24Rows.map Grid.ofRows
private theorem box36647_15_gram80_run24_eq : (box36647_15_gram80_run16.bind (run row36647Orientation.signs 8 0x72313270217021307120312032a5a38453747154708380737492809243824372907287425342327082a943a8a984a384a964)) = box36647_15_gram80_run24 := by decide +kernel

private def box36647_15_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram80_run24.bind (run row36647Orientation.signs 8 0x72313270217021307120312032a5a384537471547083807374928092438243729072))).map Grid.toRows)
private def box36647_15_gram80_run32 : Option (Grid 11) := box36647_15_gram80_run32Rows.map Grid.ofRows
private theorem box36647_15_gram80_run32_eq : (box36647_15_gram80_run24.bind (run row36647Orientation.signs 8 0x72313270217021307120312032a5a384537471547083807374928092438243729072)) = box36647_15_gram80_run32 := by decide +kernel

private def box36647_15_gram80_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram80_run32.bind (run row36647Orientation.signs 8 0x72313270217021307120312032a5a3845374))).map Grid.toRows)
private def box36647_15_gram80_run40 : Option (Grid 11) := box36647_15_gram80_run40Rows.map Grid.ofRows
private theorem box36647_15_gram80_run40_eq : (box36647_15_gram80_run32.bind (run row36647Orientation.signs 8 0x72313270217021307120312032a5a3845374)) = box36647_15_gram80_run40 := by decide +kernel

private def box36647_15_gram80_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram80_run40.bind (run row36647Orientation.signs 1 0x7231))).map Grid.toRows)
private def box36647_15_gram80_run48 : Option (Grid 11) := box36647_15_gram80_run48Rows.map Grid.ofRows
private theorem box36647_15_gram80_run48_eq : (box36647_15_gram80_run40.bind (run row36647Orientation.signs 1 0x7231)) = box36647_15_gram80_run48 := by decide +kernel

private theorem box36647_15_gram80_run : box36647_15_gram79_left.bind (run row36647Orientation.signs 49 0x72313270217021307120312032a5a38453747154708380737492809243824372907287425342327082a943a8a984a384a9649254725421547083827374928092437287429041327082a57495a4654265956485649254725491547083874242514051) = box36647_15_gram80_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x72313270217021307120312032a5a38453747154708380737492809243824372907287425342327082a943a8a984a384a9649254725421547083827374928092437287429041327082a57495a4654265956485649254725491547083874242514051 box36647_15_gram80_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x72313270217021307120312032a5a38453747154708380737492809243824372907287425342327082a943a8a984a384a9649254725421547083827374928092437287429041327082a57495a46542659564 box36647_15_gram80_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x72313270217021307120312032a5a38453747154708380737492809243824372907287425342327082a943a8a984a384a96492547254215470838273749280924372 box36647_15_gram80_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x72313270217021307120312032a5a38453747154708380737492809243824372907287425342327082a943a8a984a384a964 box36647_15_gram80_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x72313270217021307120312032a5a384537471547083807374928092438243729072 box36647_15_gram80_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x72313270217021307120312032a5a3845374 box36647_15_gram80_run40_eq (box36647_15_gram80_run48_eq))))))

def box36647_15_gram80 : Tree 11 := .close 49 0x72313270217021307120312032a5a38453747154708380737492809243824372907287425342327082a943a8a984a384a9649254725421547083827374928092437287429041327082a57495a4654265956485649254725491547083874242514051
private theorem box36647_15_gram80_checked : box36647_15_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram80_run (by decide +kernel)

private def box36647_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram79_right.bind (run row36647Orientation.signs 8 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a96492547254915421547083827374924372a452605287428061506140515021327082a981a67495a4654265a16521658194a96495649254825472549154615470837492a45287424251))).map Grid.toRows)
private def box36647_15_gram81_run0 : Option (Grid 11) := box36647_15_gram81_run0Rows.map Grid.ofRows
private theorem box36647_15_gram81_run0_eq : (box36647_15_gram79_right.bind (run row36647Orientation.signs 8 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a96492547254915421547083827374924372a452605287428061506140515021327082a981a67495a4654265a16521658194a96495649254825472549154615470837492a45287424251)) = box36647_15_gram81_run0 := by decide +kernel

private def box36647_15_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram81_run0.bind (run row36647Orientation.signs 8 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a96492547254915421547083827374924372a452605287428061506140515021327082a981a67495a4654265a16521658194a964956492548254))).map Grid.toRows)
private def box36647_15_gram81_run8 : Option (Grid 11) := box36647_15_gram81_run8Rows.map Grid.ofRows
private theorem box36647_15_gram81_run8_eq : (box36647_15_gram81_run0.bind (run row36647Orientation.signs 8 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a96492547254915421547083827374924372a452605287428061506140515021327082a981a67495a4654265a16521658194a964956492548254)) = box36647_15_gram81_run8 := by decide +kernel

private def box36647_15_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram81_run8.bind (run row36647Orientation.signs 8 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a96492547254915421547083827374924372a452605287428061506140515021327082a981a67495a465))).map Grid.toRows)
private def box36647_15_gram81_run16 : Option (Grid 11) := box36647_15_gram81_run16Rows.map Grid.ofRows
private theorem box36647_15_gram81_run16_eq : (box36647_15_gram81_run8.bind (run row36647Orientation.signs 8 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a96492547254915421547083827374924372a452605287428061506140515021327082a981a67495a465)) = box36647_15_gram81_run16 := by decide +kernel

private def box36647_15_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram81_run16.bind (run row36647Orientation.signs 8 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a96492547254915421547083827374924372a452605287428061))).map Grid.toRows)
private def box36647_15_gram81_run24 : Option (Grid 11) := box36647_15_gram81_run24Rows.map Grid.ofRows
private theorem box36647_15_gram81_run24_eq : (box36647_15_gram81_run16.bind (run row36647Orientation.signs 8 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a96492547254915421547083827374924372a452605287428061)) = box36647_15_gram81_run24 := by decide +kernel

private def box36647_15_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram81_run24.bind (run row36647Orientation.signs 8 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a9649254725491542154))).map Grid.toRows)
private def box36647_15_gram81_run32 : Option (Grid 11) := box36647_15_gram81_run32Rows.map Grid.ofRows
private theorem box36647_15_gram81_run32_eq : (box36647_15_gram81_run24.bind (run row36647Orientation.signs 8 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a9649254725491542154)) = box36647_15_gram81_run32 := by decide +kernel

private def box36647_15_gram81_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram81_run32.bind (run row36647Orientation.signs 8 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4))).map Grid.toRows)
private def box36647_15_gram81_run40 : Option (Grid 11) := box36647_15_gram81_run40Rows.map Grid.ofRows
private theorem box36647_15_gram81_run40_eq : (box36647_15_gram81_run32.bind (run row36647Orientation.signs 8 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4)) = box36647_15_gram81_run40 := by decide +kernel

private def box36647_15_gram81_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram81_run40.bind (run row36647Orientation.signs 8 0x10755074715471837083807387538143749280924382437290724072984287425342534190415021))).map Grid.toRows)
private def box36647_15_gram81_run48 : Option (Grid 11) := box36647_15_gram81_run48Rows.map Grid.ofRows
private theorem box36647_15_gram81_run48_eq : (box36647_15_gram81_run40.bind (run row36647Orientation.signs 8 0x10755074715471837083807387538143749280924382437290724072984287425342534190415021)) = box36647_15_gram81_run48 := by decide +kernel

private def box36647_15_gram81_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram81_run48.bind (run row36647Orientation.signs 8 0x107550747154718370838073875381437492809243824372))).map Grid.toRows)
private def box36647_15_gram81_run56 : Option (Grid 11) := box36647_15_gram81_run56Rows.map Grid.ofRows
private theorem box36647_15_gram81_run56_eq : (box36647_15_gram81_run48.bind (run row36647Orientation.signs 8 0x107550747154718370838073875381437492809243824372)) = box36647_15_gram81_run56 := by decide +kernel

private def box36647_15_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram81_run56.bind (run row36647Orientation.signs 4 0x1075507471547183))).map Grid.toRows)
private def box36647_15_gram81_run64 : Option (Grid 11) := box36647_15_gram81_run64Rows.map Grid.ofRows
private theorem box36647_15_gram81_run64_eq : (box36647_15_gram81_run56.bind (run row36647Orientation.signs 4 0x1075507471547183)) = box36647_15_gram81_run64 := by decide +kernel

private theorem box36647_15_gram81_run : box36647_15_gram79_right.bind (run row36647Orientation.signs 68 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a96492547254915421547083827374924372a452605287428061506140515021327082a981a67495a4654265a16521658194a96495649254825472549154615470837492a45287424251) = box36647_15_gram81_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a96492547254915421547083827374924372a452605287428061506140515021327082a981a67495a4654265a16521658194a96495649254825472549154615470837492a45287424251 box36647_15_gram81_run0_eq (run_from_eq row36647Orientation.signs 8 52 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a96492547254915421547083827374924372a452605287428061506140515021327082a981a67495a4654265a16521658194a964956492548254 box36647_15_gram81_run8_eq (run_from_eq row36647Orientation.signs 8 44 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a96492547254915421547083827374924372a452605287428061506140515021327082a981a67495a465 box36647_15_gram81_run16_eq (run_from_eq row36647Orientation.signs 8 36 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a96492547254915421547083827374924372a452605287428061 box36647_15_gram81_run24_eq (run_from_eq row36647Orientation.signs 8 28 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a9649254725491542154 box36647_15_gram81_run32_eq (run_from_eq row36647Orientation.signs 8 20 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4 box36647_15_gram81_run40_eq (run_from_eq row36647Orientation.signs 8 12 0x10755074715471837083807387538143749280924382437290724072984287425342534190415021 box36647_15_gram81_run48_eq (run_from_eq row36647Orientation.signs 8 4 0x107550747154718370838073875381437492809243824372 box36647_15_gram81_run56_eq (box36647_15_gram81_run64_eq))))))))

def box36647_15_gram81 : Tree 11 := .close 68 0x1075507471547183708380738753814374928092438243729072407298428742534253419041502132708230312082a943a885a6806586a4a984a3843284a96492547254915421547083827374924372a452605287428061506140515021327082a981a67495a4654265a16521658194a96495649254825472549154615470837492a45287424251
private theorem box36647_15_gram81_checked : box36647_15_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram81_run (by decide +kernel)

def box36647_15_gram79 : Tree 11 := .split 20 0x806598646052506185a682a686a4a98492547254605250217495a465a26542652165956461546152 4 5 (23055288560168) box36647_15_gram80 box36647_15_gram81
private theorem box36647_15_gram79_checked : box36647_15_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram77_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram79_run box36647_15_gram79_left_eq box36647_15_gram79_right_eq box36647_15_gram80_checked box36647_15_gram81_checked

def box36647_15_gram77 : Tree 11 := .split 2 0x85648694 5 6 (90587810997658) box36647_15_gram78 box36647_15_gram79
private theorem box36647_15_gram77_checked : box36647_15_gram77.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram77_run box36647_15_gram77_left_eq box36647_15_gram77_right_eq box36647_15_gram78_checked box36647_15_gram79_checked

private def box36647_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram76_right.bind (run row36647Orientation.signs 8 0x327098647041502186a4a9649254725471547495a4654265216595646154))).map Grid.toRows)
private def box36647_15_gram82_run0 : Option (Grid 11) := box36647_15_gram82_run0Rows.map Grid.ofRows
private theorem box36647_15_gram82_run0_eq : (box36647_15_gram76_right.bind (run row36647Orientation.signs 8 0x327098647041502186a4a9649254725471547495a4654265216595646154)) = box36647_15_gram82_run0 := by decide +kernel

private def box36647_15_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram82_run0.bind (run row36647Orientation.signs 7 0x327098647041502186a4a9649254))).map Grid.toRows)
private def box36647_15_gram82_run8 : Option (Grid 11) := box36647_15_gram82_run8Rows.map Grid.ofRows
private theorem box36647_15_gram82_run8_eq : (box36647_15_gram82_run0.bind (run row36647Orientation.signs 7 0x327098647041502186a4a9649254)) = box36647_15_gram82_run8 := by decide +kernel

private theorem box36647_15_gram82_run : box36647_15_gram76_right.bind (run row36647Orientation.signs 15 0x327098647041502186a4a9649254725471547495a4654265216595646154) = box36647_15_gram82_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x327098647041502186a4a9649254725471547495a4654265216595646154 box36647_15_gram82_run0_eq (box36647_15_gram82_run8_eq)

private def box36647_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram82_run8 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram82_left : Option (Grid 11) := box36647_15_gram82_leftRows.map Grid.ofRows
private theorem box36647_15_gram82_left_eq : splitChild? row36647Orientation.signs box36647_15_gram82_run8 0 0 5 6 (90587810997658) false = box36647_15_gram82_left := by decide +kernel

private def box36647_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram82_run8 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram82_right : Option (Grid 11) := box36647_15_gram82_rightRows.map Grid.ofRows
private theorem box36647_15_gram82_right_eq : splitChild? row36647Orientation.signs box36647_15_gram82_run8 0 0 5 6 (90587810997658) true = box36647_15_gram82_right := by decide +kernel

private def box36647_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram82_left.bind (run row36647Orientation.signs 8 0x21505097708380738092907287427451712082a998647254708382737492809298428742904182a986a4a96492547254827387424051502182a982a57495a465a2654265216595648564916461546152))).map Grid.toRows)
private def box36647_15_gram83_run0 : Option (Grid 11) := box36647_15_gram83_run0Rows.map Grid.ofRows
private theorem box36647_15_gram83_run0_eq : (box36647_15_gram82_left.bind (run row36647Orientation.signs 8 0x21505097708380738092907287427451712082a998647254708382737492809298428742904182a986a4a96492547254827387424051502182a982a57495a465a2654265216595648564916461546152)) = box36647_15_gram83_run0 := by decide +kernel

private def box36647_15_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram83_run0.bind (run row36647Orientation.signs 8 0x21505097708380738092907287427451712082a998647254708382737492809298428742904182a986a4a96492547254827387424051502182a982a57495a465))).map Grid.toRows)
private def box36647_15_gram83_run8 : Option (Grid 11) := box36647_15_gram83_run8Rows.map Grid.ofRows
private theorem box36647_15_gram83_run8_eq : (box36647_15_gram83_run0.bind (run row36647Orientation.signs 8 0x21505097708380738092907287427451712082a998647254708382737492809298428742904182a986a4a96492547254827387424051502182a982a57495a465)) = box36647_15_gram83_run8 := by decide +kernel

private def box36647_15_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram83_run8.bind (run row36647Orientation.signs 8 0x21505097708380738092907287427451712082a998647254708382737492809298428742904182a986a4a96492547254))).map Grid.toRows)
private def box36647_15_gram83_run16 : Option (Grid 11) := box36647_15_gram83_run16Rows.map Grid.ofRows
private theorem box36647_15_gram83_run16_eq : (box36647_15_gram83_run8.bind (run row36647Orientation.signs 8 0x21505097708380738092907287427451712082a998647254708382737492809298428742904182a986a4a96492547254)) = box36647_15_gram83_run16 := by decide +kernel

private def box36647_15_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram83_run16.bind (run row36647Orientation.signs 8 0x21505097708380738092907287427451712082a9986472547083827374928092))).map Grid.toRows)
private def box36647_15_gram83_run24 : Option (Grid 11) := box36647_15_gram83_run24Rows.map Grid.ofRows
private theorem box36647_15_gram83_run24_eq : (box36647_15_gram83_run16.bind (run row36647Orientation.signs 8 0x21505097708380738092907287427451712082a9986472547083827374928092)) = box36647_15_gram83_run24 := by decide +kernel

private def box36647_15_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram83_run24.bind (run row36647Orientation.signs 8 0x21505097708380738092907287427451))).map Grid.toRows)
private def box36647_15_gram83_run32 : Option (Grid 11) := box36647_15_gram83_run32Rows.map Grid.ofRows
private theorem box36647_15_gram83_run32_eq : (box36647_15_gram83_run24.bind (run row36647Orientation.signs 8 0x21505097708380738092907287427451)) = box36647_15_gram83_run32 := by decide +kernel

private theorem box36647_15_gram83_run : box36647_15_gram82_left.bind (run row36647Orientation.signs 40 0x21505097708380738092907287427451712082a998647254708382737492809298428742904182a986a4a96492547254827387424051502182a982a57495a465a2654265216595648564916461546152) = box36647_15_gram83_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x21505097708380738092907287427451712082a998647254708382737492809298428742904182a986a4a96492547254827387424051502182a982a57495a465a2654265216595648564916461546152 box36647_15_gram83_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x21505097708380738092907287427451712082a998647254708382737492809298428742904182a986a4a96492547254827387424051502182a982a57495a465 box36647_15_gram83_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x21505097708380738092907287427451712082a998647254708382737492809298428742904182a986a4a96492547254 box36647_15_gram83_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x21505097708380738092907287427451712082a9986472547083827374928092 box36647_15_gram83_run24_eq (box36647_15_gram83_run32_eq))))

def box36647_15_gram83 : Tree 11 := .close 40 0x21505097708380738092907287427451712082a998647254708382737492809298428742904182a986a4a96492547254827387424051502182a982a57495a465a2654265216595648564916461546152
private theorem box36647_15_gram83_checked : box36647_15_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram82_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram83_run (by decide +kernel)

private def box36647_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram82_right.bind (run row36647Orientation.signs 8 0x80738072874270427451405171205097708382738073809290728742725470838273749280928742904182a98065a964986492547254827360528742854286a150614051502182a982a57495a465a2654265a16521658194956485649164615461526052))).map Grid.toRows)
private def box36647_15_gram84_run0 : Option (Grid 11) := box36647_15_gram84_run0Rows.map Grid.ofRows
private theorem box36647_15_gram84_run0_eq : (box36647_15_gram82_right.bind (run row36647Orientation.signs 8 0x80738072874270427451405171205097708382738073809290728742725470838273749280928742904182a98065a964986492547254827360528742854286a150614051502182a982a57495a465a2654265a16521658194956485649164615461526052)) = box36647_15_gram84_run0 := by decide +kernel

private def box36647_15_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram84_run0.bind (run row36647Orientation.signs 8 0x80738072874270427451405171205097708382738073809290728742725470838273749280928742904182a98065a964986492547254827360528742854286a150614051502182a982a57495a465a2654265a165))).map Grid.toRows)
private def box36647_15_gram84_run8 : Option (Grid 11) := box36647_15_gram84_run8Rows.map Grid.ofRows
private theorem box36647_15_gram84_run8_eq : (box36647_15_gram84_run0.bind (run row36647Orientation.signs 8 0x80738072874270427451405171205097708382738073809290728742725470838273749280928742904182a98065a964986492547254827360528742854286a150614051502182a982a57495a465a2654265a165)) = box36647_15_gram84_run8 := by decide +kernel

private def box36647_15_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram84_run8.bind (run row36647Orientation.signs 8 0x80738072874270427451405171205097708382738073809290728742725470838273749280928742904182a98065a964986492547254827360528742854286a150614051))).map Grid.toRows)
private def box36647_15_gram84_run16 : Option (Grid 11) := box36647_15_gram84_run16Rows.map Grid.ofRows
private theorem box36647_15_gram84_run16_eq : (box36647_15_gram84_run8.bind (run row36647Orientation.signs 8 0x80738072874270427451405171205097708382738073809290728742725470838273749280928742904182a98065a964986492547254827360528742854286a150614051)) = box36647_15_gram84_run16 := by decide +kernel

private def box36647_15_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram84_run16.bind (run row36647Orientation.signs 8 0x80738072874270427451405171205097708382738073809290728742725470838273749280928742904182a98065a96498649254))).map Grid.toRows)
private def box36647_15_gram84_run24 : Option (Grid 11) := box36647_15_gram84_run24Rows.map Grid.ofRows
private theorem box36647_15_gram84_run24_eq : (box36647_15_gram84_run16.bind (run row36647Orientation.signs 8 0x80738072874270427451405171205097708382738073809290728742725470838273749280928742904182a98065a96498649254)) = box36647_15_gram84_run24 := by decide +kernel

private def box36647_15_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram84_run24.bind (run row36647Orientation.signs 8 0x807380728742704274514051712050977083827380738092907287427254708382737492))).map Grid.toRows)
private def box36647_15_gram84_run32 : Option (Grid 11) := box36647_15_gram84_run32Rows.map Grid.ofRows
private theorem box36647_15_gram84_run32_eq : (box36647_15_gram84_run24.bind (run row36647Orientation.signs 8 0x807380728742704274514051712050977083827380738092907287427254708382737492)) = box36647_15_gram84_run32 := by decide +kernel

private def box36647_15_gram84_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram84_run32.bind (run row36647Orientation.signs 8 0x8073807287427042745140517120509770838273))).map Grid.toRows)
private def box36647_15_gram84_run40 : Option (Grid 11) := box36647_15_gram84_run40Rows.map Grid.ofRows
private theorem box36647_15_gram84_run40_eq : (box36647_15_gram84_run32.bind (run row36647Orientation.signs 8 0x8073807287427042745140517120509770838273)) = box36647_15_gram84_run40 := by decide +kernel

private def box36647_15_gram84_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram84_run40.bind (run row36647Orientation.signs 2 0x80738072))).map Grid.toRows)
private def box36647_15_gram84_run48 : Option (Grid 11) := box36647_15_gram84_run48Rows.map Grid.ofRows
private theorem box36647_15_gram84_run48_eq : (box36647_15_gram84_run40.bind (run row36647Orientation.signs 2 0x80738072)) = box36647_15_gram84_run48 := by decide +kernel

private theorem box36647_15_gram84_run : box36647_15_gram82_right.bind (run row36647Orientation.signs 50 0x80738072874270427451405171205097708382738073809290728742725470838273749280928742904182a98065a964986492547254827360528742854286a150614051502182a982a57495a465a2654265a16521658194956485649164615461526052) = box36647_15_gram84_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x80738072874270427451405171205097708382738073809290728742725470838273749280928742904182a98065a964986492547254827360528742854286a150614051502182a982a57495a465a2654265a16521658194956485649164615461526052 box36647_15_gram84_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x80738072874270427451405171205097708382738073809290728742725470838273749280928742904182a98065a964986492547254827360528742854286a150614051502182a982a57495a465a2654265a165 box36647_15_gram84_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x80738072874270427451405171205097708382738073809290728742725470838273749280928742904182a98065a964986492547254827360528742854286a150614051 box36647_15_gram84_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x80738072874270427451405171205097708382738073809290728742725470838273749280928742904182a98065a96498649254 box36647_15_gram84_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x807380728742704274514051712050977083827380738092907287427254708382737492 box36647_15_gram84_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x8073807287427042745140517120509770838273 box36647_15_gram84_run40_eq (box36647_15_gram84_run48_eq))))))

def box36647_15_gram84 : Tree 11 := .close 50 0x80738072874270427451405171205097708382738073809290728742725470838273749280928742904182a98065a964986492547254827360528742854286a150614051502182a982a57495a465a2654265a16521658194956485649164615461526052
private theorem box36647_15_gram84_checked : box36647_15_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram82_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram84_run (by decide +kernel)

def box36647_15_gram82 : Tree 11 := .split 15 0x327098647041502186a4a9649254725471547495a4654265216595646154 5 6 (90587810997658) box36647_15_gram83 box36647_15_gram84
private theorem box36647_15_gram82_checked : box36647_15_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram76_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram82_run box36647_15_gram82_left_eq box36647_15_gram82_right_eq box36647_15_gram83_checked box36647_15_gram84_checked

def box36647_15_gram76 : Tree 11 := .split 1 0x4251 4 6 (-164259653656738) box36647_15_gram77 box36647_15_gram82
private theorem box36647_15_gram76_checked : box36647_15_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram76_run box36647_15_gram76_left_eq box36647_15_gram76_right_eq box36647_15_gram77_checked box36647_15_gram82_checked

def box36647_15_gram68 : Tree 11 := .split 2 0x43a8a465 4 5 (16915968338578) box36647_15_gram69 box36647_15_gram76
theorem box36647_15_gram68_checked : box36647_15_gram68.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram68_run box36647_15_gram68_left_eq box36647_15_gram68_right_eq box36647_15_gram69_checked box36647_15_gram76_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
