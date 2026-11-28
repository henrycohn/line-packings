module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram1441_run : box17503_15_gram1401_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1401_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1401_right

private def box17503_15_gram1441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1401_right 0 0 1 8 (57881936604164) false).map Grid.toRows)
private def box17503_15_gram1441_left : Option (Grid 11) := box17503_15_gram1441_leftRows.map Grid.ofRows
private theorem box17503_15_gram1441_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1401_right 0 0 1 8 (57881936604164) false = box17503_15_gram1441_left := by decide +kernel

private def box17503_15_gram1441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1401_right 0 0 1 8 (57881936604164) true).map Grid.toRows)
private def box17503_15_gram1441_right : Option (Grid 11) := box17503_15_gram1441_rightRows.map Grid.ofRows
private theorem box17503_15_gram1441_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1401_right 0 0 1 8 (57881936604164) true = box17503_15_gram1441_right := by decide +kernel

private def box17503_15_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1441_left.bind (run row17503Orientation.signs 8 0x8041403184a043a0431040a1a381a081))).map Grid.toRows)
private def box17503_15_gram1442_run0 : Option (Grid 11) := box17503_15_gram1442_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1442_run0_eq : (box17503_15_gram1441_left.bind (run row17503Orientation.signs 8 0x8041403184a043a0431040a1a381a081)) = box17503_15_gram1442_run0 := by decide +kernel

private theorem box17503_15_gram1442_run : box17503_15_gram1441_left.bind (run row17503Orientation.signs 8 0x8041403184a043a0431040a1a381a081) = box17503_15_gram1442_run0 :=
  box17503_15_gram1442_run0_eq

def box17503_15_gram1442 : Tree 11 := .close 8 0x8041403184a043a0431040a1a381a081
private theorem box17503_15_gram1442_checked : box17503_15_gram1442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1441_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1442_run (by decide +kernel)

private def box17503_15_gram1443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1441_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram1443_run0 : Option (Grid 11) := box17503_15_gram1443_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1443_run0_eq : (box17503_15_gram1441_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram1443_run0 := by decide +kernel

private theorem box17503_15_gram1443_run : box17503_15_gram1441_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram1443_run0 :=
  box17503_15_gram1443_run0_eq

private def box17503_15_gram1443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1443_run0 0 0 1 10 (176538294099918) false).map Grid.toRows)
private def box17503_15_gram1443_left : Option (Grid 11) := box17503_15_gram1443_leftRows.map Grid.ofRows
private theorem box17503_15_gram1443_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1443_run0 0 0 1 10 (176538294099918) false = box17503_15_gram1443_left := by decide +kernel

private def box17503_15_gram1443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1443_run0 0 0 1 10 (176538294099918) true).map Grid.toRows)
private def box17503_15_gram1443_right : Option (Grid 11) := box17503_15_gram1443_rightRows.map Grid.ofRows
private theorem box17503_15_gram1443_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1443_run0 0 0 1 10 (176538294099918) true = box17503_15_gram1443_right := by decide +kernel

private def box17503_15_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1443_left.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a8918481434381a08180418431403184a0a840431081434381a08180418431403184a081a043104381a0818041403184a081a04310804140314310438184a040a1a081))).map Grid.toRows)
private def box17503_15_gram1444_run0 : Option (Grid 11) := box17503_15_gram1444_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1444_run0_eq : (box17503_15_gram1443_left.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a8918481434381a08180418431403184a0a840431081434381a08180418431403184a081a043104381a0818041403184a081a04310804140314310438184a040a1a081)) = box17503_15_gram1444_run0 := by decide +kernel

private def box17503_15_gram1444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1444_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a8918481434381a08180418431403184a0a840431081434381a08180418431403184a081a043104381a0818041403184a081a0))).map Grid.toRows)
private def box17503_15_gram1444_run8 : Option (Grid 11) := box17503_15_gram1444_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1444_run8_eq : (box17503_15_gram1444_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a8918481434381a08180418431403184a0a840431081434381a08180418431403184a081a043104381a0818041403184a081a0)) = box17503_15_gram1444_run8 := by decide +kernel

private def box17503_15_gram1444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1444_run8.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a8918481434381a08180418431403184a0a840431081434381a08180418431403184a0))).map Grid.toRows)
private def box17503_15_gram1444_run16 : Option (Grid 11) := box17503_15_gram1444_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1444_run16_eq : (box17503_15_gram1444_run8.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a8918481434381a08180418431403184a0a840431081434381a08180418431403184a0)) = box17503_15_gram1444_run16 := by decide +kernel

private def box17503_15_gram1444_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1444_run16.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a8918481434381a08180418431403184a0a840))).map Grid.toRows)
private def box17503_15_gram1444_run24 : Option (Grid 11) := box17503_15_gram1444_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1444_run24_eq : (box17503_15_gram1444_run16.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a8918481434381a08180418431403184a0a840)) = box17503_15_gram1444_run24 := by decide +kernel

private def box17503_15_gram1444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1444_run24.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a89184))).map Grid.toRows)
private def box17503_15_gram1444_run32 : Option (Grid 11) := box17503_15_gram1444_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1444_run32_eq : (box17503_15_gram1444_run24.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a89184)) = box17503_15_gram1444_run32 := by decide +kernel

private def box17503_15_gram1444_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1444_run32.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031))).map Grid.toRows)
private def box17503_15_gram1444_run40 : Option (Grid 11) := box17503_15_gram1444_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1444_run40_eq : (box17503_15_gram1444_run32.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031)) = box17503_15_gram1444_run40 := by decide +kernel

private def box17503_15_gram1444_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1444_run40.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a285938491849084))).map Grid.toRows)
private def box17503_15_gram1444_run48 : Option (Grid 11) := box17503_15_gram1444_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1444_run48_eq : (box17503_15_gram1444_run40.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a285938491849084)) = box17503_15_gram1444_run48 := by decide +kernel

private def box17503_15_gram1444_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1444_run48.bind (run row17503Orientation.signs 3 0x9052923132a0))).map Grid.toRows)
private def box17503_15_gram1444_run56 : Option (Grid 11) := box17503_15_gram1444_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1444_run56_eq : (box17503_15_gram1444_run48.bind (run row17503Orientation.signs 3 0x9052923132a0)) = box17503_15_gram1444_run56 := by decide +kernel

private theorem box17503_15_gram1444_run : box17503_15_gram1443_left.bind (run row17503Orientation.signs 59 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a8918481434381a08180418431403184a0a840431081434381a08180418431403184a081a043104381a0818041403184a081a04310804140314310438184a040a1a081) = box17503_15_gram1444_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a8918481434381a08180418431403184a0a840431081434381a08180418431403184a081a043104381a0818041403184a081a04310804140314310438184a040a1a081 box17503_15_gram1444_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a8918481434381a08180418431403184a0a840431081434381a08180418431403184a081a043104381a0818041403184a081a0 box17503_15_gram1444_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a8918481434381a08180418431403184a0a840431081434381a08180418431403184a0 box17503_15_gram1444_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a8918481434381a08180418431403184a0a840 box17503_15_gram1444_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a89184 box17503_15_gram1444_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031 box17503_15_gram1444_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x9052923132a021a0958095a850a8a285938491849084 box17503_15_gram1444_run48_eq (box17503_15_gram1444_run56_eq)))))))

def box17503_15_gram1444 : Tree 11 := .close 59 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a081a341804184319031403184a082a0a250a840431050a8918481434381a08180418431403184a0a840431081434381a08180418431403184a081a043104381a0818041403184a081a04310804140314310438184a040a1a081
private theorem box17503_15_gram1444_checked : box17503_15_gram1444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1443_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1444_run (by decide +kernel)

private def box17503_15_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1443_right.bind (run row17503Orientation.signs 8 0x40314310904140319184438184a0431040a1a081a041))).map Grid.toRows)
private def box17503_15_gram1445_run0 : Option (Grid 11) := box17503_15_gram1445_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1445_run0_eq : (box17503_15_gram1443_right.bind (run row17503Orientation.signs 8 0x40314310904140319184438184a0431040a1a081a041)) = box17503_15_gram1445_run0 := by decide +kernel

private def box17503_15_gram1445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1445_run0.bind (run row17503Orientation.signs 3 0x403143109041))).map Grid.toRows)
private def box17503_15_gram1445_run8 : Option (Grid 11) := box17503_15_gram1445_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1445_run8_eq : (box17503_15_gram1445_run0.bind (run row17503Orientation.signs 3 0x403143109041)) = box17503_15_gram1445_run8 := by decide +kernel

private theorem box17503_15_gram1445_run : box17503_15_gram1443_right.bind (run row17503Orientation.signs 11 0x40314310904140319184438184a0431040a1a081a041) = box17503_15_gram1445_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x40314310904140319184438184a0431040a1a081a041 box17503_15_gram1445_run0_eq (box17503_15_gram1445_run8_eq)

private def box17503_15_gram1445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1445_run8 0 0 8 10 (-29194608781758) false).map Grid.toRows)
private def box17503_15_gram1445_left : Option (Grid 11) := box17503_15_gram1445_leftRows.map Grid.ofRows
private theorem box17503_15_gram1445_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1445_run8 0 0 8 10 (-29194608781758) false = box17503_15_gram1445_left := by decide +kernel

private def box17503_15_gram1445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1445_run8 0 0 8 10 (-29194608781758) true).map Grid.toRows)
private def box17503_15_gram1445_right : Option (Grid 11) := box17503_15_gram1445_rightRows.map Grid.ofRows
private theorem box17503_15_gram1445_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1445_run8 0 0 8 10 (-29194608781758) true = box17503_15_gram1445_right := by decide +kernel

private def box17503_15_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1445_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285403182a043109184843140314310))).map Grid.toRows)
private def box17503_15_gram1446_run0 : Option (Grid 11) := box17503_15_gram1446_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1446_run0_eq : (box17503_15_gram1445_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285403182a043109184843140314310)) = box17503_15_gram1446_run0 := by decide +kernel

private def box17503_15_gram1446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1446_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1446_run8 : Option (Grid 11) := box17503_15_gram1446_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1446_run8_eq : (box17503_15_gram1446_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_15_gram1446_run8 := by decide +kernel

private def box17503_15_gram1446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1446_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1446_run16 : Option (Grid 11) := box17503_15_gram1446_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1446_run16_eq : (box17503_15_gram1446_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_15_gram1446_run16 := by decide +kernel

private theorem box17503_15_gram1446_run : box17503_15_gram1445_left.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285403182a043109184843140314310) = box17503_15_gram1446_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285403182a043109184843140314310 box17503_15_gram1446_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_15_gram1446_run8_eq (box17503_15_gram1446_run16_eq))

private def box17503_15_gram1446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1446_run16 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram1446_left : Option (Grid 11) := box17503_15_gram1446_leftRows.map Grid.ofRows
private theorem box17503_15_gram1446_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1446_run16 0 0 1 8 (81750876334516) false = box17503_15_gram1446_left := by decide +kernel

private def box17503_15_gram1446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1446_run16 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram1446_right : Option (Grid 11) := box17503_15_gram1446_rightRows.map Grid.ofRows
private theorem box17503_15_gram1446_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1446_run16 0 0 1 8 (81750876334516) true = box17503_15_gram1446_right := by decide +kernel

private def box17503_15_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1446_left.bind (run row17503Orientation.signs 6 0xa180a140a081408180418431))).map Grid.toRows)
private def box17503_15_gram1447_run0 : Option (Grid 11) := box17503_15_gram1447_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1447_run0_eq : (box17503_15_gram1446_left.bind (run row17503Orientation.signs 6 0xa180a140a081408180418431)) = box17503_15_gram1447_run0 := by decide +kernel

private theorem box17503_15_gram1447_run : box17503_15_gram1446_left.bind (run row17503Orientation.signs 6 0xa180a140a081408180418431) = box17503_15_gram1447_run0 :=
  box17503_15_gram1447_run0_eq

def box17503_15_gram1447 : Tree 11 := .close 6 0xa180a140a081408180418431
private theorem box17503_15_gram1447_checked : box17503_15_gram1447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1446_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1447_run (by decide +kernel)

private def box17503_15_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1446_right.bind (run row17503Orientation.signs 8 0x4310409890524031958092a8a2859285a943938143819081a34184a082a0a980958050a8a28591844381a0819081803182a0))).map Grid.toRows)
private def box17503_15_gram1448_run0 : Option (Grid 11) := box17503_15_gram1448_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1448_run0_eq : (box17503_15_gram1446_right.bind (run row17503Orientation.signs 8 0x4310409890524031958092a8a2859285a943938143819081a34184a082a0a980958050a8a28591844381a0819081803182a0)) = box17503_15_gram1448_run0 := by decide +kernel

private def box17503_15_gram1448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1448_run0.bind (run row17503Orientation.signs 8 0x4310409890524031958092a8a2859285a943938143819081a34184a082a0a9809580))).map Grid.toRows)
private def box17503_15_gram1448_run8 : Option (Grid 11) := box17503_15_gram1448_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1448_run8_eq : (box17503_15_gram1448_run0.bind (run row17503Orientation.signs 8 0x4310409890524031958092a8a2859285a943938143819081a34184a082a0a9809580)) = box17503_15_gram1448_run8 := by decide +kernel

private def box17503_15_gram1448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1448_run8.bind (run row17503Orientation.signs 8 0x4310409890524031958092a8a2859285a943))).map Grid.toRows)
private def box17503_15_gram1448_run16 : Option (Grid 11) := box17503_15_gram1448_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1448_run16_eq : (box17503_15_gram1448_run8.bind (run row17503Orientation.signs 8 0x4310409890524031958092a8a2859285a943)) = box17503_15_gram1448_run16 := by decide +kernel

private def box17503_15_gram1448_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1448_run16.bind (run row17503Orientation.signs 1 0x4310))).map Grid.toRows)
private def box17503_15_gram1448_run24 : Option (Grid 11) := box17503_15_gram1448_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1448_run24_eq : (box17503_15_gram1448_run16.bind (run row17503Orientation.signs 1 0x4310)) = box17503_15_gram1448_run24 := by decide +kernel

private theorem box17503_15_gram1448_run : box17503_15_gram1446_right.bind (run row17503Orientation.signs 25 0x4310409890524031958092a8a2859285a943938143819081a34184a082a0a980958050a8a28591844381a0819081803182a0) = box17503_15_gram1448_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4310409890524031958092a8a2859285a943938143819081a34184a082a0a980958050a8a28591844381a0819081803182a0 box17503_15_gram1448_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4310409890524031958092a8a2859285a943938143819081a34184a082a0a9809580 box17503_15_gram1448_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4310409890524031958092a8a2859285a943 box17503_15_gram1448_run16_eq (box17503_15_gram1448_run24_eq)))

def box17503_15_gram1448 : Tree 11 := .close 25 0x4310409890524031958092a8a2859285a943938143819081a34184a082a0a980958050a8a28591844381a0819081803182a0
private theorem box17503_15_gram1448_checked : box17503_15_gram1448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1446_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1448_run (by decide +kernel)

def box17503_15_gram1446 : Tree 11 := .split 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285403182a043109184843140314310 1 8 (81750876334516) box17503_15_gram1447 box17503_15_gram1448
private theorem box17503_15_gram1446_checked : box17503_15_gram1446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1445_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1446_run box17503_15_gram1446_left_eq box17503_15_gram1446_right_eq box17503_15_gram1447_checked box17503_15_gram1448_checked

private def box17503_15_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1445_right.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081a0418041403184a081a0a180a1404381a0818041403184a04310))).map Grid.toRows)
private def box17503_15_gram1449_run0 : Option (Grid 11) := box17503_15_gram1449_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1449_run0_eq : (box17503_15_gram1445_right.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081a0418041403184a081a0a180a1404381a0818041403184a04310)) = box17503_15_gram1449_run0 := by decide +kernel

private def box17503_15_gram1449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1449_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081a0418041403184a081a0))).map Grid.toRows)
private def box17503_15_gram1449_run8 : Option (Grid 11) := box17503_15_gram1449_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1449_run8_eq : (box17503_15_gram1449_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081a0418041403184a081a0)) = box17503_15_gram1449_run8 := by decide +kernel

private def box17503_15_gram1449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1449_run8.bind (run row17503Orientation.signs 3 0x8041403184a0))).map Grid.toRows)
private def box17503_15_gram1449_run16 : Option (Grid 11) := box17503_15_gram1449_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1449_run16_eq : (box17503_15_gram1449_run8.bind (run row17503Orientation.signs 3 0x8041403184a0)) = box17503_15_gram1449_run16 := by decide +kernel

private theorem box17503_15_gram1449_run : box17503_15_gram1445_right.bind (run row17503Orientation.signs 19 0x8041403184a043104381a081a0418041403184a081a0a180a1404381a0818041403184a04310) = box17503_15_gram1449_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8041403184a043104381a081a0418041403184a081a0a180a1404381a0818041403184a04310 box17503_15_gram1449_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8041403184a043104381a081a0418041403184a081a0 box17503_15_gram1449_run8_eq (box17503_15_gram1449_run16_eq))

def box17503_15_gram1449 : Tree 11 := .close 19 0x8041403184a043104381a081a0418041403184a081a0a180a1404381a0818041403184a04310
private theorem box17503_15_gram1449_checked : box17503_15_gram1449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1445_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1449_run (by decide +kernel)

def box17503_15_gram1445 : Tree 11 := .split 11 0x40314310904140319184438184a0431040a1a081a041 8 10 (-29194608781758) box17503_15_gram1446 box17503_15_gram1449
private theorem box17503_15_gram1445_checked : box17503_15_gram1445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1443_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1445_run box17503_15_gram1445_left_eq box17503_15_gram1445_right_eq box17503_15_gram1446_checked box17503_15_gram1449_checked

def box17503_15_gram1443 : Tree 11 := .split 1 0x8031 1 10 (176538294099918) box17503_15_gram1444 box17503_15_gram1445
private theorem box17503_15_gram1443_checked : box17503_15_gram1443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1441_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1443_run box17503_15_gram1443_left_eq box17503_15_gram1443_right_eq box17503_15_gram1444_checked box17503_15_gram1445_checked

def box17503_15_gram1441 : Tree 11 := .split 0 0x0 1 8 (57881936604164) box17503_15_gram1442 box17503_15_gram1443
theorem box17503_15_gram1441_checked : box17503_15_gram1441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1401_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1441_run box17503_15_gram1441_left_eq box17503_15_gram1441_right_eq box17503_15_gram1442_checked box17503_15_gram1443_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
