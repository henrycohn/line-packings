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
private theorem box17503_15_gram2704_run : box17503_15_gram2678_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2678_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2678_right

private def box17503_15_gram2704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2678_right 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2704_left : Option (Grid 11) := box17503_15_gram2704_leftRows.map Grid.ofRows
private theorem box17503_15_gram2704_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2678_right 0 0 8 10 (-16915968338578) false = box17503_15_gram2704_left := by decide +kernel

private def box17503_15_gram2704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2678_right 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2704_right : Option (Grid 11) := box17503_15_gram2704_rightRows.map Grid.ofRows
private theorem box17503_15_gram2704_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2678_right 0 0 8 10 (-16915968338578) true = box17503_15_gram2704_right := by decide +kernel

private def box17503_15_gram2705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2704_left.bind (run row17503Orientation.signs 3 0x51a495a8a285))).map Grid.toRows)
private def box17503_15_gram2705_run0 : Option (Grid 11) := box17503_15_gram2705_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2705_run0_eq : (box17503_15_gram2704_left.bind (run row17503Orientation.signs 3 0x51a495a8a285)) = box17503_15_gram2705_run0 := by decide +kernel

private theorem box17503_15_gram2705_run : box17503_15_gram2704_left.bind (run row17503Orientation.signs 3 0x51a495a8a285) = box17503_15_gram2705_run0 :=
  box17503_15_gram2705_run0_eq

private def box17503_15_gram2705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2705_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2705_left : Option (Grid 11) := box17503_15_gram2705_leftRows.map Grid.ofRows
private theorem box17503_15_gram2705_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2705_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2705_left := by decide +kernel

private def box17503_15_gram2705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2705_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2705_right : Option (Grid 11) := box17503_15_gram2705_rightRows.map Grid.ofRows
private theorem box17503_15_gram2705_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2705_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2705_right := by decide +kernel

private def box17503_15_gram2706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2705_left.bind (run row17503Orientation.signs 8 0xa9819381438190319184918384a150818031))).map Grid.toRows)
private def box17503_15_gram2706_run0 : Option (Grid 11) := box17503_15_gram2706_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2706_run0_eq : (box17503_15_gram2705_left.bind (run row17503Orientation.signs 8 0xa9819381438190319184918384a150818031)) = box17503_15_gram2706_run0 := by decide +kernel

private def box17503_15_gram2706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2706_run0.bind (run row17503Orientation.signs 1 0xa981))).map Grid.toRows)
private def box17503_15_gram2706_run8 : Option (Grid 11) := box17503_15_gram2706_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2706_run8_eq : (box17503_15_gram2706_run0.bind (run row17503Orientation.signs 1 0xa981)) = box17503_15_gram2706_run8 := by decide +kernel

private theorem box17503_15_gram2706_run : box17503_15_gram2705_left.bind (run row17503Orientation.signs 9 0xa9819381438190319184918384a150818031) = box17503_15_gram2706_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa9819381438190319184918384a150818031 box17503_15_gram2706_run0_eq (box17503_15_gram2706_run8_eq)

private def box17503_15_gram2706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2706_run8 0 0 1 10 (170398973878328) false).map Grid.toRows)
private def box17503_15_gram2706_left : Option (Grid 11) := box17503_15_gram2706_leftRows.map Grid.ofRows
private theorem box17503_15_gram2706_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2706_run8 0 0 1 10 (170398973878328) false = box17503_15_gram2706_left := by decide +kernel

private def box17503_15_gram2706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2706_run8 0 0 1 10 (170398973878328) true).map Grid.toRows)
private def box17503_15_gram2706_right : Option (Grid 11) := box17503_15_gram2706_rightRows.map Grid.ofRows
private theorem box17503_15_gram2706_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2706_run8 0 0 1 10 (170398973878328) true = box17503_15_gram2706_right := by decide +kernel

private def box17503_15_gram2707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2706_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954382a0a28582a0a28551a454a182a0a28582a0a25193a851a4a94354a1438153a851a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram2707_run0 : Option (Grid 11) := box17503_15_gram2707_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2707_run0_eq : (box17503_15_gram2706_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954382a0a28582a0a28551a454a182a0a28582a0a25193a851a4a94354a1438153a851a884a1a381a081)) = box17503_15_gram2707_run0 := by decide +kernel

private def box17503_15_gram2707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2707_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954382a0a28582a0a28551a454a182a0a28582a0a25193a851a4))).map Grid.toRows)
private def box17503_15_gram2707_run8 : Option (Grid 11) := box17503_15_gram2707_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2707_run8_eq : (box17503_15_gram2707_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954382a0a28582a0a28551a454a182a0a28582a0a25193a851a4)) = box17503_15_gram2707_run8 := by decide +kernel

private def box17503_15_gram2707_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2707_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954382a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2707_run16 : Option (Grid 11) := box17503_15_gram2707_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2707_run16_eq : (box17503_15_gram2707_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954382a0a28582a0a285)) = box17503_15_gram2707_run16 := by decide +kernel

private def box17503_15_gram2707_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2707_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2707_run24 : Option (Grid 11) := box17503_15_gram2707_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2707_run24_eq : (box17503_15_gram2707_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0)) = box17503_15_gram2707_run24 := by decide +kernel

private theorem box17503_15_gram2707_run : box17503_15_gram2706_left.bind (run row17503Orientation.signs 32 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954382a0a28582a0a28551a454a182a0a28582a0a25193a851a4a94354a1438153a851a884a1a381a081) = box17503_15_gram2707_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954382a0a28582a0a28551a454a182a0a28582a0a25193a851a4a94354a1438153a851a884a1a381a081 box17503_15_gram2707_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954382a0a28582a0a28551a454a182a0a28582a0a25193a851a4 box17503_15_gram2707_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954382a0a28582a0a285 box17503_15_gram2707_run16_eq (box17503_15_gram2707_run24_eq)))

private def box17503_15_gram2707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2707_run24 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2707_left : Option (Grid 11) := box17503_15_gram2707_leftRows.map Grid.ofRows
private theorem box17503_15_gram2707_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2707_run24 0 0 8 10 (-23055288560168) false = box17503_15_gram2707_left := by decide +kernel

private def box17503_15_gram2707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2707_run24 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2707_right : Option (Grid 11) := box17503_15_gram2707_rightRows.map Grid.ofRows
private theorem box17503_15_gram2707_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2707_run24 0 0 8 10 (-23055288560168) true = box17503_15_gram2707_right := by decide +kernel

private def box17503_15_gram2708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2707_left.bind (run row17503Orientation.signs 8 0x905250a19541a0419580918091304098928595435092905254a1438182a095a853a892a851a890a850a8a2859285a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2708_run0 : Option (Grid 11) := box17503_15_gram2708_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2708_run0_eq : (box17503_15_gram2707_left.bind (run row17503Orientation.signs 8 0x905250a19541a0419580918091304098928595435092905254a1438182a095a853a892a851a890a850a8a2859285a94384a1a381a08182a0)) = box17503_15_gram2708_run0 := by decide +kernel

private def box17503_15_gram2708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2708_run0.bind (run row17503Orientation.signs 8 0x905250a19541a0419580918091304098928595435092905254a1438182a095a853a892a851a890a8))).map Grid.toRows)
private def box17503_15_gram2708_run8 : Option (Grid 11) := box17503_15_gram2708_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2708_run8_eq : (box17503_15_gram2708_run0.bind (run row17503Orientation.signs 8 0x905250a19541a0419580918091304098928595435092905254a1438182a095a853a892a851a890a8)) = box17503_15_gram2708_run8 := by decide +kernel

private def box17503_15_gram2708_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2708_run8.bind (run row17503Orientation.signs 8 0x905250a19541a04195809180913040989285954350929052))).map Grid.toRows)
private def box17503_15_gram2708_run16 : Option (Grid 11) := box17503_15_gram2708_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2708_run16_eq : (box17503_15_gram2708_run8.bind (run row17503Orientation.signs 8 0x905250a19541a04195809180913040989285954350929052)) = box17503_15_gram2708_run16 := by decide +kernel

private def box17503_15_gram2708_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2708_run16.bind (run row17503Orientation.signs 4 0x905250a19541a041))).map Grid.toRows)
private def box17503_15_gram2708_run24 : Option (Grid 11) := box17503_15_gram2708_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2708_run24_eq : (box17503_15_gram2708_run16.bind (run row17503Orientation.signs 4 0x905250a19541a041)) = box17503_15_gram2708_run24 := by decide +kernel

private theorem box17503_15_gram2708_run : box17503_15_gram2707_left.bind (run row17503Orientation.signs 28 0x905250a19541a0419580918091304098928595435092905254a1438182a095a853a892a851a890a850a8a2859285a94384a1a381a08182a0) = box17503_15_gram2708_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x905250a19541a0419580918091304098928595435092905254a1438182a095a853a892a851a890a850a8a2859285a94384a1a381a08182a0 box17503_15_gram2708_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x905250a19541a0419580918091304098928595435092905254a1438182a095a853a892a851a890a8 box17503_15_gram2708_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x905250a19541a04195809180913040989285954350929052 box17503_15_gram2708_run16_eq (box17503_15_gram2708_run24_eq)))

def box17503_15_gram2708 : Tree 11 := .close 28 0x905250a19541a0419580918091304098928595435092905254a1438182a095a853a892a851a890a850a8a2859285a94384a1a381a08182a0
private theorem box17503_15_gram2708_checked : box17503_15_gram2708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2707_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2708_run (by decide +kernel)

private def box17503_15_gram2709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2707_right.bind (run row17503Orientation.signs 8 0xa84084104098905290a89285a943954354a14381405182a095a853a851a850a8a28584a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2709_run0 : Option (Grid 11) := box17503_15_gram2709_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2709_run0_eq : (box17503_15_gram2707_right.bind (run row17503Orientation.signs 8 0xa84084104098905290a89285a943954354a14381405182a095a853a851a850a8a28584a1a381a08182a0)) = box17503_15_gram2709_run0 := by decide +kernel

private def box17503_15_gram2709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2709_run0.bind (run row17503Orientation.signs 8 0xa84084104098905290a89285a943954354a14381405182a095a8))).map Grid.toRows)
private def box17503_15_gram2709_run8 : Option (Grid 11) := box17503_15_gram2709_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2709_run8_eq : (box17503_15_gram2709_run0.bind (run row17503Orientation.signs 8 0xa84084104098905290a89285a943954354a14381405182a095a8)) = box17503_15_gram2709_run8 := by decide +kernel

private def box17503_15_gram2709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2709_run8.bind (run row17503Orientation.signs 5 0xa84084104098905290a8))).map Grid.toRows)
private def box17503_15_gram2709_run16 : Option (Grid 11) := box17503_15_gram2709_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2709_run16_eq : (box17503_15_gram2709_run8.bind (run row17503Orientation.signs 5 0xa84084104098905290a8)) = box17503_15_gram2709_run16 := by decide +kernel

private theorem box17503_15_gram2709_run : box17503_15_gram2707_right.bind (run row17503Orientation.signs 21 0xa84084104098905290a89285a943954354a14381405182a095a853a851a850a8a28584a1a381a08182a0) = box17503_15_gram2709_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa84084104098905290a89285a943954354a14381405182a095a853a851a850a8a28584a1a381a08182a0 box17503_15_gram2709_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa84084104098905290a89285a943954354a14381405182a095a8 box17503_15_gram2709_run8_eq (box17503_15_gram2709_run16_eq))

def box17503_15_gram2709 : Tree 11 := .close 21 0xa84084104098905290a89285a943954354a14381405182a095a853a851a850a8a28584a1a381a08182a0
private theorem box17503_15_gram2709_checked : box17503_15_gram2709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2707_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2709_run (by decide +kernel)

def box17503_15_gram2707 : Tree 11 := .split 32 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954382a0a28582a0a28551a454a182a0a28582a0a25193a851a4a94354a1438153a851a884a1a381a081 8 10 (-23055288560168) box17503_15_gram2708 box17503_15_gram2709
private theorem box17503_15_gram2707_checked : box17503_15_gram2707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2706_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2707_run box17503_15_gram2707_left_eq box17503_15_gram2707_right_eq box17503_15_gram2708_checked box17503_15_gram2709_checked

private def box17503_15_gram2710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2706_right.bind (run row17503Orientation.signs 8 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a28551a4954354a182a0a28582a0a28582a0a28582a0a251213051a4325454a1425190a851a4a94354a1438193a853a851a850a851a4a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2710_run0 : Option (Grid 11) := box17503_15_gram2710_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2710_run0_eq : (box17503_15_gram2706_right.bind (run row17503Orientation.signs 8 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a28551a4954354a182a0a28582a0a28582a0a28582a0a251213051a4325454a1425190a851a4a94354a1438193a853a851a850a851a4a94384a154a140a1a381a081)) = box17503_15_gram2710_run0 := by decide +kernel

private def box17503_15_gram2710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2710_run0.bind (run row17503Orientation.signs 8 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a28551a4954354a182a0a28582a0a28582a0a28582a0a251213051a4325454a1425190a851a4a94354a1438193a853a851a8))).map Grid.toRows)
private def box17503_15_gram2710_run8 : Option (Grid 11) := box17503_15_gram2710_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2710_run8_eq : (box17503_15_gram2710_run0.bind (run row17503Orientation.signs 8 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a28551a4954354a182a0a28582a0a28582a0a28582a0a251213051a4325454a1425190a851a4a94354a1438193a853a851a8)) = box17503_15_gram2710_run8 := by decide +kernel

private def box17503_15_gram2710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2710_run8.bind (run row17503Orientation.signs 8 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a28551a4954354a182a0a28582a0a28582a0a28582a0a251213051a4325454a14251))).map Grid.toRows)
private def box17503_15_gram2710_run16 : Option (Grid 11) := box17503_15_gram2710_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2710_run16_eq : (box17503_15_gram2710_run8.bind (run row17503Orientation.signs 8 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a28551a4954354a182a0a28582a0a28582a0a28582a0a251213051a4325454a14251)) = box17503_15_gram2710_run16 := by decide +kernel

private def box17503_15_gram2710_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2710_run16.bind (run row17503Orientation.signs 8 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a28551a4954354a182a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2710_run24 : Option (Grid 11) := box17503_15_gram2710_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2710_run24_eq : (box17503_15_gram2710_run16.bind (run row17503Orientation.signs 8 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a28551a4954354a182a0a28582a0a28582a0)) = box17503_15_gram2710_run24 := by decide +kernel

private def box17503_15_gram2710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2710_run24.bind (run row17503Orientation.signs 8 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a285))).map Grid.toRows)
private def box17503_15_gram2710_run32 : Option (Grid 11) := box17503_15_gram2710_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2710_run32_eq : (box17503_15_gram2710_run24.bind (run row17503Orientation.signs 8 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a285)) = box17503_15_gram2710_run32 := by decide +kernel

private def box17503_15_gram2710_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2710_run32.bind (run row17503Orientation.signs 8 0x93a890a892859184a943954390524381849092859052))).map Grid.toRows)
private def box17503_15_gram2710_run40 : Option (Grid 11) := box17503_15_gram2710_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2710_run40_eq : (box17503_15_gram2710_run32.bind (run row17503Orientation.signs 8 0x93a890a892859184a943954390524381849092859052)) = box17503_15_gram2710_run40 := by decide +kernel

private def box17503_15_gram2710_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2710_run40.bind (run row17503Orientation.signs 3 0x93a890a89285))).map Grid.toRows)
private def box17503_15_gram2710_run48 : Option (Grid 11) := box17503_15_gram2710_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2710_run48_eq : (box17503_15_gram2710_run40.bind (run row17503Orientation.signs 3 0x93a890a89285)) = box17503_15_gram2710_run48 := by decide +kernel

private theorem box17503_15_gram2710_run : box17503_15_gram2706_right.bind (run row17503Orientation.signs 51 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a28551a4954354a182a0a28582a0a28582a0a28582a0a251213051a4325454a1425190a851a4a94354a1438193a853a851a850a851a4a94384a154a140a1a381a081) = box17503_15_gram2710_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a28551a4954354a182a0a28582a0a28582a0a28582a0a251213051a4325454a1425190a851a4a94354a1438193a853a851a850a851a4a94384a154a140a1a381a081 box17503_15_gram2710_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a28551a4954354a182a0a28582a0a28582a0a28582a0a251213051a4325454a1425190a851a4a94354a1438193a853a851a8 box17503_15_gram2710_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a28551a4954354a182a0a28582a0a28582a0a28582a0a251213051a4325454a14251 box17503_15_gram2710_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a28551a4954354a182a0a28582a0a28582a0 box17503_15_gram2710_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a285 box17503_15_gram2710_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x93a890a892859184a943954390524381849092859052 box17503_15_gram2710_run40_eq (box17503_15_gram2710_run48_eq))))))

private def box17503_15_gram2710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2710_run48 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2710_left : Option (Grid 11) := box17503_15_gram2710_leftRows.map Grid.ofRows
private theorem box17503_15_gram2710_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2710_run48 0 0 8 10 (-23055288560168) false = box17503_15_gram2710_left := by decide +kernel

private def box17503_15_gram2710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2710_run48 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2710_right : Option (Grid 11) := box17503_15_gram2710_rightRows.map Grid.ofRows
private theorem box17503_15_gram2710_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2710_run48 0 0 8 10 (-23055288560168) true = box17503_15_gram2710_right := by decide +kernel

private def box17503_15_gram2711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2710_left.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a9809180215051a890a850a84098a28592859184a943905284a1a381a081954191809130))).map Grid.toRows)
private def box17503_15_gram2711_run0 : Option (Grid 11) := box17503_15_gram2711_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2711_run0_eq : (box17503_15_gram2710_left.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a9809180215051a890a850a84098a28592859184a943905284a1a381a081954191809130)) = box17503_15_gram2711_run0 := by decide +kernel

private def box17503_15_gram2711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2711_run0.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a9809180215051a890a850a84098a28592859184))).map Grid.toRows)
private def box17503_15_gram2711_run8 : Option (Grid 11) := box17503_15_gram2711_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2711_run8_eq : (box17503_15_gram2711_run0.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a9809180215051a890a850a84098a28592859184)) = box17503_15_gram2711_run8 := by decide +kernel

private def box17503_15_gram2711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2711_run8.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a9809180))).map Grid.toRows)
private def box17503_15_gram2711_run16 : Option (Grid 11) := box17503_15_gram2711_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2711_run16_eq : (box17503_15_gram2711_run8.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a290a9809180)) = box17503_15_gram2711_run16 := by decide +kernel

private def box17503_15_gram2711_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2711_run16.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_15_gram2711_run24 : Option (Grid 11) := box17503_15_gram2711_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2711_run24_eq : (box17503_15_gram2711_run16.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_15_gram2711_run24 := by decide +kernel

private theorem box17503_15_gram2711_run : box17503_15_gram2710_left.bind (run row17503Orientation.signs 26 0x905292a150a1a251a9419541a041a290a9809180215051a890a850a84098a28592859184a943905284a1a381a081954191809130) = box17503_15_gram2711_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905292a150a1a251a9419541a041a290a9809180215051a890a850a84098a28592859184a943905284a1a381a081954191809130 box17503_15_gram2711_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a150a1a251a9419541a041a290a9809180215051a890a850a84098a28592859184 box17503_15_gram2711_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a150a1a251a9419541a041a290a9809180 box17503_15_gram2711_run16_eq (box17503_15_gram2711_run24_eq)))

def box17503_15_gram2711 : Tree 11 := .close 26 0x905292a150a1a251a9419541a041a290a9809180215051a890a850a84098a28592859184a943905284a1a381a081954191809130
private theorem box17503_15_gram2711_checked : box17503_15_gram2711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2710_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2711_run (by decide +kernel)

private def box17503_15_gram2712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2710_right.bind (run row17503Orientation.signs 8 0x9052504190a840989285a943905284a1a381a081954182a091809130))).map Grid.toRows)
private def box17503_15_gram2712_run0 : Option (Grid 11) := box17503_15_gram2712_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2712_run0_eq : (box17503_15_gram2710_right.bind (run row17503Orientation.signs 8 0x9052504190a840989285a943905284a1a381a081954182a091809130)) = box17503_15_gram2712_run0 := by decide +kernel

private def box17503_15_gram2712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2712_run0.bind (run row17503Orientation.signs 6 0x9052504190a840989285a943))).map Grid.toRows)
private def box17503_15_gram2712_run8 : Option (Grid 11) := box17503_15_gram2712_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2712_run8_eq : (box17503_15_gram2712_run0.bind (run row17503Orientation.signs 6 0x9052504190a840989285a943)) = box17503_15_gram2712_run8 := by decide +kernel

private theorem box17503_15_gram2712_run : box17503_15_gram2710_right.bind (run row17503Orientation.signs 14 0x9052504190a840989285a943905284a1a381a081954182a091809130) = box17503_15_gram2712_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9052504190a840989285a943905284a1a381a081954182a091809130 box17503_15_gram2712_run0_eq (box17503_15_gram2712_run8_eq)

def box17503_15_gram2712 : Tree 11 := .close 14 0x9052504190a840989285a943905284a1a381a081954182a091809130
private theorem box17503_15_gram2712_checked : box17503_15_gram2712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2710_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2712_run (by decide +kernel)

def box17503_15_gram2710 : Tree 11 := .split 51 0x93a890a892859184a94395439052438184909285905282a0a285928582a0a285508182a0a28551a4954354a182a0a28582a0a28582a0a28582a0a251213051a4325454a1425190a851a4a94354a1438193a853a851a850a851a4a94384a154a140a1a381a081 8 10 (-23055288560168) box17503_15_gram2711 box17503_15_gram2712
private theorem box17503_15_gram2710_checked : box17503_15_gram2710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2706_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2710_run box17503_15_gram2710_left_eq box17503_15_gram2710_right_eq box17503_15_gram2711_checked box17503_15_gram2712_checked

def box17503_15_gram2706 : Tree 11 := .split 9 0xa9819381438190319184918384a150818031 1 10 (170398973878328) box17503_15_gram2707 box17503_15_gram2710
private theorem box17503_15_gram2706_checked : box17503_15_gram2706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2705_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2706_run box17503_15_gram2706_left_eq box17503_15_gram2706_right_eq box17503_15_gram2707_checked box17503_15_gram2710_checked

private def box17503_15_gram2713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2705_right.bind (run row17503Orientation.signs 8 0x21505081503193a851a454a14381a941903191a851a891a4a38193818031))).map Grid.toRows)
private def box17503_15_gram2713_run0 : Option (Grid 11) := box17503_15_gram2713_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2713_run0_eq : (box17503_15_gram2705_right.bind (run row17503Orientation.signs 8 0x21505081503193a851a454a14381a941903191a851a891a4a38193818031)) = box17503_15_gram2713_run0 := by decide +kernel

private def box17503_15_gram2713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2713_run0.bind (run row17503Orientation.signs 7 0x21505081503193a851a454a14381))).map Grid.toRows)
private def box17503_15_gram2713_run8 : Option (Grid 11) := box17503_15_gram2713_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2713_run8_eq : (box17503_15_gram2713_run0.bind (run row17503Orientation.signs 7 0x21505081503193a851a454a14381)) = box17503_15_gram2713_run8 := by decide +kernel

private theorem box17503_15_gram2713_run : box17503_15_gram2705_right.bind (run row17503Orientation.signs 15 0x21505081503193a851a454a14381a941903191a851a891a4a38193818031) = box17503_15_gram2713_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21505081503193a851a454a14381a941903191a851a891a4a38193818031 box17503_15_gram2713_run0_eq (box17503_15_gram2713_run8_eq)

private def box17503_15_gram2713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2713_run8 0 0 1 10 (170398973878328) false).map Grid.toRows)
private def box17503_15_gram2713_left : Option (Grid 11) := box17503_15_gram2713_leftRows.map Grid.ofRows
private theorem box17503_15_gram2713_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2713_run8 0 0 1 10 (170398973878328) false = box17503_15_gram2713_left := by decide +kernel

private def box17503_15_gram2713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2713_run8 0 0 1 10 (170398973878328) true).map Grid.toRows)
private def box17503_15_gram2713_right : Option (Grid 11) := box17503_15_gram2713_rightRows.map Grid.ofRows
private theorem box17503_15_gram2713_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2713_run8 0 0 1 10 (170398973878328) true = box17503_15_gram2713_right := by decide +kernel

private def box17503_15_gram2714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2713_left.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a8409890525081928551a49183a943954354a153814381503182a093a851a851a4a94384a154a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram2714_run0 : Option (Grid 11) := box17503_15_gram2714_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2714_run0_eq : (box17503_15_gram2713_left.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a8409890525081928551a49183a943954354a153814381503182a093a851a851a4a94384a154a1a381a081a251)) = box17503_15_gram2714_run0 := by decide +kernel

private def box17503_15_gram2714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2714_run0.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a8409890525081928551a49183a943954354a153814381503182a093a8))).map Grid.toRows)
private def box17503_15_gram2714_run8 : Option (Grid 11) := box17503_15_gram2714_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2714_run8_eq : (box17503_15_gram2714_run0.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a8409890525081928551a49183a943954354a153814381503182a093a8)) = box17503_15_gram2714_run8 := by decide +kernel

private def box17503_15_gram2714_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2714_run8.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a8409890525081928551a49183))).map Grid.toRows)
private def box17503_15_gram2714_run16 : Option (Grid 11) := box17503_15_gram2714_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2714_run16_eq : (box17503_15_gram2714_run8.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a8409890525081928551a49183)) = box17503_15_gram2714_run16 := by decide +kernel

private def box17503_15_gram2714_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2714_run16.bind (run row17503Orientation.signs 5 0x905250a19541a0419180))).map Grid.toRows)
private def box17503_15_gram2714_run24 : Option (Grid 11) := box17503_15_gram2714_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2714_run24_eq : (box17503_15_gram2714_run16.bind (run row17503Orientation.signs 5 0x905250a19541a0419180)) = box17503_15_gram2714_run24 := by decide +kernel

private theorem box17503_15_gram2714_run : box17503_15_gram2713_left.bind (run row17503Orientation.signs 29 0x905250a19541a041918091a890a8409890525081928551a49183a943954354a153814381503182a093a851a851a4a94384a154a1a381a081a251) = box17503_15_gram2714_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x905250a19541a041918091a890a8409890525081928551a49183a943954354a153814381503182a093a851a851a4a94384a154a1a381a081a251 box17503_15_gram2714_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x905250a19541a041918091a890a8409890525081928551a49183a943954354a153814381503182a093a8 box17503_15_gram2714_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x905250a19541a041918091a890a8409890525081928551a49183 box17503_15_gram2714_run16_eq (box17503_15_gram2714_run24_eq)))

def box17503_15_gram2714 : Tree 11 := .close 29 0x905250a19541a041918091a890a8409890525081928551a49183a943954354a153814381503182a093a851a851a4a94384a154a1a381a081a251
private theorem box17503_15_gram2714_checked : box17503_15_gram2714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2713_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2714_run (by decide +kernel)

private def box17503_15_gram2715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2713_right.bind (run row17503Orientation.signs 8 0x9052508192515031215095a891a890a851a492a3a943954354a15381438150818451a25193a851a851a4a94354a1a381a081))).map Grid.toRows)
private def box17503_15_gram2715_run0 : Option (Grid 11) := box17503_15_gram2715_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2715_run0_eq : (box17503_15_gram2713_right.bind (run row17503Orientation.signs 8 0x9052508192515031215095a891a890a851a492a3a943954354a15381438150818451a25193a851a851a4a94354a1a381a081)) = box17503_15_gram2715_run0 := by decide +kernel

private def box17503_15_gram2715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2715_run0.bind (run row17503Orientation.signs 8 0x9052508192515031215095a891a890a851a492a3a943954354a15381438150818451))).map Grid.toRows)
private def box17503_15_gram2715_run8 : Option (Grid 11) := box17503_15_gram2715_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2715_run8_eq : (box17503_15_gram2715_run0.bind (run row17503Orientation.signs 8 0x9052508192515031215095a891a890a851a492a3a943954354a15381438150818451)) = box17503_15_gram2715_run8 := by decide +kernel

private def box17503_15_gram2715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2715_run8.bind (run row17503Orientation.signs 8 0x9052508192515031215095a891a890a851a4))).map Grid.toRows)
private def box17503_15_gram2715_run16 : Option (Grid 11) := box17503_15_gram2715_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2715_run16_eq : (box17503_15_gram2715_run8.bind (run row17503Orientation.signs 8 0x9052508192515031215095a891a890a851a4)) = box17503_15_gram2715_run16 := by decide +kernel

private def box17503_15_gram2715_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2715_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_15_gram2715_run24 : Option (Grid 11) := box17503_15_gram2715_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2715_run24_eq : (box17503_15_gram2715_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_15_gram2715_run24 := by decide +kernel

private theorem box17503_15_gram2715_run : box17503_15_gram2713_right.bind (run row17503Orientation.signs 25 0x9052508192515031215095a891a890a851a492a3a943954354a15381438150818451a25193a851a851a4a94354a1a381a081) = box17503_15_gram2715_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9052508192515031215095a891a890a851a492a3a943954354a15381438150818451a25193a851a851a4a94354a1a381a081 box17503_15_gram2715_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9052508192515031215095a891a890a851a492a3a943954354a15381438150818451 box17503_15_gram2715_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9052508192515031215095a891a890a851a4 box17503_15_gram2715_run16_eq (box17503_15_gram2715_run24_eq)))

def box17503_15_gram2715 : Tree 11 := .close 25 0x9052508192515031215095a891a890a851a492a3a943954354a15381438150818451a25193a851a851a4a94354a1a381a081
private theorem box17503_15_gram2715_checked : box17503_15_gram2715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2713_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2715_run (by decide +kernel)

def box17503_15_gram2713 : Tree 11 := .split 15 0x21505081503193a851a454a14381a941903191a851a891a4a38193818031 1 10 (170398973878328) box17503_15_gram2714 box17503_15_gram2715
private theorem box17503_15_gram2713_checked : box17503_15_gram2713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2705_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2713_run box17503_15_gram2713_left_eq box17503_15_gram2713_right_eq box17503_15_gram2714_checked box17503_15_gram2715_checked

def box17503_15_gram2705 : Tree 11 := .split 3 0x51a495a8a285 1 8 (165292165390749) box17503_15_gram2706 box17503_15_gram2713
private theorem box17503_15_gram2705_checked : box17503_15_gram2705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2704_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2705_run box17503_15_gram2705_left_eq box17503_15_gram2705_right_eq box17503_15_gram2706_checked box17503_15_gram2713_checked

private def box17503_15_gram2716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2704_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a453a851a8a285918484a1))).map Grid.toRows)
private def box17503_15_gram2716_run0 : Option (Grid 11) := box17503_15_gram2716_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2716_run0_eq : (box17503_15_gram2704_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a453a851a8a285918484a1)) = box17503_15_gram2716_run0 := by decide +kernel

private def box17503_15_gram2716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2716_run0.bind (run row17503Orientation.signs 2 0x51a454a1))).map Grid.toRows)
private def box17503_15_gram2716_run8 : Option (Grid 11) := box17503_15_gram2716_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2716_run8_eq : (box17503_15_gram2716_run0.bind (run row17503Orientation.signs 2 0x51a454a1)) = box17503_15_gram2716_run8 := by decide +kernel

private theorem box17503_15_gram2716_run : box17503_15_gram2704_right.bind (run row17503Orientation.signs 10 0x51a454a151a454a151a453a851a8a285918484a1) = box17503_15_gram2716_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a454a151a454a151a453a851a8a285918484a1 box17503_15_gram2716_run0_eq (box17503_15_gram2716_run8_eq)

private def box17503_15_gram2716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2716_run8 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2716_left : Option (Grid 11) := box17503_15_gram2716_leftRows.map Grid.ofRows
private theorem box17503_15_gram2716_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2716_run8 0 0 1 8 (165292165390749) false = box17503_15_gram2716_left := by decide +kernel

private def box17503_15_gram2716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2716_run8 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2716_right : Option (Grid 11) := box17503_15_gram2716_rightRows.map Grid.ofRows
private theorem box17503_15_gram2716_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2716_run8 0 0 1 8 (165292165390749) true = box17503_15_gram2716_right := by decide +kernel

private def box17503_15_gram2717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2716_left.bind (run row17503Orientation.signs 8 0x9081a941213091843254918384a19381a08142518031))).map Grid.toRows)
private def box17503_15_gram2717_run0 : Option (Grid 11) := box17503_15_gram2717_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2717_run0_eq : (box17503_15_gram2716_left.bind (run row17503Orientation.signs 8 0x9081a941213091843254918384a19381a08142518031)) = box17503_15_gram2717_run0 := by decide +kernel

private def box17503_15_gram2717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2717_run0.bind (run row17503Orientation.signs 3 0x9081a9412130))).map Grid.toRows)
private def box17503_15_gram2717_run8 : Option (Grid 11) := box17503_15_gram2717_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2717_run8_eq : (box17503_15_gram2717_run0.bind (run row17503Orientation.signs 3 0x9081a9412130)) = box17503_15_gram2717_run8 := by decide +kernel

private theorem box17503_15_gram2717_run : box17503_15_gram2716_left.bind (run row17503Orientation.signs 11 0x9081a941213091843254918384a19381a08142518031) = box17503_15_gram2717_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9081a941213091843254918384a19381a08142518031 box17503_15_gram2717_run0_eq (box17503_15_gram2717_run8_eq)

private def box17503_15_gram2717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2717_run8 0 0 1 10 (170398973878328) false).map Grid.toRows)
private def box17503_15_gram2717_left : Option (Grid 11) := box17503_15_gram2717_leftRows.map Grid.ofRows
private theorem box17503_15_gram2717_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2717_run8 0 0 1 10 (170398973878328) false = box17503_15_gram2717_left := by decide +kernel

private def box17503_15_gram2717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2717_run8 0 0 1 10 (170398973878328) true).map Grid.toRows)
private def box17503_15_gram2717_right : Option (Grid 11) := box17503_15_gram2717_rightRows.map Grid.ofRows
private theorem box17503_15_gram2717_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2717_run8 0 0 1 10 (170398973878328) true = box17503_15_gram2717_right := by decide +kernel

private def box17503_15_gram2718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2717_left.bind (run row17503Orientation.signs 8 0x8094906290a892856054a94354a1958143816571405182a075a893a851a850a851a4918487a384a154a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram2718_run0 : Option (Grid 11) := box17503_15_gram2718_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2718_run0_eq : (box17503_15_gram2717_left.bind (run row17503Orientation.signs 8 0x8094906290a892856054a94354a1958143816571405182a075a893a851a850a851a4918487a384a154a1a381a081a251)) = box17503_15_gram2718_run0 := by decide +kernel

private def box17503_15_gram2718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2718_run0.bind (run row17503Orientation.signs 8 0x8094906290a892856054a94354a1958143816571405182a075a893a851a850a8))).map Grid.toRows)
private def box17503_15_gram2718_run8 : Option (Grid 11) := box17503_15_gram2718_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2718_run8_eq : (box17503_15_gram2718_run0.bind (run row17503Orientation.signs 8 0x8094906290a892856054a94354a1958143816571405182a075a893a851a850a8)) = box17503_15_gram2718_run8 := by decide +kernel

private def box17503_15_gram2718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2718_run8.bind (run row17503Orientation.signs 8 0x8094906290a892856054a94354a19581))).map Grid.toRows)
private def box17503_15_gram2718_run16 : Option (Grid 11) := box17503_15_gram2718_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2718_run16_eq : (box17503_15_gram2718_run8.bind (run row17503Orientation.signs 8 0x8094906290a892856054a94354a19581)) = box17503_15_gram2718_run16 := by decide +kernel

private theorem box17503_15_gram2718_run : box17503_15_gram2717_left.bind (run row17503Orientation.signs 24 0x8094906290a892856054a94354a1958143816571405182a075a893a851a850a851a4918487a384a154a1a381a081a251) = box17503_15_gram2718_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094906290a892856054a94354a1958143816571405182a075a893a851a850a851a4918487a384a154a1a381a081a251 box17503_15_gram2718_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094906290a892856054a94354a1958143816571405182a075a893a851a850a8 box17503_15_gram2718_run8_eq (box17503_15_gram2718_run16_eq))

def box17503_15_gram2718 : Tree 11 := .close 24 0x8094906290a892856054a94354a1958143816571405182a075a893a851a850a851a4918487a384a154a1a381a081a251
private theorem box17503_15_gram2718_checked : box17503_15_gram2718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2717_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2718_run (by decide +kernel)

private def box17503_15_gram2719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2717_right.bind (run row17503Orientation.signs 8 0x409390624351405193a890a8928551a46054a943954354a15381438150816571405182a075a893a851a850a851a487a154a1a381a251a041))).map Grid.toRows)
private def box17503_15_gram2719_run0 : Option (Grid 11) := box17503_15_gram2719_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2719_run0_eq : (box17503_15_gram2717_right.bind (run row17503Orientation.signs 8 0x409390624351405193a890a8928551a46054a943954354a15381438150816571405182a075a893a851a850a851a487a154a1a381a251a041)) = box17503_15_gram2719_run0 := by decide +kernel

private def box17503_15_gram2719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2719_run0.bind (run row17503Orientation.signs 8 0x409390624351405193a890a8928551a46054a943954354a15381438150816571405182a075a893a8))).map Grid.toRows)
private def box17503_15_gram2719_run8 : Option (Grid 11) := box17503_15_gram2719_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2719_run8_eq : (box17503_15_gram2719_run0.bind (run row17503Orientation.signs 8 0x409390624351405193a890a8928551a46054a943954354a15381438150816571405182a075a893a8)) = box17503_15_gram2719_run8 := by decide +kernel

private def box17503_15_gram2719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2719_run8.bind (run row17503Orientation.signs 8 0x409390624351405193a890a8928551a46054a943954354a1))).map Grid.toRows)
private def box17503_15_gram2719_run16 : Option (Grid 11) := box17503_15_gram2719_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2719_run16_eq : (box17503_15_gram2719_run8.bind (run row17503Orientation.signs 8 0x409390624351405193a890a8928551a46054a943954354a1)) = box17503_15_gram2719_run16 := by decide +kernel

private def box17503_15_gram2719_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2719_run16.bind (run row17503Orientation.signs 4 0x4093906243514051))).map Grid.toRows)
private def box17503_15_gram2719_run24 : Option (Grid 11) := box17503_15_gram2719_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2719_run24_eq : (box17503_15_gram2719_run16.bind (run row17503Orientation.signs 4 0x4093906243514051)) = box17503_15_gram2719_run24 := by decide +kernel

private theorem box17503_15_gram2719_run : box17503_15_gram2717_right.bind (run row17503Orientation.signs 28 0x409390624351405193a890a8928551a46054a943954354a15381438150816571405182a075a893a851a850a851a487a154a1a381a251a041) = box17503_15_gram2719_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x409390624351405193a890a8928551a46054a943954354a15381438150816571405182a075a893a851a850a851a487a154a1a381a251a041 box17503_15_gram2719_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x409390624351405193a890a8928551a46054a943954354a15381438150816571405182a075a893a8 box17503_15_gram2719_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x409390624351405193a890a8928551a46054a943954354a1 box17503_15_gram2719_run16_eq (box17503_15_gram2719_run24_eq)))

def box17503_15_gram2719 : Tree 11 := .close 28 0x409390624351405193a890a8928551a46054a943954354a15381438150816571405182a075a893a851a850a851a487a154a1a381a251a041
private theorem box17503_15_gram2719_checked : box17503_15_gram2719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2717_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2719_run (by decide +kernel)

def box17503_15_gram2717 : Tree 11 := .split 11 0x9081a941213091843254918384a19381a08142518031 1 10 (170398973878328) box17503_15_gram2718 box17503_15_gram2719
private theorem box17503_15_gram2717_checked : box17503_15_gram2717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2716_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2717_run box17503_15_gram2717_left_eq box17503_15_gram2717_right_eq box17503_15_gram2718_checked box17503_15_gram2719_checked

private def box17503_15_gram2720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2716_right.bind (run row17503Orientation.signs 8 0x8094906284a14051503192a882a59285a1546054a943954354a15381438165718451a2514051a941215075a893a851a850a882a5918387a184a1a981a3819381a0815081a2518031))).map Grid.toRows)
private def box17503_15_gram2720_run0 : Option (Grid 11) := box17503_15_gram2720_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2720_run0_eq : (box17503_15_gram2716_right.bind (run row17503Orientation.signs 8 0x8094906284a14051503192a882a59285a1546054a943954354a15381438165718451a2514051a941215075a893a851a850a882a5918387a184a1a981a3819381a0815081a2518031)) = box17503_15_gram2720_run0 := by decide +kernel

private def box17503_15_gram2720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2720_run0.bind (run row17503Orientation.signs 8 0x8094906284a14051503192a882a59285a1546054a943954354a15381438165718451a2514051a941215075a893a851a850a882a5918387a1))).map Grid.toRows)
private def box17503_15_gram2720_run8 : Option (Grid 11) := box17503_15_gram2720_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2720_run8_eq : (box17503_15_gram2720_run0.bind (run row17503Orientation.signs 8 0x8094906284a14051503192a882a59285a1546054a943954354a15381438165718451a2514051a941215075a893a851a850a882a5918387a1)) = box17503_15_gram2720_run8 := by decide +kernel

private def box17503_15_gram2720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2720_run8.bind (run row17503Orientation.signs 8 0x8094906284a14051503192a882a59285a1546054a943954354a15381438165718451a2514051a941))).map Grid.toRows)
private def box17503_15_gram2720_run16 : Option (Grid 11) := box17503_15_gram2720_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2720_run16_eq : (box17503_15_gram2720_run8.bind (run row17503Orientation.signs 8 0x8094906284a14051503192a882a59285a1546054a943954354a15381438165718451a2514051a941)) = box17503_15_gram2720_run16 := by decide +kernel

private def box17503_15_gram2720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2720_run16.bind (run row17503Orientation.signs 8 0x8094906284a14051503192a882a59285a1546054a9439543))).map Grid.toRows)
private def box17503_15_gram2720_run24 : Option (Grid 11) := box17503_15_gram2720_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2720_run24_eq : (box17503_15_gram2720_run16.bind (run row17503Orientation.signs 8 0x8094906284a14051503192a882a59285a1546054a9439543)) = box17503_15_gram2720_run24 := by decide +kernel

private def box17503_15_gram2720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2720_run24.bind (run row17503Orientation.signs 4 0x8094906284a14051))).map Grid.toRows)
private def box17503_15_gram2720_run32 : Option (Grid 11) := box17503_15_gram2720_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2720_run32_eq : (box17503_15_gram2720_run24.bind (run row17503Orientation.signs 4 0x8094906284a14051)) = box17503_15_gram2720_run32 := by decide +kernel

private theorem box17503_15_gram2720_run : box17503_15_gram2716_right.bind (run row17503Orientation.signs 36 0x8094906284a14051503192a882a59285a1546054a943954354a15381438165718451a2514051a941215075a893a851a850a882a5918387a184a1a981a3819381a0815081a2518031) = box17503_15_gram2720_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x8094906284a14051503192a882a59285a1546054a943954354a15381438165718451a2514051a941215075a893a851a850a882a5918387a184a1a981a3819381a0815081a2518031 box17503_15_gram2720_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x8094906284a14051503192a882a59285a1546054a943954354a15381438165718451a2514051a941215075a893a851a850a882a5918387a1 box17503_15_gram2720_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x8094906284a14051503192a882a59285a1546054a943954354a15381438165718451a2514051a941 box17503_15_gram2720_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x8094906284a14051503192a882a59285a1546054a9439543 box17503_15_gram2720_run24_eq (box17503_15_gram2720_run32_eq))))

def box17503_15_gram2720 : Tree 11 := .close 36 0x8094906284a14051503192a882a59285a1546054a943954354a15381438165718451a2514051a941215075a893a851a850a882a5918387a184a1a981a3819381a0815081a2518031
private theorem box17503_15_gram2720_checked : box17503_15_gram2720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2716_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2720_run (by decide +kernel)

def box17503_15_gram2716 : Tree 11 := .split 10 0x51a454a151a454a151a453a851a8a285918484a1 1 8 (165292165390749) box17503_15_gram2717 box17503_15_gram2720
private theorem box17503_15_gram2716_checked : box17503_15_gram2716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2704_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2716_run box17503_15_gram2716_left_eq box17503_15_gram2716_right_eq box17503_15_gram2717_checked box17503_15_gram2720_checked

def box17503_15_gram2704 : Tree 11 := .split 0 0x0 8 10 (-16915968338578) box17503_15_gram2705 box17503_15_gram2716
theorem box17503_15_gram2704_checked : box17503_15_gram2704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2678_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2704_run box17503_15_gram2704_left_eq box17503_15_gram2704_right_eq box17503_15_gram2705_checked box17503_15_gram2716_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
