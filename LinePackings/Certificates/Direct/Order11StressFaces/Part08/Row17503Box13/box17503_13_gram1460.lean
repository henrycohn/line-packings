module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1459_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_13_gram1460_run0 : Option (Grid 11) := box17503_13_gram1460_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1460_run0_eq : (box17503_13_gram1459_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_13_gram1460_run0 := by decide +kernel

private theorem box17503_13_gram1460_run : box17503_13_gram1459_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_13_gram1460_run0 :=
  box17503_13_gram1460_run0_eq

private def box17503_13_gram1460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1460_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram1460_left : Option (Grid 11) := box17503_13_gram1460_leftRows.map Grid.ofRows
private theorem box17503_13_gram1460_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1460_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram1460_left := by decide +kernel

private def box17503_13_gram1460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1460_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram1460_right : Option (Grid 11) := box17503_13_gram1460_rightRows.map Grid.ofRows
private theorem box17503_13_gram1460_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1460_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram1460_right := by decide +kernel

private theorem box17503_13_gram1461_run : box17503_13_gram1460_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1460_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1460_left

private def box17503_13_gram1461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1460_left 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1461_left : Option (Grid 11) := box17503_13_gram1461_leftRows.map Grid.ofRows
private theorem box17503_13_gram1461_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1460_left 0 0 1 10 (113591201807175) false = box17503_13_gram1461_left := by decide +kernel

private def box17503_13_gram1461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1460_left 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1461_right : Option (Grid 11) := box17503_13_gram1461_rightRows.map Grid.ofRows
private theorem box17503_13_gram1461_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1460_left 0 0 1 10 (113591201807175) true = box17503_13_gram1461_right := by decide +kernel

private def box17503_13_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1461_left.bind (run row17503Orientation.signs 8 0x74a17451904187a575a154a14081a25151a8918484a1))).map Grid.toRows)
private def box17503_13_gram1462_run0 : Option (Grid 11) := box17503_13_gram1462_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1462_run0_eq : (box17503_13_gram1461_left.bind (run row17503Orientation.signs 8 0x74a17451904187a575a154a14081a25151a8918484a1)) = box17503_13_gram1462_run0 := by decide +kernel

private def box17503_13_gram1462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1462_run0.bind (run row17503Orientation.signs 3 0x74a174519041))).map Grid.toRows)
private def box17503_13_gram1462_run8 : Option (Grid 11) := box17503_13_gram1462_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1462_run8_eq : (box17503_13_gram1462_run0.bind (run row17503Orientation.signs 3 0x74a174519041)) = box17503_13_gram1462_run8 := by decide +kernel

private theorem box17503_13_gram1462_run : box17503_13_gram1461_left.bind (run row17503Orientation.signs 11 0x74a17451904187a575a154a14081a25151a8918484a1) = box17503_13_gram1462_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x74a17451904187a575a154a14081a25151a8918484a1 box17503_13_gram1462_run0_eq (box17503_13_gram1462_run8_eq)

private def box17503_13_gram1462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1462_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1462_left : Option (Grid 11) := box17503_13_gram1462_leftRows.map Grid.ofRows
private theorem box17503_13_gram1462_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1462_run8 0 0 1 8 (164169362333132) false = box17503_13_gram1462_left := by decide +kernel

private def box17503_13_gram1462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1462_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1462_right : Option (Grid 11) := box17503_13_gram1462_rightRows.map Grid.ofRows
private theorem box17503_13_gram1462_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1462_run8 0 0 1 8 (164169362333132) true = box17503_13_gram1462_right := by decide +kernel

private def box17503_13_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1462_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a09276a2857285954375a197819381438182a075a853a851a850a89184918387a184a1a3819381a08140818031))).map Grid.toRows)
private def box17503_13_gram1463_run0 : Option (Grid 11) := box17503_13_gram1463_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1463_run0_eq : (box17503_13_gram1462_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a09276a2857285954375a197819381438182a075a853a851a850a89184918387a184a1a3819381a08140818031)) = box17503_13_gram1463_run0 := by decide +kernel

private def box17503_13_gram1463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1463_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a09276a2857285954375a197819381438182a075a853a851a850a89184))).map Grid.toRows)
private def box17503_13_gram1463_run8 : Option (Grid 11) := box17503_13_gram1463_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1463_run8_eq : (box17503_13_gram1463_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a09276a2857285954375a197819381438182a075a853a851a850a89184)) = box17503_13_gram1463_run8 := by decide +kernel

private def box17503_13_gram1463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1463_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a09276a2857285954375a19781))).map Grid.toRows)
private def box17503_13_gram1463_run16 : Option (Grid 11) := box17503_13_gram1463_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1463_run16_eq : (box17503_13_gram1463_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a09276a2857285954375a19781)) = box17503_13_gram1463_run16 := by decide +kernel

private def box17503_13_gram1463_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1463_run16.bind (run row17503Orientation.signs 5 0x8094905292a1a9814081))).map Grid.toRows)
private def box17503_13_gram1463_run24 : Option (Grid 11) := box17503_13_gram1463_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1463_run24_eq : (box17503_13_gram1463_run16.bind (run row17503Orientation.signs 5 0x8094905292a1a9814081)) = box17503_13_gram1463_run24 := by decide +kernel

private theorem box17503_13_gram1463_run : box17503_13_gram1462_left.bind (run row17503Orientation.signs 29 0x8094905292a1a981408184a021a09276a2857285954375a197819381438182a075a853a851a850a89184918387a184a1a3819381a08140818031) = box17503_13_gram1463_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8094905292a1a981408184a021a09276a2857285954375a197819381438182a075a853a851a850a89184918387a184a1a3819381a08140818031 box17503_13_gram1463_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905292a1a981408184a021a09276a2857285954375a197819381438182a075a853a851a850a89184 box17503_13_gram1463_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a1a981408184a021a09276a2857285954375a19781 box17503_13_gram1463_run16_eq (box17503_13_gram1463_run24_eq)))

def box17503_13_gram1463 : Tree 11 := .close 29 0x8094905292a1a981408184a021a09276a2857285954375a197819381438182a075a853a851a850a89184918387a184a1a3819381a08140818031
private theorem box17503_13_gram1463_checked : box17503_13_gram1463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1462_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1463_run (by decide +kernel)

private def box17503_13_gram1464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1462_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285905282a0a28592859543938182a0a28591839381425182a0a2859084918375a154a1a98193814381408182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1464_run0 : Option (Grid 11) := box17503_13_gram1464_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1464_run0_eq : (box17503_13_gram1462_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285905282a0a28592859543938182a0a28591839381425182a0a2859084918375a154a1a98193814381408182a053a851a850a89184918384a1a3819381a0818031)) = box17503_13_gram1464_run0 := by decide +kernel

private def box17503_13_gram1464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1464_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285905282a0a28592859543938182a0a28591839381425182a0a2859084918375a154a1a98193814381408182a053a851a8))).map Grid.toRows)
private def box17503_13_gram1464_run8 : Option (Grid 11) := box17503_13_gram1464_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1464_run8_eq : (box17503_13_gram1464_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285905282a0a28592859543938182a0a28591839381425182a0a2859084918375a154a1a98193814381408182a053a851a8)) = box17503_13_gram1464_run8 := by decide +kernel

private def box17503_13_gram1464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1464_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285905282a0a28592859543938182a0a28591839381425182a0a2859084918375a1))).map Grid.toRows)
private def box17503_13_gram1464_run16 : Option (Grid 11) := box17503_13_gram1464_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1464_run16_eq : (box17503_13_gram1464_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285905282a0a28592859543938182a0a28591839381425182a0a2859084918375a1)) = box17503_13_gram1464_run16 := by decide +kernel

private def box17503_13_gram1464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1464_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285905282a0a28592859543938182a0a285))).map Grid.toRows)
private def box17503_13_gram1464_run24 : Option (Grid 11) := box17503_13_gram1464_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1464_run24_eq : (box17503_13_gram1464_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285905282a0a28592859543938182a0a285)) = box17503_13_gram1464_run24 := by decide +kernel

private def box17503_13_gram1464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1464_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285))).map Grid.toRows)
private def box17503_13_gram1464_run32 : Option (Grid 11) := box17503_13_gram1464_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1464_run32_eq : (box17503_13_gram1464_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285)) = box17503_13_gram1464_run32 := by decide +kernel

private def box17503_13_gram1464_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1464_run32.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a29052))).map Grid.toRows)
private def box17503_13_gram1464_run40 : Option (Grid 11) := box17503_13_gram1464_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1464_run40_eq : (box17503_13_gram1464_run32.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a29052)) = box17503_13_gram1464_run40 := by decide +kernel

private def box17503_13_gram1464_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1464_run40.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a921a940214021a9))).map Grid.toRows)
private def box17503_13_gram1464_run48 : Option (Grid 11) := box17503_13_gram1464_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1464_run48_eq : (box17503_13_gram1464_run40.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a921a940214021a9)) = box17503_13_gram1464_run48 := by decide +kernel

private theorem box17503_13_gram1464_run : box17503_13_gram1462_right.bind (run row17503Orientation.signs 56 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285905282a0a28592859543938182a0a28591839381425182a0a2859084918375a154a1a98193814381408182a053a851a850a89184918384a1a3819381a0818031) = box17503_13_gram1464_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285905282a0a28592859543938182a0a28591839381425182a0a2859084918375a154a1a98193814381408182a053a851a850a89184918384a1a3819381a0818031 box17503_13_gram1464_run0_eq (run_from_eq row17503Orientation.signs 8 40 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285905282a0a28592859543938182a0a28591839381425182a0a2859084918375a154a1a98193814381408182a053a851a8 box17503_13_gram1464_run8_eq (run_from_eq row17503Orientation.signs 8 32 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285905282a0a28592859543938182a0a28591839381425182a0a2859084918375a1 box17503_13_gram1464_run16_eq (run_from_eq row17503Orientation.signs 8 24 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285905282a0a28592859543938182a0a285 box17503_13_gram1464_run24_eq (run_from_eq row17503Orientation.signs 8 16 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285 box17503_13_gram1464_run32_eq (run_from_eq row17503Orientation.signs 8 8 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a29052 box17503_13_gram1464_run40_eq (box17503_13_gram1464_run48_eq))))))

def box17503_13_gram1464 : Tree 11 := .close 56 0xa94292a142a1a291a921a940214021a9429840989276a28597a491a290a2905292a142a1725182a021a0a980a940a285905282a0a28592859543938182a0a28591839381425182a0a2859084918375a154a1a98193814381408182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_13_gram1464_checked : box17503_13_gram1464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1462_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1464_run (by decide +kernel)

def box17503_13_gram1462 : Tree 11 := .split 11 0x74a17451904187a575a154a14081a25151a8918484a1 1 8 (164169362333132) box17503_13_gram1463 box17503_13_gram1464
private theorem box17503_13_gram1462_checked : box17503_13_gram1462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1461_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1462_run box17503_13_gram1462_left_eq box17503_13_gram1462_right_eq box17503_13_gram1463_checked box17503_13_gram1464_checked

private def box17503_13_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1461_right.bind (run row17503Orientation.signs 3 0xa25151a851a4))).map Grid.toRows)
private def box17503_13_gram1465_run0 : Option (Grid 11) := box17503_13_gram1465_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1465_run0_eq : (box17503_13_gram1461_right.bind (run row17503Orientation.signs 3 0xa25151a851a4)) = box17503_13_gram1465_run0 := by decide +kernel

private theorem box17503_13_gram1465_run : box17503_13_gram1461_right.bind (run row17503Orientation.signs 3 0xa25151a851a4) = box17503_13_gram1465_run0 :=
  box17503_13_gram1465_run0_eq

private def box17503_13_gram1465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1465_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1465_left : Option (Grid 11) := box17503_13_gram1465_leftRows.map Grid.ofRows
private theorem box17503_13_gram1465_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1465_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1465_left := by decide +kernel

private def box17503_13_gram1465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1465_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1465_right : Option (Grid 11) := box17503_13_gram1465_rightRows.map Grid.ofRows
private theorem box17503_13_gram1465_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1465_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1465_right := by decide +kernel

private def box17503_13_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1465_left.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1466_run0 : Option (Grid 11) := box17503_13_gram1466_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1466_run0_eq : (box17503_13_gram1465_left.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031)) = box17503_13_gram1466_run0 := by decide +kernel

private def box17503_13_gram1466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1466_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a8))).map Grid.toRows)
private def box17503_13_gram1466_run8 : Option (Grid 11) := box17503_13_gram1466_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1466_run8_eq : (box17503_13_gram1466_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a8)) = box17503_13_gram1466_run8 := by decide +kernel

private def box17503_13_gram1466_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1466_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a28590849183))).map Grid.toRows)
private def box17503_13_gram1466_run16 : Option (Grid 11) := box17503_13_gram1466_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1466_run16_eq : (box17503_13_gram1466_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a28590849183)) = box17503_13_gram1466_run16 := by decide +kernel

private def box17503_13_gram1466_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1466_run16.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0))).map Grid.toRows)
private def box17503_13_gram1466_run24 : Option (Grid 11) := box17503_13_gram1466_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1466_run24_eq : (box17503_13_gram1466_run16.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0)) = box17503_13_gram1466_run24 := by decide +kernel

private def box17503_13_gram1466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1466_run24.bind (run row17503Orientation.signs 6 0xa092905292a190a150a1a041))).map Grid.toRows)
private def box17503_13_gram1466_run32 : Option (Grid 11) := box17503_13_gram1466_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1466_run32_eq : (box17503_13_gram1466_run24.bind (run row17503Orientation.signs 6 0xa092905292a190a150a1a041)) = box17503_13_gram1466_run32 := by decide +kernel

private theorem box17503_13_gram1466_run : box17503_13_gram1465_left.bind (run row17503Orientation.signs 38 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031) = box17503_13_gram1466_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031 box17503_13_gram1466_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a8 box17503_13_gram1466_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a28590849183 box17503_13_gram1466_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0 box17503_13_gram1466_run24_eq (box17503_13_gram1466_run32_eq))))

def box17503_13_gram1466 : Tree 11 := .close 38 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031
private theorem box17503_13_gram1466_checked : box17503_13_gram1466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1465_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1466_run (by decide +kernel)

private def box17503_13_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1465_right.bind (run row17503Orientation.signs 8 0x9052a285928582a0a28582a0a28582a0954354a193814381a251903153a891a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1467_run0 : Option (Grid 11) := box17503_13_gram1467_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1467_run0_eq : (box17503_13_gram1465_right.bind (run row17503Orientation.signs 8 0x9052a285928582a0a28582a0a28582a0954354a193814381a251903153a891a851a850a8918484a1a3819381a0818031)) = box17503_13_gram1467_run0 := by decide +kernel

private def box17503_13_gram1467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1467_run0.bind (run row17503Orientation.signs 8 0x9052a285928582a0a28582a0a28582a0954354a193814381a251903153a891a8))).map Grid.toRows)
private def box17503_13_gram1467_run8 : Option (Grid 11) := box17503_13_gram1467_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1467_run8_eq : (box17503_13_gram1467_run0.bind (run row17503Orientation.signs 8 0x9052a285928582a0a28582a0a28582a0954354a193814381a251903153a891a8)) = box17503_13_gram1467_run8 := by decide +kernel

private def box17503_13_gram1467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1467_run8.bind (run row17503Orientation.signs 8 0x9052a285928582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1467_run16 : Option (Grid 11) := box17503_13_gram1467_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1467_run16_eq : (box17503_13_gram1467_run8.bind (run row17503Orientation.signs 8 0x9052a285928582a0a28582a0a28582a0)) = box17503_13_gram1467_run16 := by decide +kernel

private theorem box17503_13_gram1467_run : box17503_13_gram1465_right.bind (run row17503Orientation.signs 24 0x9052a285928582a0a28582a0a28582a0954354a193814381a251903153a891a851a850a8918484a1a3819381a0818031) = box17503_13_gram1467_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9052a285928582a0a28582a0a28582a0954354a193814381a251903153a891a851a850a8918484a1a3819381a0818031 box17503_13_gram1467_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9052a285928582a0a28582a0a28582a0954354a193814381a251903153a891a8 box17503_13_gram1467_run8_eq (box17503_13_gram1467_run16_eq))

private def box17503_13_gram1467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1467_run16 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1467_left : Option (Grid 11) := box17503_13_gram1467_leftRows.map Grid.ofRows
private theorem box17503_13_gram1467_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1467_run16 0 0 1 10 (119780104881968) false = box17503_13_gram1467_left := by decide +kernel

private def box17503_13_gram1467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1467_run16 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1467_right : Option (Grid 11) := box17503_13_gram1467_rightRows.map Grid.ofRows
private theorem box17503_13_gram1467_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1467_run16 0 0 1 10 (119780104881968) true = box17503_13_gram1467_right := by decide +kernel

private def box17503_13_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1467_left.bind (run row17503Orientation.signs 8 0x927697a192a1725121a0a940a92051a89184908475a184a140a1a981a081))).map Grid.toRows)
private def box17503_13_gram1468_run0 : Option (Grid 11) := box17503_13_gram1468_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1468_run0_eq : (box17503_13_gram1467_left.bind (run row17503Orientation.signs 8 0x927697a192a1725121a0a940a92051a89184908475a184a140a1a981a081)) = box17503_13_gram1468_run0 := by decide +kernel

private def box17503_13_gram1468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1468_run0.bind (run row17503Orientation.signs 7 0x927697a192a1725121a0a940a920))).map Grid.toRows)
private def box17503_13_gram1468_run8 : Option (Grid 11) := box17503_13_gram1468_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1468_run8_eq : (box17503_13_gram1468_run0.bind (run row17503Orientation.signs 7 0x927697a192a1725121a0a940a920)) = box17503_13_gram1468_run8 := by decide +kernel

private theorem box17503_13_gram1468_run : box17503_13_gram1467_left.bind (run row17503Orientation.signs 15 0x927697a192a1725121a0a940a92051a89184908475a184a140a1a981a081) = box17503_13_gram1468_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a1725121a0a940a92051a89184908475a184a140a1a981a081 box17503_13_gram1468_run0_eq (box17503_13_gram1468_run8_eq)

def box17503_13_gram1468 : Tree 11 := .close 15 0x927697a192a1725121a0a940a92051a89184908475a184a140a1a981a081
private theorem box17503_13_gram1468_checked : box17503_13_gram1468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1467_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1468_run (by decide +kernel)

private def box17503_13_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1467_right.bind (run row17503Orientation.signs 8 0x8490905292a121a091a850a89184a94384a140a1a981a381a081))).map Grid.toRows)
private def box17503_13_gram1469_run0 : Option (Grid 11) := box17503_13_gram1469_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1469_run0_eq : (box17503_13_gram1467_right.bind (run row17503Orientation.signs 8 0x8490905292a121a091a850a89184a94384a140a1a981a381a081)) = box17503_13_gram1469_run0 := by decide +kernel

private def box17503_13_gram1469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1469_run0.bind (run row17503Orientation.signs 5 0x8490905292a121a091a8))).map Grid.toRows)
private def box17503_13_gram1469_run8 : Option (Grid 11) := box17503_13_gram1469_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1469_run8_eq : (box17503_13_gram1469_run0.bind (run row17503Orientation.signs 5 0x8490905292a121a091a8)) = box17503_13_gram1469_run8 := by decide +kernel

private theorem box17503_13_gram1469_run : box17503_13_gram1467_right.bind (run row17503Orientation.signs 13 0x8490905292a121a091a850a89184a94384a140a1a981a381a081) = box17503_13_gram1469_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8490905292a121a091a850a89184a94384a140a1a981a381a081 box17503_13_gram1469_run0_eq (box17503_13_gram1469_run8_eq)

def box17503_13_gram1469 : Tree 11 := .close 13 0x8490905292a121a091a850a89184a94384a140a1a981a381a081
private theorem box17503_13_gram1469_checked : box17503_13_gram1469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1467_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1469_run (by decide +kernel)

def box17503_13_gram1467 : Tree 11 := .split 24 0x9052a285928582a0a28582a0a28582a0954354a193814381a251903153a891a851a850a8918484a1a3819381a0818031 1 10 (119780104881968) box17503_13_gram1468 box17503_13_gram1469
private theorem box17503_13_gram1467_checked : box17503_13_gram1467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1465_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1467_run box17503_13_gram1467_left_eq box17503_13_gram1467_right_eq box17503_13_gram1468_checked box17503_13_gram1469_checked

def box17503_13_gram1465 : Tree 11 := .split 3 0xa25151a851a4 1 8 (164169362333132) box17503_13_gram1466 box17503_13_gram1467
private theorem box17503_13_gram1465_checked : box17503_13_gram1465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1461_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1465_run box17503_13_gram1465_left_eq box17503_13_gram1465_right_eq box17503_13_gram1466_checked box17503_13_gram1467_checked

def box17503_13_gram1461 : Tree 11 := .split 0 0x0 1 10 (113591201807175) box17503_13_gram1462 box17503_13_gram1465
private theorem box17503_13_gram1461_checked : box17503_13_gram1461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1460_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1461_run box17503_13_gram1461_left_eq box17503_13_gram1461_right_eq box17503_13_gram1462_checked box17503_13_gram1465_checked

private def box17503_13_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1460_right.bind (run row17503Orientation.signs 1 0x51a8))).map Grid.toRows)
private def box17503_13_gram1470_run0 : Option (Grid 11) := box17503_13_gram1470_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1470_run0_eq : (box17503_13_gram1460_right.bind (run row17503Orientation.signs 1 0x51a8)) = box17503_13_gram1470_run0 := by decide +kernel

private theorem box17503_13_gram1470_run : box17503_13_gram1460_right.bind (run row17503Orientation.signs 1 0x51a8) = box17503_13_gram1470_run0 :=
  box17503_13_gram1470_run0_eq

private def box17503_13_gram1470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1470_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1470_left : Option (Grid 11) := box17503_13_gram1470_leftRows.map Grid.ofRows
private theorem box17503_13_gram1470_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1470_run0 0 0 1 10 (113591201807175) false = box17503_13_gram1470_left := by decide +kernel

private def box17503_13_gram1470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1470_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1470_right : Option (Grid 11) := box17503_13_gram1470_rightRows.map Grid.ofRows
private theorem box17503_13_gram1470_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1470_run0 0 0 1 10 (113591201807175) true = box17503_13_gram1470_right := by decide +kernel

private def box17503_13_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1470_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a09183938175a8a087918387a175a154a19381a251904151a870a887a5918475a184a140a1a081))).map Grid.toRows)
private def box17503_13_gram1471_run0 : Option (Grid 11) := box17503_13_gram1471_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1471_run0_eq : (box17503_13_gram1470_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a09183938175a8a087918387a175a154a19381a251904151a870a887a5918475a184a140a1a081)) = box17503_13_gram1471_run0 := by decide +kernel

private def box17503_13_gram1471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1471_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a09183938175a8a087918387a175a154a19381a2519041))).map Grid.toRows)
private def box17503_13_gram1471_run8 : Option (Grid 11) := box17503_13_gram1471_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1471_run8_eq : (box17503_13_gram1471_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a09183938175a8a087918387a175a154a19381a2519041)) = box17503_13_gram1471_run8 := by decide +kernel

private def box17503_13_gram1471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1471_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a09183938175a8))).map Grid.toRows)
private def box17503_13_gram1471_run16 : Option (Grid 11) := box17503_13_gram1471_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1471_run16_eq : (box17503_13_gram1471_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a09183938175a8)) = box17503_13_gram1471_run16 := by decide +kernel

private def box17503_13_gram1471_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1471_run16.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram1471_run24 : Option (Grid 11) := box17503_13_gram1471_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1471_run24_eq : (box17503_13_gram1471_run16.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_13_gram1471_run24 := by decide +kernel

private theorem box17503_13_gram1471_run : box17503_13_gram1470_left.bind (run row17503Orientation.signs 29 0xa28582a0a28582a0a28582a0a28582a0a28582a09183938175a8a087918387a175a154a19381a251904151a870a887a5918475a184a140a1a081) = box17503_13_gram1471_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa28582a0a28582a0a28582a0a28582a0a28582a09183938175a8a087918387a175a154a19381a251904151a870a887a5918475a184a140a1a081 box17503_13_gram1471_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28582a0a28582a0a28582a09183938175a8a087918387a175a154a19381a2519041 box17503_13_gram1471_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a0a28582a09183938175a8 box17503_13_gram1471_run16_eq (box17503_13_gram1471_run24_eq)))

private def box17503_13_gram1471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1471_run24 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1471_left : Option (Grid 11) := box17503_13_gram1471_leftRows.map Grid.ofRows
private theorem box17503_13_gram1471_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1471_run24 0 0 1 8 (164169362333132) false = box17503_13_gram1471_left := by decide +kernel

private def box17503_13_gram1471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1471_run24 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1471_right : Option (Grid 11) := box17503_13_gram1471_rightRows.map Grid.ofRows
private theorem box17503_13_gram1471_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1471_run24 0 0 1 8 (164169362333132) true = box17503_13_gram1471_right := by decide +kernel

private def box17503_13_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1471_left.bind (run row17503Orientation.signs 8 0x90844093905295a192a1a981938143814081a92184a021a0958051a850a8a0879276a285728591849084918387a184a197819381a0814081803182a0))).map Grid.toRows)
private def box17503_13_gram1472_run0 : Option (Grid 11) := box17503_13_gram1472_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1472_run0_eq : (box17503_13_gram1471_left.bind (run row17503Orientation.signs 8 0x90844093905295a192a1a981938143814081a92184a021a0958051a850a8a0879276a285728591849084918387a184a197819381a0814081803182a0)) = box17503_13_gram1472_run0 := by decide +kernel

private def box17503_13_gram1472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1472_run0.bind (run row17503Orientation.signs 8 0x90844093905295a192a1a981938143814081a92184a021a0958051a850a8a0879276a2857285918490849183))).map Grid.toRows)
private def box17503_13_gram1472_run8 : Option (Grid 11) := box17503_13_gram1472_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1472_run8_eq : (box17503_13_gram1472_run0.bind (run row17503Orientation.signs 8 0x90844093905295a192a1a981938143814081a92184a021a0958051a850a8a0879276a2857285918490849183)) = box17503_13_gram1472_run8 := by decide +kernel

private def box17503_13_gram1472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1472_run8.bind (run row17503Orientation.signs 8 0x90844093905295a192a1a981938143814081a92184a021a0958051a8))).map Grid.toRows)
private def box17503_13_gram1472_run16 : Option (Grid 11) := box17503_13_gram1472_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1472_run16_eq : (box17503_13_gram1472_run8.bind (run row17503Orientation.signs 8 0x90844093905295a192a1a981938143814081a92184a021a0958051a8)) = box17503_13_gram1472_run16 := by decide +kernel

private def box17503_13_gram1472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1472_run16.bind (run row17503Orientation.signs 6 0x90844093905295a192a1a981))).map Grid.toRows)
private def box17503_13_gram1472_run24 : Option (Grid 11) := box17503_13_gram1472_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1472_run24_eq : (box17503_13_gram1472_run16.bind (run row17503Orientation.signs 6 0x90844093905295a192a1a981)) = box17503_13_gram1472_run24 := by decide +kernel

private theorem box17503_13_gram1472_run : box17503_13_gram1471_left.bind (run row17503Orientation.signs 30 0x90844093905295a192a1a981938143814081a92184a021a0958051a850a8a0879276a285728591849084918387a184a197819381a0814081803182a0) = box17503_13_gram1472_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x90844093905295a192a1a981938143814081a92184a021a0958051a850a8a0879276a285728591849084918387a184a197819381a0814081803182a0 box17503_13_gram1472_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x90844093905295a192a1a981938143814081a92184a021a0958051a850a8a0879276a2857285918490849183 box17503_13_gram1472_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x90844093905295a192a1a981938143814081a92184a021a0958051a8 box17503_13_gram1472_run16_eq (box17503_13_gram1472_run24_eq)))

def box17503_13_gram1472 : Tree 11 := .close 30 0x90844093905295a192a1a981938143814081a92184a021a0958051a850a8a0879276a285728591849084918387a184a197819381a0814081803182a0
private theorem box17503_13_gram1472_checked : box17503_13_gram1472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1471_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1472_run (by decide +kernel)

private def box17503_13_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1471_right.bind (run row17503Orientation.signs 8 0x8143439242a1938121a0324042989276a28592859183954397819381438140817251425182a021a053a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1473_run0 : Option (Grid 11) := box17503_13_gram1473_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1473_run0_eq : (box17503_13_gram1471_right.bind (run row17503Orientation.signs 8 0x8143439242a1938121a0324042989276a28592859183954397819381438140817251425182a021a053a851a89184918384a1a3819381a0818031)) = box17503_13_gram1473_run0 := by decide +kernel

private def box17503_13_gram1473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1473_run0.bind (run row17503Orientation.signs 8 0x8143439242a1938121a0324042989276a28592859183954397819381438140817251425182a021a053a8))).map Grid.toRows)
private def box17503_13_gram1473_run8 : Option (Grid 11) := box17503_13_gram1473_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1473_run8_eq : (box17503_13_gram1473_run0.bind (run row17503Orientation.signs 8 0x8143439242a1938121a0324042989276a28592859183954397819381438140817251425182a021a053a8)) = box17503_13_gram1473_run8 := by decide +kernel

private def box17503_13_gram1473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1473_run8.bind (run row17503Orientation.signs 8 0x8143439242a1938121a0324042989276a2859285918395439781))).map Grid.toRows)
private def box17503_13_gram1473_run16 : Option (Grid 11) := box17503_13_gram1473_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1473_run16_eq : (box17503_13_gram1473_run8.bind (run row17503Orientation.signs 8 0x8143439242a1938121a0324042989276a2859285918395439781)) = box17503_13_gram1473_run16 := by decide +kernel

private def box17503_13_gram1473_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1473_run16.bind (run row17503Orientation.signs 5 0x8143439242a1938121a0))).map Grid.toRows)
private def box17503_13_gram1473_run24 : Option (Grid 11) := box17503_13_gram1473_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1473_run24_eq : (box17503_13_gram1473_run16.bind (run row17503Orientation.signs 5 0x8143439242a1938121a0)) = box17503_13_gram1473_run24 := by decide +kernel

private theorem box17503_13_gram1473_run : box17503_13_gram1471_right.bind (run row17503Orientation.signs 29 0x8143439242a1938121a0324042989276a28592859183954397819381438140817251425182a021a053a851a89184918384a1a3819381a0818031) = box17503_13_gram1473_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8143439242a1938121a0324042989276a28592859183954397819381438140817251425182a021a053a851a89184918384a1a3819381a0818031 box17503_13_gram1473_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8143439242a1938121a0324042989276a28592859183954397819381438140817251425182a021a053a8 box17503_13_gram1473_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8143439242a1938121a0324042989276a2859285918395439781 box17503_13_gram1473_run16_eq (box17503_13_gram1473_run24_eq)))

def box17503_13_gram1473 : Tree 11 := .close 29 0x8143439242a1938121a0324042989276a28592859183954397819381438140817251425182a021a053a851a89184918384a1a3819381a0818031
private theorem box17503_13_gram1473_checked : box17503_13_gram1473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1471_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1473_run (by decide +kernel)

def box17503_13_gram1471 : Tree 11 := .split 29 0xa28582a0a28582a0a28582a0a28582a0a28582a09183938175a8a087918387a175a154a19381a251904151a870a887a5918475a184a140a1a081 1 8 (164169362333132) box17503_13_gram1472 box17503_13_gram1473
private theorem box17503_13_gram1471_checked : box17503_13_gram1471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1470_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1471_run box17503_13_gram1471_left_eq box17503_13_gram1471_right_eq box17503_13_gram1472_checked box17503_13_gram1473_checked

private def box17503_13_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1470_right.bind (run row17503Orientation.signs 8 0x74a17451904187a575a154a14081a25175a851a8918487a384a140a1a381))).map Grid.toRows)
private def box17503_13_gram1474_run0 : Option (Grid 11) := box17503_13_gram1474_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1474_run0_eq : (box17503_13_gram1470_right.bind (run row17503Orientation.signs 8 0x74a17451904187a575a154a14081a25175a851a8918487a384a140a1a381)) = box17503_13_gram1474_run0 := by decide +kernel

private def box17503_13_gram1474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1474_run0.bind (run row17503Orientation.signs 7 0x74a17451904187a575a154a14081))).map Grid.toRows)
private def box17503_13_gram1474_run8 : Option (Grid 11) := box17503_13_gram1474_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1474_run8_eq : (box17503_13_gram1474_run0.bind (run row17503Orientation.signs 7 0x74a17451904187a575a154a14081)) = box17503_13_gram1474_run8 := by decide +kernel

private theorem box17503_13_gram1474_run : box17503_13_gram1470_right.bind (run row17503Orientation.signs 15 0x74a17451904187a575a154a14081a25175a851a8918487a384a140a1a381) = box17503_13_gram1474_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x74a17451904187a575a154a14081a25175a851a8918487a384a140a1a381 box17503_13_gram1474_run0_eq (box17503_13_gram1474_run8_eq)

private def box17503_13_gram1474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1474_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1474_left : Option (Grid 11) := box17503_13_gram1474_leftRows.map Grid.ofRows
private theorem box17503_13_gram1474_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1474_run8 0 0 1 8 (164169362333132) false = box17503_13_gram1474_left := by decide +kernel

private def box17503_13_gram1474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1474_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1474_right : Option (Grid 11) := box17503_13_gram1474_rightRows.map Grid.ofRows
private theorem box17503_13_gram1474_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1474_run8 0 0 1 8 (164169362333132) true = box17503_13_gram1474_right := by decide +kernel

private def box17503_13_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1474_left.bind (run row17503Orientation.signs 8 0x9183934242a1429832a721a772969276a28592859543976297819381725182a042a021a032807296a28592859184918395439381438184a082a0a2859184918375a154a19381408184a082a053a851a8918487a184a140a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1475_run0 : Option (Grid 11) := box17503_13_gram1475_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1475_run0_eq : (box17503_13_gram1474_left.bind (run row17503Orientation.signs 8 0x9183934242a1429832a721a772969276a28592859543976297819381725182a042a021a032807296a28592859184918395439381438184a082a0a2859184918375a154a19381408184a082a053a851a8918487a184a140a1a381a0818031)) = box17503_13_gram1475_run0 := by decide +kernel

private def box17503_13_gram1475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1475_run0.bind (run row17503Orientation.signs 8 0x9183934242a1429832a721a772969276a28592859543976297819381725182a042a021a032807296a28592859184918395439381438184a082a0a2859184918375a154a19381408184a082a053a8))).map Grid.toRows)
private def box17503_13_gram1475_run8 : Option (Grid 11) := box17503_13_gram1475_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1475_run8_eq : (box17503_13_gram1475_run0.bind (run row17503Orientation.signs 8 0x9183934242a1429832a721a772969276a28592859543976297819381725182a042a021a032807296a28592859184918395439381438184a082a0a2859184918375a154a19381408184a082a053a8)) = box17503_13_gram1475_run8 := by decide +kernel

private def box17503_13_gram1475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1475_run8.bind (run row17503Orientation.signs 8 0x9183934242a1429832a721a772969276a28592859543976297819381725182a042a021a032807296a28592859184918395439381438184a082a0a2859184))).map Grid.toRows)
private def box17503_13_gram1475_run16 : Option (Grid 11) := box17503_13_gram1475_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1475_run16_eq : (box17503_13_gram1475_run8.bind (run row17503Orientation.signs 8 0x9183934242a1429832a721a772969276a28592859543976297819381725182a042a021a032807296a28592859184918395439381438184a082a0a2859184)) = box17503_13_gram1475_run16 := by decide +kernel

private def box17503_13_gram1475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1475_run16.bind (run row17503Orientation.signs 8 0x9183934242a1429832a721a772969276a28592859543976297819381725182a042a021a032807296a28592859184))).map Grid.toRows)
private def box17503_13_gram1475_run24 : Option (Grid 11) := box17503_13_gram1475_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1475_run24_eq : (box17503_13_gram1475_run16.bind (run row17503Orientation.signs 8 0x9183934242a1429832a721a772969276a28592859543976297819381725182a042a021a032807296a28592859184)) = box17503_13_gram1475_run24 := by decide +kernel

private def box17503_13_gram1475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1475_run24.bind (run row17503Orientation.signs 8 0x9183934242a1429832a721a772969276a285928595439762978193817251))).map Grid.toRows)
private def box17503_13_gram1475_run32 : Option (Grid 11) := box17503_13_gram1475_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1475_run32_eq : (box17503_13_gram1475_run24.bind (run row17503Orientation.signs 8 0x9183934242a1429832a721a772969276a285928595439762978193817251)) = box17503_13_gram1475_run32 := by decide +kernel

private def box17503_13_gram1475_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1475_run32.bind (run row17503Orientation.signs 7 0x9183934242a1429832a721a77296))).map Grid.toRows)
private def box17503_13_gram1475_run40 : Option (Grid 11) := box17503_13_gram1475_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1475_run40_eq : (box17503_13_gram1475_run32.bind (run row17503Orientation.signs 7 0x9183934242a1429832a721a77296)) = box17503_13_gram1475_run40 := by decide +kernel

private theorem box17503_13_gram1475_run : box17503_13_gram1474_left.bind (run row17503Orientation.signs 47 0x9183934242a1429832a721a772969276a28592859543976297819381725182a042a021a032807296a28592859184918395439381438184a082a0a2859184918375a154a19381408184a082a053a851a8918487a184a140a1a381a0818031) = box17503_13_gram1475_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x9183934242a1429832a721a772969276a28592859543976297819381725182a042a021a032807296a28592859184918395439381438184a082a0a2859184918375a154a19381408184a082a053a851a8918487a184a140a1a381a0818031 box17503_13_gram1475_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x9183934242a1429832a721a772969276a28592859543976297819381725182a042a021a032807296a28592859184918395439381438184a082a0a2859184918375a154a19381408184a082a053a8 box17503_13_gram1475_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x9183934242a1429832a721a772969276a28592859543976297819381725182a042a021a032807296a28592859184918395439381438184a082a0a2859184 box17503_13_gram1475_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x9183934242a1429832a721a772969276a28592859543976297819381725182a042a021a032807296a28592859184 box17503_13_gram1475_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x9183934242a1429832a721a772969276a285928595439762978193817251 box17503_13_gram1475_run32_eq (box17503_13_gram1475_run40_eq)))))

def box17503_13_gram1475 : Tree 11 := .close 47 0x9183934242a1429832a721a772969276a28592859543976297819381725182a042a021a032807296a28592859184918395439381438184a082a0a2859184918375a154a19381408184a082a053a851a8918487a184a140a1a381a0818031
private theorem box17503_13_gram1475_checked : box17503_13_gram1475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1474_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1475_run (by decide +kernel)

private def box17503_13_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1474_right.bind (run row17503Orientation.signs 8 0x9285905282a0a285928582a0a28582a0a2859543938182a0a2859183938182a0a2859183938182a0a2859183938182a054a143814081a25153a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1476_run0 : Option (Grid 11) := box17503_13_gram1476_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1476_run0_eq : (box17503_13_gram1474_right.bind (run row17503Orientation.signs 8 0x9285905282a0a285928582a0a28582a0a2859543938182a0a2859183938182a0a2859183938182a0a2859183938182a054a143814081a25153a851a850a89184918384a1a3819381a0818031)) = box17503_13_gram1476_run0 := by decide +kernel

private def box17503_13_gram1476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1476_run0.bind (run row17503Orientation.signs 8 0x9285905282a0a285928582a0a28582a0a2859543938182a0a2859183938182a0a2859183938182a0a2859183938182a054a143814081a25153a851a8))).map Grid.toRows)
private def box17503_13_gram1476_run8 : Option (Grid 11) := box17503_13_gram1476_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1476_run8_eq : (box17503_13_gram1476_run0.bind (run row17503Orientation.signs 8 0x9285905282a0a285928582a0a28582a0a2859543938182a0a2859183938182a0a2859183938182a0a2859183938182a054a143814081a25153a851a8)) = box17503_13_gram1476_run8 := by decide +kernel

private def box17503_13_gram1476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1476_run8.bind (run row17503Orientation.signs 8 0x9285905282a0a285928582a0a28582a0a2859543938182a0a2859183938182a0a2859183938182a0a2859183))).map Grid.toRows)
private def box17503_13_gram1476_run16 : Option (Grid 11) := box17503_13_gram1476_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1476_run16_eq : (box17503_13_gram1476_run8.bind (run row17503Orientation.signs 8 0x9285905282a0a285928582a0a28582a0a2859543938182a0a2859183938182a0a2859183938182a0a2859183)) = box17503_13_gram1476_run16 := by decide +kernel

private def box17503_13_gram1476_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1476_run16.bind (run row17503Orientation.signs 8 0x9285905282a0a285928582a0a28582a0a2859543938182a0a2859183))).map Grid.toRows)
private def box17503_13_gram1476_run24 : Option (Grid 11) := box17503_13_gram1476_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1476_run24_eq : (box17503_13_gram1476_run16.bind (run row17503Orientation.signs 8 0x9285905282a0a285928582a0a28582a0a2859543938182a0a2859183)) = box17503_13_gram1476_run24 := by decide +kernel

private def box17503_13_gram1476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1476_run24.bind (run row17503Orientation.signs 6 0x9285905282a0a285928582a0))).map Grid.toRows)
private def box17503_13_gram1476_run32 : Option (Grid 11) := box17503_13_gram1476_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1476_run32_eq : (box17503_13_gram1476_run24.bind (run row17503Orientation.signs 6 0x9285905282a0a285928582a0)) = box17503_13_gram1476_run32 := by decide +kernel

private theorem box17503_13_gram1476_run : box17503_13_gram1474_right.bind (run row17503Orientation.signs 38 0x9285905282a0a285928582a0a28582a0a2859543938182a0a2859183938182a0a2859183938182a0a2859183938182a054a143814081a25153a851a850a89184918384a1a3819381a0818031) = box17503_13_gram1476_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x9285905282a0a285928582a0a28582a0a2859543938182a0a2859183938182a0a2859183938182a0a2859183938182a054a143814081a25153a851a850a89184918384a1a3819381a0818031 box17503_13_gram1476_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x9285905282a0a285928582a0a28582a0a2859543938182a0a2859183938182a0a2859183938182a0a2859183938182a054a143814081a25153a851a8 box17503_13_gram1476_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x9285905282a0a285928582a0a28582a0a2859543938182a0a2859183938182a0a2859183938182a0a2859183 box17503_13_gram1476_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x9285905282a0a285928582a0a28582a0a2859543938182a0a2859183 box17503_13_gram1476_run24_eq (box17503_13_gram1476_run32_eq))))

private def box17503_13_gram1476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1476_run32 0 0 8 10 (-57891074134034) false).map Grid.toRows)
private def box17503_13_gram1476_left : Option (Grid 11) := box17503_13_gram1476_leftRows.map Grid.ofRows
private theorem box17503_13_gram1476_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1476_run32 0 0 8 10 (-57891074134034) false = box17503_13_gram1476_left := by decide +kernel

private def box17503_13_gram1476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1476_run32 0 0 8 10 (-57891074134034) true).map Grid.toRows)
private def box17503_13_gram1476_right : Option (Grid 11) := box17503_13_gram1476_rightRows.map Grid.ofRows
private theorem box17503_13_gram1476_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1476_run32 0 0 8 10 (-57891074134034) true = box17503_13_gram1476_right := by decide +kernel

private def box17503_13_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1476_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a94040989543905254a192a121a0a94053a851a850a8a2859184908484a1a981a081))).map Grid.toRows)
private def box17503_13_gram1477_run0 : Option (Grid 11) := box17503_13_gram1477_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1477_run0_eq : (box17503_13_gram1476_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a94040989543905254a192a121a0a94053a851a850a8a2859184908484a1a981a081)) = box17503_13_gram1477_run0 := by decide +kernel

private def box17503_13_gram1477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1477_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a94040989543905254a192a121a0a94053a8))).map Grid.toRows)
private def box17503_13_gram1477_run8 : Option (Grid 11) := box17503_13_gram1477_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1477_run8_eq : (box17503_13_gram1477_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a94040989543905254a192a121a0a94053a8)) = box17503_13_gram1477_run8 := by decide +kernel

private def box17503_13_gram1477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1477_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a940))).map Grid.toRows)
private def box17503_13_gram1477_run16 : Option (Grid 11) := box17503_13_gram1477_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1477_run16_eq : (box17503_13_gram1477_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a940)) = box17503_13_gram1477_run16 := by decide +kernel

private theorem box17503_13_gram1477_run : box17503_13_gram1476_left.bind (run row17503Orientation.signs 24 0x905292a190a150a1a04191a0a980a94040989543905254a192a121a0a94053a851a850a8a2859184908484a1a981a081) = box17503_13_gram1477_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x905292a190a150a1a04191a0a980a94040989543905254a192a121a0a94053a851a850a8a2859184908484a1a981a081 box17503_13_gram1477_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a190a150a1a04191a0a980a94040989543905254a192a121a0a94053a8 box17503_13_gram1477_run8_eq (box17503_13_gram1477_run16_eq))

def box17503_13_gram1477 : Tree 11 := .close 24 0x905292a190a150a1a04191a0a980a94040989543905254a192a121a0a94053a851a850a8a2859184908484a1a981a081
private theorem box17503_13_gram1477_checked : box17503_13_gram1477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1476_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1477_run (by decide +kernel)

private def box17503_13_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1476_right.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285928597a491a4908495439762905254a1a981938143814081725182a021a0a98095a875a853a851a850a87296a28592859184905287a184a1a381a08182a0a980))).map Grid.toRows)
private def box17503_13_gram1478_run0 : Option (Grid 11) := box17503_13_gram1478_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1478_run0_eq : (box17503_13_gram1476_right.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285928597a491a4908495439762905254a1a981938143814081725182a021a0a98095a875a853a851a850a87296a28592859184905287a184a1a381a08182a0a980)) = box17503_13_gram1478_run0 := by decide +kernel

private def box17503_13_gram1478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1478_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285928597a491a4908495439762905254a1a981938143814081725182a021a0a98095a875a853a851a850a87296a2859285))).map Grid.toRows)
private def box17503_13_gram1478_run8 : Option (Grid 11) := box17503_13_gram1478_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1478_run8_eq : (box17503_13_gram1478_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285928597a491a4908495439762905254a1a981938143814081725182a021a0a98095a875a853a851a850a87296a2859285)) = box17503_13_gram1478_run8 := by decide +kernel

private def box17503_13_gram1478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1478_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285928597a491a4908495439762905254a1a981938143814081725182a021a0a980))).map Grid.toRows)
private def box17503_13_gram1478_run16 : Option (Grid 11) := box17503_13_gram1478_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1478_run16_eq : (box17503_13_gram1478_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285928597a491a4908495439762905254a1a981938143814081725182a021a0a980)) = box17503_13_gram1478_run16 := by decide +kernel

private def box17503_13_gram1478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1478_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285928597a491a4908495439762905254a1))).map Grid.toRows)
private def box17503_13_gram1478_run24 : Option (Grid 11) := box17503_13_gram1478_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1478_run24_eq : (box17503_13_gram1478_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285928597a491a4908495439762905254a1)) = box17503_13_gram1478_run24 := by decide +kernel

private def box17503_13_gram1478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1478_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285))).map Grid.toRows)
private def box17503_13_gram1478_run32 : Option (Grid 11) := box17503_13_gram1478_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1478_run32_eq : (box17503_13_gram1478_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285)) = box17503_13_gram1478_run32 := by decide +kernel

private def box17503_13_gram1478_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1478_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a9218490a94093a8))).map Grid.toRows)
private def box17503_13_gram1478_run40 : Option (Grid 11) := box17503_13_gram1478_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1478_run40_eq : (box17503_13_gram1478_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a9218490a94093a8)) = box17503_13_gram1478_run40 := by decide +kernel

private def box17503_13_gram1478_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1478_run40.bind (run row17503Orientation.signs 1 0x9432))).map Grid.toRows)
private def box17503_13_gram1478_run48 : Option (Grid 11) := box17503_13_gram1478_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1478_run48_eq : (box17503_13_gram1478_run40.bind (run row17503Orientation.signs 1 0x9432)) = box17503_13_gram1478_run48 := by decide +kernel

private theorem box17503_13_gram1478_run : box17503_13_gram1476_right.bind (run row17503Orientation.signs 49 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285928597a491a4908495439762905254a1a981938143814081725182a021a0a98095a875a853a851a850a87296a28592859184905287a184a1a381a08182a0a980) = box17503_13_gram1478_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285928597a491a4908495439762905254a1a981938143814081725182a021a0a98095a875a853a851a850a87296a28592859184905287a184a1a381a08182a0a980 box17503_13_gram1478_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285928597a491a4908495439762905254a1a981938143814081725182a021a0a98095a875a853a851a850a87296a2859285 box17503_13_gram1478_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285928597a491a4908495439762905254a1a981938143814081725182a021a0a980 box17503_13_gram1478_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285928597a491a4908495439762905254a1 box17503_13_gram1478_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285 box17503_13_gram1478_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x943292a142a1a2914381a9218490a94093a8 box17503_13_gram1478_run40_eq (box17503_13_gram1478_run48_eq))))))

def box17503_13_gram1478 : Tree 11 := .close 49 0x943292a142a1a2914381a9218490a94093a84298409882a732a721a772969276a285928597a491a4908495439762905254a1a981938143814081725182a021a0a98095a875a853a851a850a87296a28592859184905287a184a1a381a08182a0a980
private theorem box17503_13_gram1478_checked : box17503_13_gram1478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1476_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1478_run (by decide +kernel)

def box17503_13_gram1476 : Tree 11 := .split 38 0x9285905282a0a285928582a0a28582a0a2859543938182a0a2859183938182a0a2859183938182a0a2859183938182a054a143814081a25153a851a850a89184918384a1a3819381a0818031 8 10 (-57891074134034) box17503_13_gram1477 box17503_13_gram1478
private theorem box17503_13_gram1476_checked : box17503_13_gram1476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1474_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1476_run box17503_13_gram1476_left_eq box17503_13_gram1476_right_eq box17503_13_gram1477_checked box17503_13_gram1478_checked

def box17503_13_gram1474 : Tree 11 := .split 15 0x74a17451904187a575a154a14081a25175a851a8918487a384a140a1a381 1 8 (164169362333132) box17503_13_gram1475 box17503_13_gram1476
private theorem box17503_13_gram1474_checked : box17503_13_gram1474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1470_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1474_run box17503_13_gram1474_left_eq box17503_13_gram1474_right_eq box17503_13_gram1475_checked box17503_13_gram1476_checked

def box17503_13_gram1470 : Tree 11 := .split 1 0x51a8 1 10 (113591201807175) box17503_13_gram1471 box17503_13_gram1474
private theorem box17503_13_gram1470_checked : box17503_13_gram1470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1460_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1470_run box17503_13_gram1470_left_eq box17503_13_gram1470_right_eq box17503_13_gram1471_checked box17503_13_gram1474_checked

def box17503_13_gram1460 : Tree 11 := .split 3 0xa083a3818031 8 10 (-64079977208828) box17503_13_gram1461 box17503_13_gram1470
theorem box17503_13_gram1460_checked : box17503_13_gram1460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1459_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1460_run box17503_13_gram1460_left_eq box17503_13_gram1460_right_eq box17503_13_gram1461_checked box17503_13_gram1470_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
