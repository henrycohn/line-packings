module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box04.Bounds

/-! # Gram checks for row 30498 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram5_right.bind (run row30498Orientation.signs 22 0x65a7a27676a2a27676a2a27676a250a2a082a27676a2a27676a270a6a27676a2a082876242a7a27676a2a062))).map Grid.toRows)
private def box30498_4_gram39_run0 : Option (Grid 12) := box30498_4_gram39_run0Rows.map Grid.ofRows
private theorem box30498_4_gram39_run0_eq : (box30498_4_gram5_right.bind (run row30498Orientation.signs 22 0x65a7a27676a2a27676a2a27676a250a2a082a27676a2a27676a270a6a27676a2a082876242a7a27676a2a062)) = box30498_4_gram39_run0 := by decide +kernel

private theorem box30498_4_gram39_run : box30498_4_gram5_right.bind (run row30498Orientation.signs 22 0x65a7a27676a2a27676a2a27676a250a2a082a27676a2a27676a270a6a27676a2a082876242a7a27676a2a062) = box30498_4_gram39_run0 :=
  box30498_4_gram39_run0_eq

private def box30498_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram39_run0 0 0 5 10 (59454850430669) false).map Grid.toRows)
private def box30498_4_gram39_left : Option (Grid 12) := box30498_4_gram39_leftRows.map Grid.ofRows
private theorem box30498_4_gram39_left_eq : splitChild? row30498Orientation.signs box30498_4_gram39_run0 0 0 5 10 (59454850430669) false = box30498_4_gram39_left := by decide +kernel

private def box30498_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram39_run0 0 0 5 10 (59454850430669) true).map Grid.toRows)
private def box30498_4_gram39_right : Option (Grid 12) := box30498_4_gram39_rightRows.map Grid.ofRows
private theorem box30498_4_gram39_right_eq : splitChild? row30498Orientation.signs box30498_4_gram39_run0 0 0 5 10 (59454850430669) true = box30498_4_gram39_right := by decide +kernel

private def box30498_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram39_left.bind (run row30498Orientation.signs 32 0x21a52195917592a491a495749254a15454a2a152a9424251a54195b7549792b574a542a5a9759275b7659574a15465a2a1525471b761712095b7b7a6a276b765ba62b7627562615254a12150b26576a265a270a250a2a082a15265a02150))).map Grid.toRows)
private def box30498_4_gram40_run0 : Option (Grid 12) := box30498_4_gram40_run0Rows.map Grid.ofRows
private theorem box30498_4_gram40_run0_eq : (box30498_4_gram39_left.bind (run row30498Orientation.signs 32 0x21a52195917592a491a495749254a15454a2a152a9424251a54195b7549792b574a542a5a9759275b7659574a15465a2a1525471b761712095b7b7a6a276b765ba62b7627562615254a12150b26576a265a270a250a2a082a15265a02150)) = box30498_4_gram40_run0 := by decide +kernel

private def box30498_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram40_run0.bind (run row30498Orientation.signs 15 0x21a52195917592a491a495749254a15454a2a152a9424251a54195b75497))).map Grid.toRows)
private def box30498_4_gram40_run32 : Option (Grid 12) := box30498_4_gram40_run32Rows.map Grid.ofRows
private theorem box30498_4_gram40_run32_eq : (box30498_4_gram40_run0.bind (run row30498Orientation.signs 15 0x21a52195917592a491a495749254a15454a2a152a9424251a54195b75497)) = box30498_4_gram40_run32 := by decide +kernel

private theorem box30498_4_gram40_run : box30498_4_gram39_left.bind (run row30498Orientation.signs 47 0x21a52195917592a491a495749254a15454a2a152a9424251a54195b7549792b574a542a5a9759275b7659574a15465a2a1525471b761712095b7b7a6a276b765ba62b7627562615254a12150b26576a265a270a250a2a082a15265a02150) = box30498_4_gram40_run32 :=
  run_from_eq row30498Orientation.signs 32 15 0x21a52195917592a491a495749254a15454a2a152a9424251a54195b7549792b574a542a5a9759275b7659574a15465a2a1525471b761712095b7b7a6a276b765ba62b7627562615254a12150b26576a265a270a250a2a082a15265a02150 box30498_4_gram40_run0_eq (box30498_4_gram40_run32_eq)

def box30498_4_gram40 : Tree 12 := .close 47 0x21a52195917592a491a495749254a15454a2a152a9424251a54195b7549792b574a542a5a9759275b7659574a15465a2a1525471b761712095b7b7a6a276b765ba62b7627562615254a12150b26576a265a270a250a2a082a15265a02150
private theorem box30498_4_gram40_checked : box30498_4_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram40_run (by decide +kernel)

private def box30498_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram39_right.bind (run row30498Orientation.signs 24 0xa276a975712095b7b7a6b765807387a276a265a270a2a082b7627562a1522150a120a276b26576a265a250a2a0822150))).map Grid.toRows)
private def box30498_4_gram41_run0 : Option (Grid 12) := box30498_4_gram41_run0Rows.map Grid.ofRows
private theorem box30498_4_gram41_run0_eq : (box30498_4_gram39_right.bind (run row30498Orientation.signs 24 0xa276a975712095b7b7a6b765807387a276a265a270a2a082b7627562a1522150a120a276b26576a265a250a2a0822150)) = box30498_4_gram41_run0 := by decide +kernel

private theorem box30498_4_gram41_run : box30498_4_gram39_right.bind (run row30498Orientation.signs 24 0xa276a975712095b7b7a6b765807387a276a265a270a2a082b7627562a1522150a120a276b26576a265a250a2a0822150) = box30498_4_gram41_run0 :=
  box30498_4_gram41_run0_eq

private def box30498_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram41_run0 0 0 5 10 (80229805682048) false).map Grid.toRows)
private def box30498_4_gram41_left : Option (Grid 12) := box30498_4_gram41_leftRows.map Grid.ofRows
private theorem box30498_4_gram41_left_eq : splitChild? row30498Orientation.signs box30498_4_gram41_run0 0 0 5 10 (80229805682048) false = box30498_4_gram41_left := by decide +kernel

private def box30498_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram41_run0 0 0 5 10 (80229805682048) true).map Grid.toRows)
private def box30498_4_gram41_right : Option (Grid 12) := box30498_4_gram41_rightRows.map Grid.ofRows
private theorem box30498_4_gram41_right_eq : splitChild? row30498Orientation.signs box30498_4_gram41_run0 0 0 5 10 (80229805682048) true = box30498_4_gram41_right := by decide +kernel

private def box30498_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram41_left.bind (run row30498Orientation.signs 28 0x917571b491a471949174a154b4a2ba62b7627562ba52a1524251a541215095b754b791b7b497a975b765b26591a475a265a250a2a15254a1))).map Grid.toRows)
private def box30498_4_gram42_run0 : Option (Grid 12) := box30498_4_gram42_run0Rows.map Grid.ofRows
private theorem box30498_4_gram42_run0_eq : (box30498_4_gram41_left.bind (run row30498Orientation.signs 28 0x917571b491a471949174a154b4a2ba62b7627562ba52a1524251a541215095b754b791b7b497a975b765b26591a475a265a250a2a15254a1)) = box30498_4_gram42_run0 := by decide +kernel

private theorem box30498_4_gram42_run : box30498_4_gram41_left.bind (run row30498Orientation.signs 28 0x917571b491a471949174a154b4a2ba62b7627562ba52a1524251a541215095b754b791b7b497a975b765b26591a475a265a250a2a15254a1) = box30498_4_gram42_run0 :=
  box30498_4_gram42_run0_eq

def box30498_4_gram42 : Tree 12 := .close 28 0x917571b491a471949174a154b4a2ba62b7627562ba52a1524251a541215095b754b791b7b497a975b765b26591a475a265a250a2a15254a1
private theorem box30498_4_gram42_checked : box30498_4_gram42.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram41_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram42_run (by decide +kernel)

private def box30498_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram41_right.bind (run row30498Orientation.signs 28 0x7042405142a0421042ba40ba50a8b4975497a0b4b0a270a2a082ba62b762b052b4714051215095b754b7b49782a5b765b26575a265a250a2))).map Grid.toRows)
private def box30498_4_gram43_run0 : Option (Grid 12) := box30498_4_gram43_run0Rows.map Grid.ofRows
private theorem box30498_4_gram43_run0_eq : (box30498_4_gram41_right.bind (run row30498Orientation.signs 28 0x7042405142a0421042ba40ba50a8b4975497a0b4b0a270a2a082ba62b762b052b4714051215095b754b7b49782a5b765b26575a265a250a2)) = box30498_4_gram43_run0 := by decide +kernel

private theorem box30498_4_gram43_run : box30498_4_gram41_right.bind (run row30498Orientation.signs 28 0x7042405142a0421042ba40ba50a8b4975497a0b4b0a270a2a082ba62b762b052b4714051215095b754b7b49782a5b765b26575a265a250a2) = box30498_4_gram43_run0 :=
  box30498_4_gram43_run0_eq

def box30498_4_gram43 : Tree 12 := .close 28 0x7042405142a0421042ba40ba50a8b4975497a0b4b0a270a2a082ba62b762b052b4714051215095b754b7b49782a5b765b26575a265a250a2
private theorem box30498_4_gram43_checked : box30498_4_gram43.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram43_run (by decide +kernel)

def box30498_4_gram41 : Tree 12 := .split 24 0xa276a975712095b7b7a6b765807387a276a265a270a2a082b7627562a1522150a120a276b26576a265a250a2a0822150 5 10 (80229805682048) box30498_4_gram42 box30498_4_gram43
private theorem box30498_4_gram41_checked : box30498_4_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram39_right = true :=
  Tree.checkToFrom_split_eq box30498_4_gram41_run box30498_4_gram41_left_eq box30498_4_gram41_right_eq box30498_4_gram42_checked box30498_4_gram43_checked

def box30498_4_gram39 : Tree 12 := .split 22 0x65a7a27676a2a27676a2a27676a250a2a082a27676a2a27676a270a6a27676a2a082876242a7a27676a2a062 5 10 (59454850430669) box30498_4_gram40 box30498_4_gram41
theorem box30498_4_gram39_checked : box30498_4_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box30498_4_gram39_run box30498_4_gram39_left_eq box30498_4_gram39_right_eq box30498_4_gram40_checked box30498_4_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
