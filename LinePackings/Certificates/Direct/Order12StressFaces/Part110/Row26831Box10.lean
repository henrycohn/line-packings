module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26831 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26831_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26831Pattern row26831Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box26831_10_start : Option (Grid 12) := box26831_10_startRows.map Grid.ofRows
private theorem box26831_10_start_eq : (some (angleStart row26831Pattern row26831Cuts (207482242207841, 207851678114774))) = box26831_10_start := by decide +kernel

private def box26831_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_10_start.bind (run row26831Orientation.signs 14 0x321082302130321021303210a08150412130b183b083804354a18041))).map Grid.toRows)
private def box26831_10_gram0_run0 : Option (Grid 12) := box26831_10_gram0_run0Rows.map Grid.ofRows
private theorem box26831_10_gram0_run0_eq : (box26831_10_start.bind (run row26831Orientation.signs 14 0x321082302130321021303210a08150412130b183b083804354a18041)) = box26831_10_gram0_run0 := by decide +kernel

private theorem box26831_10_gram0_run : box26831_10_start.bind (run row26831Orientation.signs 14 0x321082302130321021303210a08150412130b183b083804354a18041) = box26831_10_gram0_run0 :=
  box26831_10_gram0_run0_eq

private def box26831_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram0_run0 0 0 1 6 (116128698489512) false).map Grid.toRows)
private def box26831_10_gram0_left : Option (Grid 12) := box26831_10_gram0_leftRows.map Grid.ofRows
private theorem box26831_10_gram0_left_eq : splitChild? row26831Orientation.signs box26831_10_gram0_run0 0 0 1 6 (116128698489512) false = box26831_10_gram0_left := by decide +kernel

private def box26831_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram0_run0 0 0 1 6 (116128698489512) true).map Grid.toRows)
private def box26831_10_gram0_right : Option (Grid 12) := box26831_10_gram0_rightRows.map Grid.ofRows
private theorem box26831_10_gram0_right_eq : splitChild? row26831Orientation.signs box26831_10_gram0_run0 0 0 1 6 (116128698489512) true = box26831_10_gram0_right := by decide +kernel

private theorem box26831_10_gram1_run : box26831_10_gram0_left.bind (run row26831Orientation.signs 0 0x0) = box26831_10_gram0_left :=
  run_from_zero row26831Orientation.signs 0 box26831_10_gram0_left

private def box26831_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram0_left 0 0 6 8 (-116128698489512) false).map Grid.toRows)
private def box26831_10_gram1_left : Option (Grid 12) := box26831_10_gram1_leftRows.map Grid.ofRows
private theorem box26831_10_gram1_left_eq : splitChild? row26831Orientation.signs box26831_10_gram0_left 0 0 6 8 (-116128698489512) false = box26831_10_gram1_left := by decide +kernel

private def box26831_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram0_left 0 0 6 8 (-116128698489512) true).map Grid.toRows)
private def box26831_10_gram1_right : Option (Grid 12) := box26831_10_gram1_rightRows.map Grid.ofRows
private theorem box26831_10_gram1_right_eq : splitChild? row26831Orientation.signs box26831_10_gram0_left 0 0 6 8 (-116128698489512) true = box26831_10_gram1_right := by decide +kernel

private theorem box26831_10_gram2_run : box26831_10_gram1_left.bind (run row26831Orientation.signs 0 0x0) = box26831_10_gram1_left :=
  run_from_zero row26831Orientation.signs 0 box26831_10_gram1_left

private def box26831_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram1_left 0 0 1 6 (70267208676881) false).map Grid.toRows)
private def box26831_10_gram2_left : Option (Grid 12) := box26831_10_gram2_leftRows.map Grid.ofRows
private theorem box26831_10_gram2_left_eq : splitChild? row26831Orientation.signs box26831_10_gram1_left 0 0 1 6 (70267208676881) false = box26831_10_gram2_left := by decide +kernel

private def box26831_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram1_left 0 0 1 6 (70267208676881) true).map Grid.toRows)
private def box26831_10_gram2_right : Option (Grid 12) := box26831_10_gram2_rightRows.map Grid.ofRows
private theorem box26831_10_gram2_right_eq : splitChild? row26831Orientation.signs box26831_10_gram1_left 0 0 1 6 (70267208676881) true = box26831_10_gram2_right := by decide +kernel

private def box26831_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_10_gram2_left.bind (run row26831Orientation.signs 9 0x81b6b18686b161b8b165b586851050616081))).map Grid.toRows)
private def box26831_10_gram3_run0 : Option (Grid 12) := box26831_10_gram3_run0Rows.map Grid.ofRows
private theorem box26831_10_gram3_run0_eq : (box26831_10_gram2_left.bind (run row26831Orientation.signs 9 0x81b6b18686b161b8b165b586851050616081)) = box26831_10_gram3_run0 := by decide +kernel

private theorem box26831_10_gram3_run : box26831_10_gram2_left.bind (run row26831Orientation.signs 9 0x81b6b18686b161b8b165b586851050616081) = box26831_10_gram3_run0 :=
  box26831_10_gram3_run0_eq

def box26831_10_gram3 : Tree 12 := .close 9 0x81b6b18686b161b8b165b586851050616081
private theorem box26831_10_gram3_checked : box26831_10_gram3.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box26831_10_gram3_run (by decide +kernel)

private theorem box26831_10_gram4_run : box26831_10_gram2_right.bind (run row26831Orientation.signs 0 0x0) = box26831_10_gram2_right :=
  run_from_zero row26831Orientation.signs 0 box26831_10_gram2_right

private def box26831_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram2_right 0 0 6 8 (-161990188302143) false).map Grid.toRows)
private def box26831_10_gram4_left : Option (Grid 12) := box26831_10_gram4_leftRows.map Grid.ofRows
private theorem box26831_10_gram4_left_eq : splitChild? row26831Orientation.signs box26831_10_gram2_right 0 0 6 8 (-161990188302143) false = box26831_10_gram4_left := by decide +kernel

private def box26831_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram2_right 0 0 6 8 (-161990188302143) true).map Grid.toRows)
private def box26831_10_gram4_right : Option (Grid 12) := box26831_10_gram4_rightRows.map Grid.ofRows
private theorem box26831_10_gram4_right_eq : splitChild? row26831Orientation.signs box26831_10_gram2_right 0 0 6 8 (-161990188302143) true = box26831_10_gram4_right := by decide +kernel

private def box26831_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_10_gram4_left.bind (run row26831Orientation.signs 23 0x10b3b162b062b28182316021321082b621b6b2535261218082b6b253526161b8b165b5868510504154a1a165a6b8))).map Grid.toRows)
private def box26831_10_gram5_run0 : Option (Grid 12) := box26831_10_gram5_run0Rows.map Grid.ofRows
private theorem box26831_10_gram5_run0_eq : (box26831_10_gram4_left.bind (run row26831Orientation.signs 23 0x10b3b162b062b28182316021321082b621b6b2535261218082b6b253526161b8b165b5868510504154a1a165a6b8)) = box26831_10_gram5_run0 := by decide +kernel

private theorem box26831_10_gram5_run : box26831_10_gram4_left.bind (run row26831Orientation.signs 23 0x10b3b162b062b28182316021321082b621b6b2535261218082b6b253526161b8b165b5868510504154a1a165a6b8) = box26831_10_gram5_run0 :=
  box26831_10_gram5_run0_eq

def box26831_10_gram5 : Tree 12 := .close 23 0x10b3b162b062b28182316021321082b621b6b2535261218082b6b253526161b8b165b5868510504154a1a165a6b8
private theorem box26831_10_gram5_checked : box26831_10_gram5.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box26831_10_gram5_run (by decide +kernel)

private def box26831_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_10_gram4_right.bind (run row26831Orientation.signs 6 0x81b6b165b563638163106081))).map Grid.toRows)
private def box26831_10_gram6_run0 : Option (Grid 12) := box26831_10_gram6_run0Rows.map Grid.ofRows
private theorem box26831_10_gram6_run0_eq : (box26831_10_gram4_right.bind (run row26831Orientation.signs 6 0x81b6b165b563638163106081)) = box26831_10_gram6_run0 := by decide +kernel

private theorem box26831_10_gram6_run : box26831_10_gram4_right.bind (run row26831Orientation.signs 6 0x81b6b165b563638163106081) = box26831_10_gram6_run0 :=
  box26831_10_gram6_run0_eq

def box26831_10_gram6 : Tree 12 := .close 6 0x81b6b165b563638163106081
private theorem box26831_10_gram6_checked : box26831_10_gram6.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box26831_10_gram6_run (by decide +kernel)

def box26831_10_gram4 : Tree 12 := .split 0 0x0 6 8 (-161990188302143) box26831_10_gram5 box26831_10_gram6
private theorem box26831_10_gram4_checked : box26831_10_gram4.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box26831_10_gram4_run box26831_10_gram4_left_eq box26831_10_gram4_right_eq box26831_10_gram5_checked box26831_10_gram6_checked

def box26831_10_gram2 : Tree 12 := .split 0 0x0 1 6 (70267208676881) box26831_10_gram3 box26831_10_gram4
private theorem box26831_10_gram2_checked : box26831_10_gram2.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box26831_10_gram2_run box26831_10_gram2_left_eq box26831_10_gram2_right_eq box26831_10_gram3_checked box26831_10_gram4_checked

private def box26831_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_10_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081))).map Grid.toRows)
private def box26831_10_gram7_run0 : Option (Grid 12) := box26831_10_gram7_run0Rows.map Grid.ofRows
private theorem box26831_10_gram7_run0_eq : (box26831_10_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081)) = box26831_10_gram7_run0 := by decide +kernel

private theorem box26831_10_gram7_run : box26831_10_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081) = box26831_10_gram7_run0 :=
  box26831_10_gram7_run0_eq

def box26831_10_gram7 : Tree 12 := .close 5 0x63816351638061806081
private theorem box26831_10_gram7_checked : box26831_10_gram7.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box26831_10_gram7_run (by decide +kernel)

def box26831_10_gram1 : Tree 12 := .split 0 0x0 6 8 (-116128698489512) box26831_10_gram2 box26831_10_gram7
private theorem box26831_10_gram1_checked : box26831_10_gram1.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box26831_10_gram1_run box26831_10_gram1_left_eq box26831_10_gram1_right_eq box26831_10_gram2_checked box26831_10_gram7_checked

private theorem box26831_10_gram8_run : box26831_10_gram0_right.bind (run row26831Orientation.signs 0 0x0) = box26831_10_gram0_right :=
  run_from_zero row26831Orientation.signs 0 box26831_10_gram0_right

private def box26831_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram0_right 0 0 6 8 (-116128698489512) false).map Grid.toRows)
private def box26831_10_gram8_left : Option (Grid 12) := box26831_10_gram8_leftRows.map Grid.ofRows
private theorem box26831_10_gram8_left_eq : splitChild? row26831Orientation.signs box26831_10_gram0_right 0 0 6 8 (-116128698489512) false = box26831_10_gram8_left := by decide +kernel

private def box26831_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram0_right 0 0 6 8 (-116128698489512) true).map Grid.toRows)
private def box26831_10_gram8_right : Option (Grid 12) := box26831_10_gram8_rightRows.map Grid.ofRows
private theorem box26831_10_gram8_right_eq : splitChild? row26831Orientation.signs box26831_10_gram0_right 0 0 6 8 (-116128698489512) true = box26831_10_gram8_right := by decide +kernel

private theorem box26831_10_gram9_run : box26831_10_gram8_left.bind (run row26831Orientation.signs 0 0x0) = box26831_10_gram8_left :=
  run_from_zero row26831Orientation.signs 0 box26831_10_gram8_left

private def box26831_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram8_left 0 0 1 6 (161990188302143) false).map Grid.toRows)
private def box26831_10_gram9_left : Option (Grid 12) := box26831_10_gram9_leftRows.map Grid.ofRows
private theorem box26831_10_gram9_left_eq : splitChild? row26831Orientation.signs box26831_10_gram8_left 0 0 1 6 (161990188302143) false = box26831_10_gram9_left := by decide +kernel

private def box26831_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram8_left 0 0 1 6 (161990188302143) true).map Grid.toRows)
private def box26831_10_gram9_right : Option (Grid 12) := box26831_10_gram9_rightRows.map Grid.ofRows
private theorem box26831_10_gram9_right_eq : splitChild? row26831Orientation.signs box26831_10_gram8_left 0 0 1 6 (161990188302143) true = box26831_10_gram9_right := by decide +kernel

private def box26831_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_10_gram9_left.bind (run row26831Orientation.signs 4 0x8510526150616051))).map Grid.toRows)
private def box26831_10_gram10_run0 : Option (Grid 12) := box26831_10_gram10_run0Rows.map Grid.ofRows
private theorem box26831_10_gram10_run0_eq : (box26831_10_gram9_left.bind (run row26831Orientation.signs 4 0x8510526150616051)) = box26831_10_gram10_run0 := by decide +kernel

private theorem box26831_10_gram10_run : box26831_10_gram9_left.bind (run row26831Orientation.signs 4 0x8510526150616051) = box26831_10_gram10_run0 :=
  box26831_10_gram10_run0_eq

private def box26831_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram10_run0 0 0 6 8 (-161990188302143) false).map Grid.toRows)
private def box26831_10_gram10_left : Option (Grid 12) := box26831_10_gram10_leftRows.map Grid.ofRows
private theorem box26831_10_gram10_left_eq : splitChild? row26831Orientation.signs box26831_10_gram10_run0 0 0 6 8 (-161990188302143) false = box26831_10_gram10_left := by decide +kernel

private def box26831_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram10_run0 0 0 6 8 (-161990188302143) true).map Grid.toRows)
private def box26831_10_gram10_right : Option (Grid 12) := box26831_10_gram10_rightRows.map Grid.ofRows
private theorem box26831_10_gram10_right_eq : splitChild? row26831Orientation.signs box26831_10_gram10_run0 0 0 6 8 (-161990188302143) true = box26831_10_gram10_right := by decide +kernel

private def box26831_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_10_gram10_left.bind (run row26831Orientation.signs 21 0xb084b453b0625481b25185216021218082b6b165b563b2538261526163213280218082b6b253b5866381))).map Grid.toRows)
private def box26831_10_gram11_run0 : Option (Grid 12) := box26831_10_gram11_run0Rows.map Grid.ofRows
private theorem box26831_10_gram11_run0_eq : (box26831_10_gram10_left.bind (run row26831Orientation.signs 21 0xb084b453b0625481b25185216021218082b6b165b563b2538261526163213280218082b6b253b5866381)) = box26831_10_gram11_run0 := by decide +kernel

private theorem box26831_10_gram11_run : box26831_10_gram10_left.bind (run row26831Orientation.signs 21 0xb084b453b0625481b25185216021218082b6b165b563b2538261526163213280218082b6b253b5866381) = box26831_10_gram11_run0 :=
  box26831_10_gram11_run0_eq

def box26831_10_gram11 : Tree 12 := .close 21 0xb084b453b0625481b25185216021218082b6b165b563b2538261526163213280218082b6b253b5866381
private theorem box26831_10_gram11_checked : box26831_10_gram11.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box26831_10_gram11_run (by decide +kernel)

private def box26831_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_10_gram10_right.bind (run row26831Orientation.signs 14 0x40b8b453b062b251218082b6b165b563b253526121606310b5866081))).map Grid.toRows)
private def box26831_10_gram12_run0 : Option (Grid 12) := box26831_10_gram12_run0Rows.map Grid.ofRows
private theorem box26831_10_gram12_run0_eq : (box26831_10_gram10_right.bind (run row26831Orientation.signs 14 0x40b8b453b062b251218082b6b165b563b253526121606310b5866081)) = box26831_10_gram12_run0 := by decide +kernel

private theorem box26831_10_gram12_run : box26831_10_gram10_right.bind (run row26831Orientation.signs 14 0x40b8b453b062b251218082b6b165b563b253526121606310b5866081) = box26831_10_gram12_run0 :=
  box26831_10_gram12_run0_eq

def box26831_10_gram12 : Tree 12 := .close 14 0x40b8b453b062b251218082b6b165b563b253526121606310b5866081
private theorem box26831_10_gram12_checked : box26831_10_gram12.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box26831_10_gram12_run (by decide +kernel)

def box26831_10_gram10 : Tree 12 := .split 4 0x8510526150616051 6 8 (-161990188302143) box26831_10_gram11 box26831_10_gram12
private theorem box26831_10_gram10_checked : box26831_10_gram10.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box26831_10_gram10_run box26831_10_gram10_left_eq box26831_10_gram10_right_eq box26831_10_gram11_checked box26831_10_gram12_checked

private def box26831_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_10_gram9_right.bind (run row26831Orientation.signs 32 0xb36232818261b251b5216321b5805280328021808620632085108210321082b632b5b1852165b563b253b0626152b53250818621852163215280328021808250325082b621655263b253632132802180825082305210321082b6b25321803250823082b652a4b2534231325052a442312180823032102180823042103210b586638021808610851054106051504182a054a1a051a165a68150616051))).map Grid.toRows)
private def box26831_10_gram13_run0 : Option (Grid 12) := box26831_10_gram13_run0Rows.map Grid.ofRows
private theorem box26831_10_gram13_run0_eq : (box26831_10_gram9_right.bind (run row26831Orientation.signs 32 0xb36232818261b251b5216321b5805280328021808620632085108210321082b632b5b1852165b563b253b0626152b53250818621852163215280328021808250325082b621655263b253632132802180825082305210321082b6b25321803250823082b652a4b2534231325052a442312180823032102180823042103210b586638021808610851054106051504182a054a1a051a165a68150616051)) = box26831_10_gram13_run0 := by decide +kernel

private def box26831_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_10_gram13_run0.bind (run row26831Orientation.signs 32 0xb36232818261b251b5216321b5805280328021808620632085108210321082b632b5b1852165b563b253b0626152b53250818621852163215280328021808250325082b621655263b253632132802180825082305210321082b6b253))).map Grid.toRows)
private def box26831_10_gram13_run32 : Option (Grid 12) := box26831_10_gram13_run32Rows.map Grid.ofRows
private theorem box26831_10_gram13_run32_eq : (box26831_10_gram13_run0.bind (run row26831Orientation.signs 32 0xb36232818261b251b5216321b5805280328021808620632085108210321082b632b5b1852165b563b253b0626152b53250818621852163215280328021808250325082b621655263b253632132802180825082305210321082b6b253)) = box26831_10_gram13_run32 := by decide +kernel

private def box26831_10_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_10_gram13_run32.bind (run row26831Orientation.signs 14 0xb36232818261b251b5216321b5805280328021808620632085108210))).map Grid.toRows)
private def box26831_10_gram13_run64 : Option (Grid 12) := box26831_10_gram13_run64Rows.map Grid.ofRows
private theorem box26831_10_gram13_run64_eq : (box26831_10_gram13_run32.bind (run row26831Orientation.signs 14 0xb36232818261b251b5216321b5805280328021808620632085108210)) = box26831_10_gram13_run64 := by decide +kernel

private theorem box26831_10_gram13_run : box26831_10_gram9_right.bind (run row26831Orientation.signs 78 0xb36232818261b251b5216321b5805280328021808620632085108210321082b632b5b1852165b563b253b0626152b53250818621852163215280328021808250325082b621655263b253632132802180825082305210321082b6b25321803250823082b652a4b2534231325052a442312180823032102180823042103210b586638021808610851054106051504182a054a1a051a165a68150616051) = box26831_10_gram13_run64 :=
  run_from_eq row26831Orientation.signs 32 46 0xb36232818261b251b5216321b5805280328021808620632085108210321082b632b5b1852165b563b253b0626152b53250818621852163215280328021808250325082b621655263b253632132802180825082305210321082b6b25321803250823082b652a4b2534231325052a442312180823032102180823042103210b586638021808610851054106051504182a054a1a051a165a68150616051 box26831_10_gram13_run0_eq (run_from_eq row26831Orientation.signs 32 14 0xb36232818261b251b5216321b5805280328021808620632085108210321082b632b5b1852165b563b253b0626152b53250818621852163215280328021808250325082b621655263b253632132802180825082305210321082b6b253 box26831_10_gram13_run32_eq (box26831_10_gram13_run64_eq))

def box26831_10_gram13 : Tree 12 := .close 78 0xb36232818261b251b5216321b5805280328021808620632085108210321082b632b5b1852165b563b253b0626152b53250818621852163215280328021808250325082b621655263b253632132802180825082305210321082b6b25321803250823082b652a4b2534231325052a442312180823032102180823042103210b586638021808610851054106051504182a054a1a051a165a68150616051
private theorem box26831_10_gram13_checked : box26831_10_gram13.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box26831_10_gram13_run (by decide +kernel)

def box26831_10_gram9 : Tree 12 := .split 0 0x0 1 6 (161990188302143) box26831_10_gram10 box26831_10_gram13
private theorem box26831_10_gram9_checked : box26831_10_gram9.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box26831_10_gram9_run box26831_10_gram9_left_eq box26831_10_gram9_right_eq box26831_10_gram10_checked box26831_10_gram13_checked

private theorem box26831_10_gram14_run : box26831_10_gram8_right.bind (run row26831Orientation.signs 0 0x0) = box26831_10_gram8_right :=
  run_from_zero row26831Orientation.signs 0 box26831_10_gram8_right

private def box26831_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram8_right 0 0 1 6 (161990188302143) false).map Grid.toRows)
private def box26831_10_gram14_left : Option (Grid 12) := box26831_10_gram14_leftRows.map Grid.ofRows
private theorem box26831_10_gram14_left_eq : splitChild? row26831Orientation.signs box26831_10_gram8_right 0 0 1 6 (161990188302143) false = box26831_10_gram14_left := by decide +kernel

private def box26831_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_10_gram8_right 0 0 1 6 (161990188302143) true).map Grid.toRows)
private def box26831_10_gram14_right : Option (Grid 12) := box26831_10_gram14_rightRows.map Grid.ofRows
private theorem box26831_10_gram14_right_eq : splitChild? row26831Orientation.signs box26831_10_gram8_right 0 0 1 6 (161990188302143) true = box26831_10_gram14_right := by decide +kernel

private def box26831_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_10_gram14_left.bind (run row26831Orientation.signs 3 0x861060816051))).map Grid.toRows)
private def box26831_10_gram15_run0 : Option (Grid 12) := box26831_10_gram15_run0Rows.map Grid.ofRows
private theorem box26831_10_gram15_run0_eq : (box26831_10_gram14_left.bind (run row26831Orientation.signs 3 0x861060816051)) = box26831_10_gram15_run0 := by decide +kernel

private theorem box26831_10_gram15_run : box26831_10_gram14_left.bind (run row26831Orientation.signs 3 0x861060816051) = box26831_10_gram15_run0 :=
  box26831_10_gram15_run0_eq

def box26831_10_gram15 : Tree 12 := .close 3 0x861060816051
private theorem box26831_10_gram15_checked : box26831_10_gram15.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box26831_10_gram15_run (by decide +kernel)

private def box26831_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_10_gram14_right.bind (run row26831Orientation.signs 6 0x108660816180861060816051))).map Grid.toRows)
private def box26831_10_gram16_run0 : Option (Grid 12) := box26831_10_gram16_run0Rows.map Grid.ofRows
private theorem box26831_10_gram16_run0_eq : (box26831_10_gram14_right.bind (run row26831Orientation.signs 6 0x108660816180861060816051)) = box26831_10_gram16_run0 := by decide +kernel

private theorem box26831_10_gram16_run : box26831_10_gram14_right.bind (run row26831Orientation.signs 6 0x108660816180861060816051) = box26831_10_gram16_run0 :=
  box26831_10_gram16_run0_eq

def box26831_10_gram16 : Tree 12 := .close 6 0x108660816180861060816051
private theorem box26831_10_gram16_checked : box26831_10_gram16.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box26831_10_gram16_run (by decide +kernel)

def box26831_10_gram14 : Tree 12 := .split 0 0x0 1 6 (161990188302143) box26831_10_gram15 box26831_10_gram16
private theorem box26831_10_gram14_checked : box26831_10_gram14.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box26831_10_gram14_run box26831_10_gram14_left_eq box26831_10_gram14_right_eq box26831_10_gram15_checked box26831_10_gram16_checked

def box26831_10_gram8 : Tree 12 := .split 0 0x0 6 8 (-116128698489512) box26831_10_gram9 box26831_10_gram14
private theorem box26831_10_gram8_checked : box26831_10_gram8.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box26831_10_gram8_run box26831_10_gram8_left_eq box26831_10_gram8_right_eq box26831_10_gram9_checked box26831_10_gram14_checked

def box26831_10_gram0 : Tree 12 := .split 14 0x321082302130321021303210a08150412130b183b083804354a18041 1 6 (116128698489512) box26831_10_gram1 box26831_10_gram8
private theorem box26831_10_gram0_checked : box26831_10_gram0.checkToFrom row26831Orientation.signs (fun _ => false) box26831_10_start = true :=
  Tree.checkToFrom_split_eq box26831_10_gram0_run box26831_10_gram0_left_eq box26831_10_gram0_right_eq box26831_10_gram1_checked box26831_10_gram8_checked

def box26831_10 : CoherenceTree 12 := .box box26831_10_gram0

theorem box26831_10_checked : box26831_10.withAngles row26831Pattern row26831Orientation.signs row26831Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26831Pattern) (s := row26831Orientation.signs) (cuts := row26831Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box26831_10_gram0)
    box26831_10_start_eq box26831_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
