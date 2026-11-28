module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box04.Bounds

/-! # Gram checks for row 13231 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13231_4_gram25_run : box13231_4_gram1_right.bind (run row13231Orientation.signs 0 0x0) = box13231_4_gram1_right :=
  run_from_zero row13231Orientation.signs 0 box13231_4_gram1_right

private def box13231_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram1_right 0 0 3 4 (64837470614226) false).map Grid.toRows)
private def box13231_4_gram25_left : Option (Grid 12) := box13231_4_gram25_leftRows.map Grid.ofRows
private theorem box13231_4_gram25_left_eq : splitChild? row13231Orientation.signs box13231_4_gram1_right 0 0 3 4 (64837470614226) false = box13231_4_gram25_left := by decide +kernel

private def box13231_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram1_right 0 0 3 4 (64837470614226) true).map Grid.toRows)
private def box13231_4_gram25_right : Option (Grid 12) := box13231_4_gram25_rightRows.map Grid.ofRows
private theorem box13231_4_gram25_right_eq : splitChild? row13231Orientation.signs box13231_4_gram1_right 0 0 3 4 (64837470614226) true = box13231_4_gram25_right := by decide +kernel

private def box13231_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram25_left.bind (run row13231Orientation.signs 1 0x54b3))).map Grid.toRows)
private def box13231_4_gram26_run0 : Option (Grid 12) := box13231_4_gram26_run0Rows.map Grid.ofRows
private theorem box13231_4_gram26_run0_eq : (box13231_4_gram25_left.bind (run row13231Orientation.signs 1 0x54b3)) = box13231_4_gram26_run0 := by decide +kernel

private theorem box13231_4_gram26_run : box13231_4_gram25_left.bind (run row13231Orientation.signs 1 0x54b3) = box13231_4_gram26_run0 :=
  box13231_4_gram26_run0_eq

private def box13231_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram26_run0 0 0 4 7 (-60798525004580) false).map Grid.toRows)
private def box13231_4_gram26_left : Option (Grid 12) := box13231_4_gram26_leftRows.map Grid.ofRows
private theorem box13231_4_gram26_left_eq : splitChild? row13231Orientation.signs box13231_4_gram26_run0 0 0 4 7 (-60798525004580) false = box13231_4_gram26_left := by decide +kernel

private def box13231_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram26_run0 0 0 4 7 (-60798525004580) true).map Grid.toRows)
private def box13231_4_gram26_right : Option (Grid 12) := box13231_4_gram26_rightRows.map Grid.ofRows
private theorem box13231_4_gram26_right_eq : splitChild? row13231Orientation.signs box13231_4_gram26_run0 0 0 4 7 (-60798525004580) true = box13231_4_gram26_right := by decide +kernel

private def box13231_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram26_left.bind (run row13231Orientation.signs 3 0xa9b7b1a7ba74))).map Grid.toRows)
private def box13231_4_gram27_run0 : Option (Grid 12) := box13231_4_gram27_run0Rows.map Grid.ofRows
private theorem box13231_4_gram27_run0_eq : (box13231_4_gram26_left.bind (run row13231Orientation.signs 3 0xa9b7b1a7ba74)) = box13231_4_gram27_run0 := by decide +kernel

private theorem box13231_4_gram27_run : box13231_4_gram26_left.bind (run row13231Orientation.signs 3 0xa9b7b1a7ba74) = box13231_4_gram27_run0 :=
  box13231_4_gram27_run0_eq

private def box13231_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram27_run0 0 0 3 4 (41371205271068) false).map Grid.toRows)
private def box13231_4_gram27_left : Option (Grid 12) := box13231_4_gram27_leftRows.map Grid.ofRows
private theorem box13231_4_gram27_left_eq : splitChild? row13231Orientation.signs box13231_4_gram27_run0 0 0 3 4 (41371205271068) false = box13231_4_gram27_left := by decide +kernel

private def box13231_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram27_run0 0 0 3 4 (41371205271068) true).map Grid.toRows)
private def box13231_4_gram27_right : Option (Grid 12) := box13231_4_gram27_rightRows.map Grid.ofRows
private theorem box13231_4_gram27_right_eq : splitChild? row13231Orientation.signs box13231_4_gram27_run0 0 0 3 4 (41371205271068) true = box13231_4_gram27_right := by decide +kernel

private def box13231_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram27_left.bind (run row13231Orientation.signs 10 0x5120938470548473845375435043b04190414031))).map Grid.toRows)
private def box13231_4_gram28_run0 : Option (Grid 12) := box13231_4_gram28_run0Rows.map Grid.ofRows
private theorem box13231_4_gram28_run0_eq : (box13231_4_gram27_left.bind (run row13231Orientation.signs 10 0x5120938470548473845375435043b04190414031)) = box13231_4_gram28_run0 := by decide +kernel

private theorem box13231_4_gram28_run : box13231_4_gram27_left.bind (run row13231Orientation.signs 10 0x5120938470548473845375435043b04190414031) = box13231_4_gram28_run0 :=
  box13231_4_gram28_run0_eq

private def box13231_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram28_run0 0 0 4 7 (-82245317542915) false).map Grid.toRows)
private def box13231_4_gram28_left : Option (Grid 12) := box13231_4_gram28_leftRows.map Grid.ofRows
private theorem box13231_4_gram28_left_eq : splitChild? row13231Orientation.signs box13231_4_gram28_run0 0 0 4 7 (-82245317542915) false = box13231_4_gram28_left := by decide +kernel

private def box13231_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram28_run0 0 0 4 7 (-82245317542915) true).map Grid.toRows)
private def box13231_4_gram28_right : Option (Grid 12) := box13231_4_gram28_rightRows.map Grid.ofRows
private theorem box13231_4_gram28_right_eq : splitChild? row13231Orientation.signs box13231_4_gram28_run0 0 0 4 7 (-82245317542915) true = box13231_4_gram28_right := by decide +kernel

private def box13231_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram28_left.bind (run row13231Orientation.signs 27 0xb3a75384a35454b3a5b7b3a75384a35454b384537543a5b7b3a75384a35454b384537543b3a75384a35454b3a5b7ba74a974b374b174))).map Grid.toRows)
private def box13231_4_gram29_run0 : Option (Grid 12) := box13231_4_gram29_run0Rows.map Grid.ofRows
private theorem box13231_4_gram29_run0_eq : (box13231_4_gram28_left.bind (run row13231Orientation.signs 27 0xb3a75384a35454b3a5b7b3a75384a35454b384537543a5b7b3a75384a35454b384537543b3a75384a35454b3a5b7ba74a974b374b174)) = box13231_4_gram29_run0 := by decide +kernel

private theorem box13231_4_gram29_run : box13231_4_gram28_left.bind (run row13231Orientation.signs 27 0xb3a75384a35454b3a5b7b3a75384a35454b384537543a5b7b3a75384a35454b384537543b3a75384a35454b3a5b7ba74a974b374b174) = box13231_4_gram29_run0 :=
  box13231_4_gram29_run0_eq

private def box13231_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram29_run0 0 0 3 4 (29638072599489) false).map Grid.toRows)
private def box13231_4_gram29_left : Option (Grid 12) := box13231_4_gram29_leftRows.map Grid.ofRows
private theorem box13231_4_gram29_left_eq : splitChild? row13231Orientation.signs box13231_4_gram29_run0 0 0 3 4 (29638072599489) false = box13231_4_gram29_left := by decide +kernel

private def box13231_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram29_run0 0 0 3 4 (29638072599489) true).map Grid.toRows)
private def box13231_4_gram29_right : Option (Grid 12) := box13231_4_gram29_rightRows.map Grid.ofRows
private theorem box13231_4_gram29_right_eq : splitChild? row13231Orientation.signs box13231_4_gram29_run0 0 0 3 4 (29638072599489) true = box13231_4_gram29_right := by decide +kernel

private def box13231_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram29_left.bind (run row13231Orientation.signs 32 0x849090a6a096a97460a3974390436052a071407163b9b3a7a1b4b6a465a463949384a35454b371838453b943b143814370435043407164a8a5b7a0b49384538454b37183847384537543814370434031))).map Grid.toRows)
private def box13231_4_gram30_run0 : Option (Grid 12) := box13231_4_gram30_run0Rows.map Grid.ofRows
private theorem box13231_4_gram30_run0_eq : (box13231_4_gram29_left.bind (run row13231Orientation.signs 32 0x849090a6a096a97460a3974390436052a071407163b9b3a7a1b4b6a465a463949384a35454b371838453b943b143814370435043407164a8a5b7a0b49384538454b37183847384537543814370434031)) = box13231_4_gram30_run0 := by decide +kernel

private def box13231_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram30_run0.bind (run row13231Orientation.signs 8 0x849090a6a096a97460a3974390436052))).map Grid.toRows)
private def box13231_4_gram30_run32 : Option (Grid 12) := box13231_4_gram30_run32Rows.map Grid.ofRows
private theorem box13231_4_gram30_run32_eq : (box13231_4_gram30_run0.bind (run row13231Orientation.signs 8 0x849090a6a096a97460a3974390436052)) = box13231_4_gram30_run32 := by decide +kernel

private theorem box13231_4_gram30_run : box13231_4_gram29_left.bind (run row13231Orientation.signs 40 0x849090a6a096a97460a3974390436052a071407163b9b3a7a1b4b6a465a463949384a35454b371838453b943b143814370435043407164a8a5b7a0b49384538454b37183847384537543814370434031) = box13231_4_gram30_run32 :=
  run_from_eq row13231Orientation.signs 32 8 0x849090a6a096a97460a3974390436052a071407163b9b3a7a1b4b6a465a463949384a35454b371838453b943b143814370435043407164a8a5b7a0b49384538454b37183847384537543814370434031 box13231_4_gram30_run0_eq (box13231_4_gram30_run32_eq)

def box13231_4_gram30 : Tree 12 := .close 40 0x849090a6a096a97460a3974390436052a071407163b9b3a7a1b4b6a465a463949384a35454b371838453b943b143814370435043407164a8a5b7a0b49384538454b37183847384537543814370434031
private theorem box13231_4_gram30_checked : box13231_4_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box13231_4_gram30_run (by decide +kernel)

private def box13231_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram29_right.bind (run row13231Orientation.signs 32 0xa5212130321032b9a5b7b3a792a6a296a1b49384a35454b392b38453b9437543b1435143a25121b0b2505140a5b7b3a7a1b493845384a35454b3847384537543b1435143b04350434031))).map Grid.toRows)
private def box13231_4_gram31_run0 : Option (Grid 12) := box13231_4_gram31_run0Rows.map Grid.ofRows
private theorem box13231_4_gram31_run0_eq : (box13231_4_gram29_right.bind (run row13231Orientation.signs 32 0xa5212130321032b9a5b7b3a792a6a296a1b49384a35454b392b38453b9437543b1435143a25121b0b2505140a5b7b3a7a1b493845384a35454b3847384537543b1435143b04350434031)) = box13231_4_gram31_run0 := by decide +kernel

private def box13231_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram31_run0.bind (run row13231Orientation.signs 5 0xa5212130321032b9a5b7))).map Grid.toRows)
private def box13231_4_gram31_run32 : Option (Grid 12) := box13231_4_gram31_run32Rows.map Grid.ofRows
private theorem box13231_4_gram31_run32_eq : (box13231_4_gram31_run0.bind (run row13231Orientation.signs 5 0xa5212130321032b9a5b7)) = box13231_4_gram31_run32 := by decide +kernel

private theorem box13231_4_gram31_run : box13231_4_gram29_right.bind (run row13231Orientation.signs 37 0xa5212130321032b9a5b7b3a792a6a296a1b49384a35454b392b38453b9437543b1435143a25121b0b2505140a5b7b3a7a1b493845384a35454b3847384537543b1435143b04350434031) = box13231_4_gram31_run32 :=
  run_from_eq row13231Orientation.signs 32 5 0xa5212130321032b9a5b7b3a792a6a296a1b49384a35454b392b38453b9437543b1435143a25121b0b2505140a5b7b3a7a1b493845384a35454b3847384537543b1435143b04350434031 box13231_4_gram31_run0_eq (box13231_4_gram31_run32_eq)

def box13231_4_gram31 : Tree 12 := .close 37 0xa5212130321032b9a5b7b3a792a6a296a1b49384a35454b392b38453b9437543b1435143a25121b0b2505140a5b7b3a7a1b493845384a35454b3847384537543b1435143b04350434031
private theorem box13231_4_gram31_checked : box13231_4_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram31_run (by decide +kernel)

def box13231_4_gram29 : Tree 12 := .split 27 0xb3a75384a35454b3a5b7b3a75384a35454b384537543a5b7b3a75384a35454b384537543b3a75384a35454b3a5b7ba74a974b374b174 3 4 (29638072599489) box13231_4_gram30 box13231_4_gram31
private theorem box13231_4_gram29_checked : box13231_4_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram29_run box13231_4_gram29_left_eq box13231_4_gram29_right_eq box13231_4_gram30_checked box13231_4_gram31_checked

private def box13231_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram28_right.bind (run row13231Orientation.signs 30 0x90529271907172512150958792a67285a974917474837183518384538153974395437543914381437043504340715384937453745174548384737043))).map Grid.toRows)
private def box13231_4_gram32_run0 : Option (Grid 12) := box13231_4_gram32_run0Rows.map Grid.ofRows
private theorem box13231_4_gram32_run0_eq : (box13231_4_gram28_right.bind (run row13231Orientation.signs 30 0x90529271907172512150958792a67285a974917474837183518384538153974395437543914381437043504340715384937453745174548384737043)) = box13231_4_gram32_run0 := by decide +kernel

private theorem box13231_4_gram32_run : box13231_4_gram28_right.bind (run row13231Orientation.signs 30 0x90529271907172512150958792a67285a974917474837183518384538153974395437543914381437043504340715384937453745174548384737043) = box13231_4_gram32_run0 :=
  box13231_4_gram32_run0_eq

def box13231_4_gram32 : Tree 12 := .close 30 0x90529271907172512150958792a67285a974917474837183518384538153974395437543914381437043504340715384937453745174548384737043
private theorem box13231_4_gram32_checked : box13231_4_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram32_run (by decide +kernel)

def box13231_4_gram28 : Tree 12 := .split 10 0x5120938470548473845375435043b04190414031 4 7 (-82245317542915) box13231_4_gram29 box13231_4_gram32
private theorem box13231_4_gram28_checked : box13231_4_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram28_run box13231_4_gram28_left_eq box13231_4_gram28_right_eq box13231_4_gram29_checked box13231_4_gram32_checked

private def box13231_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram27_right.bind (run row13231Orientation.signs 9 0xa3545140a5b7a0b475435043b04190414031))).map Grid.toRows)
private def box13231_4_gram33_run0 : Option (Grid 12) := box13231_4_gram33_run0Rows.map Grid.ofRows
private theorem box13231_4_gram33_run0_eq : (box13231_4_gram27_right.bind (run row13231Orientation.signs 9 0xa3545140a5b7a0b475435043b04190414031)) = box13231_4_gram33_run0 := by decide +kernel

private theorem box13231_4_gram33_run : box13231_4_gram27_right.bind (run row13231Orientation.signs 9 0xa3545140a5b7a0b475435043b04190414031) = box13231_4_gram33_run0 :=
  box13231_4_gram33_run0_eq

private def box13231_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram33_run0 0 0 4 7 (-82245317542915) false).map Grid.toRows)
private def box13231_4_gram33_left : Option (Grid 12) := box13231_4_gram33_leftRows.map Grid.ofRows
private theorem box13231_4_gram33_left_eq : splitChild? row13231Orientation.signs box13231_4_gram33_run0 0 0 4 7 (-82245317542915) false = box13231_4_gram33_left := by decide +kernel

private def box13231_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram33_run0 0 0 4 7 (-82245317542915) true).map Grid.toRows)
private def box13231_4_gram33_right : Option (Grid 12) := box13231_4_gram33_rightRows.map Grid.ofRows
private theorem box13231_4_gram33_right_eq : splitChild? row13231Orientation.signs box13231_4_gram33_run0 0 0 4 7 (-82245317542915) true = box13231_4_gram33_right := by decide +kernel

private def box13231_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram33_left.bind (run row13231Orientation.signs 6 0x54b3b3a7a296ba74a974a374))).map Grid.toRows)
private def box13231_4_gram34_run0 : Option (Grid 12) := box13231_4_gram34_run0Rows.map Grid.ofRows
private theorem box13231_4_gram34_run0_eq : (box13231_4_gram33_left.bind (run row13231Orientation.signs 6 0x54b3b3a7a296ba74a974a374)) = box13231_4_gram34_run0 := by decide +kernel

private theorem box13231_4_gram34_run : box13231_4_gram33_left.bind (run row13231Orientation.signs 6 0x54b3b3a7a296ba74a974a374) = box13231_4_gram34_run0 :=
  box13231_4_gram34_run0_eq

private def box13231_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram34_run0 0 0 3 4 (53104337942647) false).map Grid.toRows)
private def box13231_4_gram34_left : Option (Grid 12) := box13231_4_gram34_leftRows.map Grid.ofRows
private theorem box13231_4_gram34_left_eq : splitChild? row13231Orientation.signs box13231_4_gram34_run0 0 0 3 4 (53104337942647) false = box13231_4_gram34_left := by decide +kernel

private def box13231_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram34_run0 0 0 3 4 (53104337942647) true).map Grid.toRows)
private def box13231_4_gram34_right : Option (Grid 12) := box13231_4_gram34_rightRows.map Grid.ofRows
private theorem box13231_4_gram34_right_eq : splitChild? row13231Orientation.signs box13231_4_gram34_run0 0 0 3 4 (53104337942647) true = box13231_4_gram34_right := by decide +kernel

private def box13231_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram34_left.bind (run row13231Orientation.signs 30 0x321032b9b3a7219792a6a35454b37183b94391438143a2517251b25021507230a5b7b3a7a1b49384a37484737543b14371435143b043704350434031))).map Grid.toRows)
private def box13231_4_gram35_run0 : Option (Grid 12) := box13231_4_gram35_run0Rows.map Grid.ofRows
private theorem box13231_4_gram35_run0_eq : (box13231_4_gram34_left.bind (run row13231Orientation.signs 30 0x321032b9b3a7219792a6a35454b37183b94391438143a2517251b25021507230a5b7b3a7a1b49384a37484737543b14371435143b043704350434031)) = box13231_4_gram35_run0 := by decide +kernel

private theorem box13231_4_gram35_run : box13231_4_gram34_left.bind (run row13231Orientation.signs 30 0x321032b9b3a7219792a6a35454b37183b94391438143a2517251b25021507230a5b7b3a7a1b49384a37484737543b14371435143b043704350434031) = box13231_4_gram35_run0 :=
  box13231_4_gram35_run0_eq

def box13231_4_gram35 : Tree 12 := .close 30 0x321032b9b3a7219792a6a35454b37183b94391438143a2517251b25021507230a5b7b3a7a1b49384a37484737543b14371435143b043704350434031
private theorem box13231_4_gram35_checked : box13231_4_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box13231_4_gram35_run (by decide +kernel)

private def box13231_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram34_right.bind (run row13231Orientation.signs 30 0x321032ba32b9219792a6a29692b3b2539143a25132b072a0b25021507230a5b7b3a7a1b4a0b49384a37484737543b14371435143b043704350434031))).map Grid.toRows)
private def box13231_4_gram36_run0 : Option (Grid 12) := box13231_4_gram36_run0Rows.map Grid.ofRows
private theorem box13231_4_gram36_run0_eq : (box13231_4_gram34_right.bind (run row13231Orientation.signs 30 0x321032ba32b9219792a6a29692b3b2539143a25132b072a0b25021507230a5b7b3a7a1b4a0b49384a37484737543b14371435143b043704350434031)) = box13231_4_gram36_run0 := by decide +kernel

private theorem box13231_4_gram36_run : box13231_4_gram34_right.bind (run row13231Orientation.signs 30 0x321032ba32b9219792a6a29692b3b2539143a25132b072a0b25021507230a5b7b3a7a1b4a0b49384a37484737543b14371435143b043704350434031) = box13231_4_gram36_run0 :=
  box13231_4_gram36_run0_eq

def box13231_4_gram36 : Tree 12 := .close 30 0x321032ba32b9219792a6a29692b3b2539143a25132b072a0b25021507230a5b7b3a7a1b4a0b49384a37484737543b14371435143b043704350434031
private theorem box13231_4_gram36_checked : box13231_4_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram36_run (by decide +kernel)

def box13231_4_gram34 : Tree 12 := .split 6 0x54b3b3a7a296ba74a974a374 3 4 (53104337942647) box13231_4_gram35 box13231_4_gram36
private theorem box13231_4_gram34_checked : box13231_4_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram34_run box13231_4_gram34_left_eq box13231_4_gram34_right_eq box13231_4_gram35_checked box13231_4_gram36_checked

private def box13231_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram33_right.bind (run row13231Orientation.signs 15 0x538454b3845360525043b3a7a394937454b392a69384a974b374a3748473))).map Grid.toRows)
private def box13231_4_gram37_run0 : Option (Grid 12) := box13231_4_gram37_run0Rows.map Grid.ofRows
private theorem box13231_4_gram37_run0_eq : (box13231_4_gram33_right.bind (run row13231Orientation.signs 15 0x538454b3845360525043b3a7a394937454b392a69384a974b374a3748473)) = box13231_4_gram37_run0 := by decide +kernel

private theorem box13231_4_gram37_run : box13231_4_gram33_right.bind (run row13231Orientation.signs 15 0x538454b3845360525043b3a7a394937454b392a69384a974b374a3748473) = box13231_4_gram37_run0 :=
  box13231_4_gram37_run0_eq

private def box13231_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram37_run0 0 0 3 4 (53104337942647) false).map Grid.toRows)
private def box13231_4_gram37_left : Option (Grid 12) := box13231_4_gram37_leftRows.map Grid.ofRows
private theorem box13231_4_gram37_left_eq : splitChild? row13231Orientation.signs box13231_4_gram37_run0 0 0 3 4 (53104337942647) false = box13231_4_gram37_left := by decide +kernel

private def box13231_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram37_run0 0 0 3 4 (53104337942647) true).map Grid.toRows)
private def box13231_4_gram37_right : Option (Grid 12) := box13231_4_gram37_rightRows.map Grid.ofRows
private theorem box13231_4_gram37_right_eq : splitChild? row13231Orientation.signs box13231_4_gram37_run0 0 0 3 4 (53104337942647) true = box13231_4_gram37_right := by decide +kernel

private def box13231_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram37_left.bind (run row13231Orientation.signs 20 0x5043509292b0b25090a695a4a5845384a974a074907454b384738453b9439743b043704350434031))).map Grid.toRows)
private def box13231_4_gram38_run0 : Option (Grid 12) := box13231_4_gram38_run0Rows.map Grid.ofRows
private theorem box13231_4_gram38_run0_eq : (box13231_4_gram37_left.bind (run row13231Orientation.signs 20 0x5043509292b0b25090a695a4a5845384a974a074907454b384738453b9439743b043704350434031)) = box13231_4_gram38_run0 := by decide +kernel

private theorem box13231_4_gram38_run : box13231_4_gram37_left.bind (run row13231Orientation.signs 20 0x5043509292b0b25090a695a4a5845384a974a074907454b384738453b9439743b043704350434031) = box13231_4_gram38_run0 :=
  box13231_4_gram38_run0_eq

def box13231_4_gram38 : Tree 12 := .close 20 0x5043509292b0b25090a695a4a5845384a974a074907454b384738453b9439743b043704350434031
private theorem box13231_4_gram38_checked : box13231_4_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box13231_4_gram38_run (by decide +kernel)

private def box13231_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram37_right.bind (run row13231Orientation.signs 10 0xb052b29090a6a0b4a0749074b943b04370434031))).map Grid.toRows)
private def box13231_4_gram39_run0 : Option (Grid 12) := box13231_4_gram39_run0Rows.map Grid.ofRows
private theorem box13231_4_gram39_run0_eq : (box13231_4_gram37_right.bind (run row13231Orientation.signs 10 0xb052b29090a6a0b4a0749074b943b04370434031)) = box13231_4_gram39_run0 := by decide +kernel

private theorem box13231_4_gram39_run : box13231_4_gram37_right.bind (run row13231Orientation.signs 10 0xb052b29090a6a0b4a0749074b943b04370434031) = box13231_4_gram39_run0 :=
  box13231_4_gram39_run0_eq

def box13231_4_gram39 : Tree 12 := .close 10 0xb052b29090a6a0b4a0749074b943b04370434031
private theorem box13231_4_gram39_checked : box13231_4_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram39_run (by decide +kernel)

def box13231_4_gram37 : Tree 12 := .split 15 0x538454b3845360525043b3a7a394937454b392a69384a974b374a3748473 3 4 (53104337942647) box13231_4_gram38 box13231_4_gram39
private theorem box13231_4_gram37_checked : box13231_4_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram33_right = true :=
  Tree.checkToFrom_split_eq box13231_4_gram37_run box13231_4_gram37_left_eq box13231_4_gram37_right_eq box13231_4_gram38_checked box13231_4_gram39_checked

def box13231_4_gram33 : Tree 12 := .split 9 0xa3545140a5b7a0b475435043b04190414031 4 7 (-82245317542915) box13231_4_gram34 box13231_4_gram37
private theorem box13231_4_gram33_checked : box13231_4_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box13231_4_gram33_run box13231_4_gram33_left_eq box13231_4_gram33_right_eq box13231_4_gram34_checked box13231_4_gram37_checked

def box13231_4_gram27 : Tree 12 := .split 3 0xa9b7b1a7ba74 3 4 (41371205271068) box13231_4_gram28 box13231_4_gram33
private theorem box13231_4_gram27_checked : box13231_4_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram27_run box13231_4_gram27_left_eq box13231_4_gram27_right_eq box13231_4_gram28_checked box13231_4_gram33_checked

private def box13231_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram26_right.bind (run row13231Orientation.signs 3 0xba7474baba74))).map Grid.toRows)
private def box13231_4_gram40_run0 : Option (Grid 12) := box13231_4_gram40_run0Rows.map Grid.ofRows
private theorem box13231_4_gram40_run0_eq : (box13231_4_gram26_right.bind (run row13231Orientation.signs 3 0xba7474baba74)) = box13231_4_gram40_run0 := by decide +kernel

private theorem box13231_4_gram40_run : box13231_4_gram26_right.bind (run row13231Orientation.signs 3 0xba7474baba74) = box13231_4_gram40_run0 :=
  box13231_4_gram40_run0_eq

def box13231_4_gram40 : Tree 12 := .close 3 0xba7474baba74
private theorem box13231_4_gram40_checked : box13231_4_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram40_run (by decide +kernel)

def box13231_4_gram26 : Tree 12 := .split 1 0x54b3 4 7 (-60798525004580) box13231_4_gram27 box13231_4_gram40
private theorem box13231_4_gram26_checked : box13231_4_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram26_run box13231_4_gram26_left_eq box13231_4_gram26_right_eq box13231_4_gram27_checked box13231_4_gram40_checked

private theorem box13231_4_gram41_run : box13231_4_gram25_right.bind (run row13231Orientation.signs 0 0x0) = box13231_4_gram25_right :=
  run_from_zero row13231Orientation.signs 0 box13231_4_gram25_right

private def box13231_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram25_right 0 0 4 7 (-60798525004580) false).map Grid.toRows)
private def box13231_4_gram41_left : Option (Grid 12) := box13231_4_gram41_leftRows.map Grid.ofRows
private theorem box13231_4_gram41_left_eq : splitChild? row13231Orientation.signs box13231_4_gram25_right 0 0 4 7 (-60798525004580) false = box13231_4_gram41_left := by decide +kernel

private def box13231_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram25_right 0 0 4 7 (-60798525004580) true).map Grid.toRows)
private def box13231_4_gram41_right : Option (Grid 12) := box13231_4_gram41_rightRows.map Grid.ofRows
private theorem box13231_4_gram41_right_eq : splitChild? row13231Orientation.signs box13231_4_gram25_right 0 0 4 7 (-60798525004580) true = box13231_4_gram41_right := by decide +kernel

private def box13231_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram41_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74))).map Grid.toRows)
private def box13231_4_gram42_run0 : Option (Grid 12) := box13231_4_gram42_run0Rows.map Grid.ofRows
private theorem box13231_4_gram42_run0_eq : (box13231_4_gram41_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74)) = box13231_4_gram42_run0 := by decide +kernel

private theorem box13231_4_gram42_run : box13231_4_gram41_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74) = box13231_4_gram42_run0 :=
  box13231_4_gram42_run0_eq

private def box13231_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram42_run0 0 0 3 4 (88303735957384) false).map Grid.toRows)
private def box13231_4_gram42_left : Option (Grid 12) := box13231_4_gram42_leftRows.map Grid.ofRows
private theorem box13231_4_gram42_left_eq : splitChild? row13231Orientation.signs box13231_4_gram42_run0 0 0 3 4 (88303735957384) false = box13231_4_gram42_left := by decide +kernel

private def box13231_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram42_run0 0 0 3 4 (88303735957384) true).map Grid.toRows)
private def box13231_4_gram42_right : Option (Grid 12) := box13231_4_gram42_rightRows.map Grid.ofRows
private theorem box13231_4_gram42_right_eq : splitChild? row13231Orientation.signs box13231_4_gram42_run0 0 0 3 4 (88303735957384) true = box13231_4_gram42_right := by decide +kernel

private def box13231_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram42_left.bind (run row13231Orientation.signs 5 0x72304210b04370434031))).map Grid.toRows)
private def box13231_4_gram43_run0 : Option (Grid 12) := box13231_4_gram43_run0Rows.map Grid.ofRows
private theorem box13231_4_gram43_run0_eq : (box13231_4_gram42_left.bind (run row13231Orientation.signs 5 0x72304210b04370434031)) = box13231_4_gram43_run0 := by decide +kernel

private theorem box13231_4_gram43_run : box13231_4_gram42_left.bind (run row13231Orientation.signs 5 0x72304210b04370434031) = box13231_4_gram43_run0 :=
  box13231_4_gram43_run0_eq

private def box13231_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram43_run0 0 0 4 7 (-82245317542915) false).map Grid.toRows)
private def box13231_4_gram43_left : Option (Grid 12) := box13231_4_gram43_leftRows.map Grid.ofRows
private theorem box13231_4_gram43_left_eq : splitChild? row13231Orientation.signs box13231_4_gram43_run0 0 0 4 7 (-82245317542915) false = box13231_4_gram43_left := by decide +kernel

private def box13231_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram43_run0 0 0 4 7 (-82245317542915) true).map Grid.toRows)
private def box13231_4_gram43_right : Option (Grid 12) := box13231_4_gram43_rightRows.map Grid.ofRows
private theorem box13231_4_gram43_right_eq : splitChild? row13231Orientation.signs box13231_4_gram43_run0 0 0 4 7 (-82245317542915) true = box13231_4_gram43_right := by decide +kernel

private def box13231_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram43_left.bind (run row13231Orientation.signs 4 0x6497a296ba74a974))).map Grid.toRows)
private def box13231_4_gram44_run0 : Option (Grid 12) := box13231_4_gram44_run0Rows.map Grid.ofRows
private theorem box13231_4_gram44_run0_eq : (box13231_4_gram43_left.bind (run row13231Orientation.signs 4 0x6497a296ba74a974)) = box13231_4_gram44_run0 := by decide +kernel

private theorem box13231_4_gram44_run : box13231_4_gram43_left.bind (run row13231Orientation.signs 4 0x6497a296ba74a974) = box13231_4_gram44_run0 :=
  box13231_4_gram44_run0_eq

private def box13231_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram44_run0 0 0 3 4 (76570603285805) false).map Grid.toRows)
private def box13231_4_gram44_left : Option (Grid 12) := box13231_4_gram44_leftRows.map Grid.ofRows
private theorem box13231_4_gram44_left_eq : splitChild? row13231Orientation.signs box13231_4_gram44_run0 0 0 3 4 (76570603285805) false = box13231_4_gram44_left := by decide +kernel

private def box13231_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram44_run0 0 0 3 4 (76570603285805) true).map Grid.toRows)
private def box13231_4_gram44_right : Option (Grid 12) := box13231_4_gram44_rightRows.map Grid.ofRows
private theorem box13231_4_gram44_right_eq : splitChild? row13231Orientation.signs box13231_4_gram44_run0 0 0 3 4 (76570603285805) true = box13231_4_gram44_right := by decide +kernel

private def box13231_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram44_left.bind (run row13231Orientation.signs 29 0x32baa296a2b392b3b253b2503240b3a742a6a296a3b45043927172a072304210b3a7a3b4a0b49384b3749174b07454b384737143b04370434031))).map Grid.toRows)
private def box13231_4_gram45_run0 : Option (Grid 12) := box13231_4_gram45_run0Rows.map Grid.ofRows
private theorem box13231_4_gram45_run0_eq : (box13231_4_gram44_left.bind (run row13231Orientation.signs 29 0x32baa296a2b392b3b253b2503240b3a742a6a296a3b45043927172a072304210b3a7a3b4a0b49384b3749174b07454b384737143b04370434031)) = box13231_4_gram45_run0 := by decide +kernel

private theorem box13231_4_gram45_run : box13231_4_gram44_left.bind (run row13231Orientation.signs 29 0x32baa296a2b392b3b253b2503240b3a742a6a296a3b45043927172a072304210b3a7a3b4a0b49384b3749174b07454b384737143b04370434031) = box13231_4_gram45_run0 :=
  box13231_4_gram45_run0_eq

def box13231_4_gram45 : Tree 12 := .close 29 0x32baa296a2b392b3b253b2503240b3a742a6a296a3b45043927172a072304210b3a7a3b4a0b49384b3749174b07454b384737143b04370434031
private theorem box13231_4_gram45_checked : box13231_4_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram44_left = true :=
  Tree.checkToFrom_close_eq box13231_4_gram45_run (by decide +kernel)

private def box13231_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram44_right.bind (run row13231Orientation.signs 24 0xa29442b3b2533240b3a792a642a6a296a374927172a0a23072304210a3b4a0b4b374a3749174b0747143b04370434031))).map Grid.toRows)
private def box13231_4_gram46_run0 : Option (Grid 12) := box13231_4_gram46_run0Rows.map Grid.ofRows
private theorem box13231_4_gram46_run0_eq : (box13231_4_gram44_right.bind (run row13231Orientation.signs 24 0xa29442b3b2533240b3a792a642a6a296a374927172a0a23072304210a3b4a0b4b374a3749174b0747143b04370434031)) = box13231_4_gram46_run0 := by decide +kernel

private theorem box13231_4_gram46_run : box13231_4_gram44_right.bind (run row13231Orientation.signs 24 0xa29442b3b2533240b3a792a642a6a296a374927172a0a23072304210a3b4a0b4b374a3749174b0747143b04370434031) = box13231_4_gram46_run0 :=
  box13231_4_gram46_run0_eq

def box13231_4_gram46 : Tree 12 := .close 24 0xa29442b3b2533240b3a792a642a6a296a374927172a0a23072304210a3b4a0b4b374a3749174b0747143b04370434031
private theorem box13231_4_gram46_checked : box13231_4_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram46_run (by decide +kernel)

def box13231_4_gram44 : Tree 12 := .split 4 0x6497a296ba74a974 3 4 (76570603285805) box13231_4_gram45 box13231_4_gram46
private theorem box13231_4_gram44_checked : box13231_4_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram43_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram44_run box13231_4_gram44_left_eq box13231_4_gram44_right_eq box13231_4_gram45_checked box13231_4_gram46_checked

private def box13231_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram43_right.bind (run row13231Orientation.signs 32 0x32baa29692b3b253324042a6a2964253927172a03240213042a6a29654b3927172a032a0b3a7a296a394a374927172a092a6a296a3b4a0b4b9a49384ba74a9749174b074847371437043))).map Grid.toRows)
private def box13231_4_gram47_run0 : Option (Grid 12) := box13231_4_gram47_run0Rows.map Grid.ofRows
private theorem box13231_4_gram47_run0_eq : (box13231_4_gram43_right.bind (run row13231Orientation.signs 32 0x32baa29692b3b253324042a6a2964253927172a03240213042a6a29654b3927172a032a0b3a7a296a394a374927172a092a6a296a3b4a0b4b9a49384ba74a9749174b074847371437043)) = box13231_4_gram47_run0 := by decide +kernel

private def box13231_4_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram47_run0.bind (run row13231Orientation.signs 5 0x32baa29692b3b2533240))).map Grid.toRows)
private def box13231_4_gram47_run32 : Option (Grid 12) := box13231_4_gram47_run32Rows.map Grid.ofRows
private theorem box13231_4_gram47_run32_eq : (box13231_4_gram47_run0.bind (run row13231Orientation.signs 5 0x32baa29692b3b2533240)) = box13231_4_gram47_run32 := by decide +kernel

private theorem box13231_4_gram47_run : box13231_4_gram43_right.bind (run row13231Orientation.signs 37 0x32baa29692b3b253324042a6a2964253927172a03240213042a6a29654b3927172a032a0b3a7a296a394a374927172a092a6a296a3b4a0b4b9a49384ba74a9749174b074847371437043) = box13231_4_gram47_run32 :=
  run_from_eq row13231Orientation.signs 32 5 0x32baa29692b3b253324042a6a2964253927172a03240213042a6a29654b3927172a032a0b3a7a296a394a374927172a092a6a296a3b4a0b4b9a49384ba74a9749174b074847371437043 box13231_4_gram47_run0_eq (box13231_4_gram47_run32_eq)

def box13231_4_gram47 : Tree 12 := .close 37 0x32baa29692b3b253324042a6a2964253927172a03240213042a6a29654b3927172a032a0b3a7a296a394a374927172a092a6a296a3b4a0b4b9a49384ba74a9749174b074847371437043
private theorem box13231_4_gram47_checked : box13231_4_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram43_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram47_run (by decide +kernel)

def box13231_4_gram43 : Tree 12 := .split 5 0x72304210b04370434031 4 7 (-82245317542915) box13231_4_gram44 box13231_4_gram47
private theorem box13231_4_gram43_checked : box13231_4_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram42_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram43_run box13231_4_gram43_left_eq box13231_4_gram43_right_eq box13231_4_gram44_checked box13231_4_gram47_checked

private def box13231_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram42_right.bind (run row13231Orientation.signs 6 0x904140314310403143104031))).map Grid.toRows)
private def box13231_4_gram48_run0 : Option (Grid 12) := box13231_4_gram48_run0Rows.map Grid.ofRows
private theorem box13231_4_gram48_run0_eq : (box13231_4_gram42_right.bind (run row13231Orientation.signs 6 0x904140314310403143104031)) = box13231_4_gram48_run0 := by decide +kernel

private theorem box13231_4_gram48_run : box13231_4_gram42_right.bind (run row13231Orientation.signs 6 0x904140314310403143104031) = box13231_4_gram48_run0 :=
  box13231_4_gram48_run0_eq

private def box13231_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram48_run0 0 0 4 7 (-82245317542915) false).map Grid.toRows)
private def box13231_4_gram48_left : Option (Grid 12) := box13231_4_gram48_leftRows.map Grid.ofRows
private theorem box13231_4_gram48_left_eq : splitChild? row13231Orientation.signs box13231_4_gram48_run0 0 0 4 7 (-82245317542915) false = box13231_4_gram48_left := by decide +kernel

private def box13231_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram48_run0 0 0 4 7 (-82245317542915) true).map Grid.toRows)
private def box13231_4_gram48_right : Option (Grid 12) := box13231_4_gram48_rightRows.map Grid.ofRows
private theorem box13231_4_gram48_right_eq : splitChild? row13231Orientation.signs box13231_4_gram48_run0 0 0 4 7 (-82245317542915) true = box13231_4_gram48_right := by decide +kernel

private def box13231_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram48_left.bind (run row13231Orientation.signs 29 0x20b992a6a296a29492b3b253b2439043934242313240213042964231324092a642a6a2306497a296a0b4b9a4ba74a974a374b043403143104210))).map Grid.toRows)
private def box13231_4_gram49_run0 : Option (Grid 12) := box13231_4_gram49_run0Rows.map Grid.ofRows
private theorem box13231_4_gram49_run0_eq : (box13231_4_gram48_left.bind (run row13231Orientation.signs 29 0x20b992a6a296a29492b3b253b2439043934242313240213042964231324092a642a6a2306497a296a0b4b9a4ba74a974a374b043403143104210)) = box13231_4_gram49_run0 := by decide +kernel

private theorem box13231_4_gram49_run : box13231_4_gram48_left.bind (run row13231Orientation.signs 29 0x20b992a6a296a29492b3b253b2439043934242313240213042964231324092a642a6a2306497a296a0b4b9a4ba74a974a374b043403143104210) = box13231_4_gram49_run0 :=
  box13231_4_gram49_run0_eq

def box13231_4_gram49 : Tree 12 := .close 29 0x20b992a6a296a29492b3b253b2439043934242313240213042964231324092a642a6a2306497a296a0b4b9a4ba74a974a374b043403143104210
private theorem box13231_4_gram49_checked : box13231_4_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram48_left = true :=
  Tree.checkToFrom_close_eq box13231_4_gram49_run (by decide +kernel)

private def box13231_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram48_right.bind (run row13231Orientation.signs 20 0x3120219792a672a0a2307230a296a0b4a3949384ba74a9749174b07484737143b043704340314310))).map Grid.toRows)
private def box13231_4_gram50_run0 : Option (Grid 12) := box13231_4_gram50_run0Rows.map Grid.ofRows
private theorem box13231_4_gram50_run0_eq : (box13231_4_gram48_right.bind (run row13231Orientation.signs 20 0x3120219792a672a0a2307230a296a0b4a3949384ba74a9749174b07484737143b043704340314310)) = box13231_4_gram50_run0 := by decide +kernel

private theorem box13231_4_gram50_run : box13231_4_gram48_right.bind (run row13231Orientation.signs 20 0x3120219792a672a0a2307230a296a0b4a3949384ba74a9749174b07484737143b043704340314310) = box13231_4_gram50_run0 :=
  box13231_4_gram50_run0_eq

def box13231_4_gram50 : Tree 12 := .close 20 0x3120219792a672a0a2307230a296a0b4a3949384ba74a9749174b07484737143b043704340314310
private theorem box13231_4_gram50_checked : box13231_4_gram50.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram48_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram50_run (by decide +kernel)

def box13231_4_gram48 : Tree 12 := .split 6 0x904140314310403143104031 4 7 (-82245317542915) box13231_4_gram49 box13231_4_gram50
private theorem box13231_4_gram48_checked : box13231_4_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram42_right = true :=
  Tree.checkToFrom_split_eq box13231_4_gram48_run box13231_4_gram48_left_eq box13231_4_gram48_right_eq box13231_4_gram49_checked box13231_4_gram50_checked

def box13231_4_gram42 : Tree 12 := .split 4 0xb041a9b7b1a7ba74 3 4 (88303735957384) box13231_4_gram43 box13231_4_gram48
private theorem box13231_4_gram42_checked : box13231_4_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram42_run box13231_4_gram42_left_eq box13231_4_gram42_right_eq box13231_4_gram43_checked box13231_4_gram48_checked

private def box13231_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram41_right.bind (run row13231Orientation.signs 3 0xba7474baba74))).map Grid.toRows)
private def box13231_4_gram51_run0 : Option (Grid 12) := box13231_4_gram51_run0Rows.map Grid.ofRows
private theorem box13231_4_gram51_run0_eq : (box13231_4_gram41_right.bind (run row13231Orientation.signs 3 0xba7474baba74)) = box13231_4_gram51_run0 := by decide +kernel

private theorem box13231_4_gram51_run : box13231_4_gram41_right.bind (run row13231Orientation.signs 3 0xba7474baba74) = box13231_4_gram51_run0 :=
  box13231_4_gram51_run0_eq

def box13231_4_gram51 : Tree 12 := .close 3 0xba7474baba74
private theorem box13231_4_gram51_checked : box13231_4_gram51.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram51_run (by decide +kernel)

def box13231_4_gram41 : Tree 12 := .split 0 0x0 4 7 (-60798525004580) box13231_4_gram42 box13231_4_gram51
private theorem box13231_4_gram41_checked : box13231_4_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box13231_4_gram41_run box13231_4_gram41_left_eq box13231_4_gram41_right_eq box13231_4_gram42_checked box13231_4_gram51_checked

def box13231_4_gram25 : Tree 12 := .split 0 0x0 3 4 (64837470614226) box13231_4_gram26 box13231_4_gram41
theorem box13231_4_gram25_checked : box13231_4_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box13231_4_gram25_run box13231_4_gram25_left_eq box13231_4_gram25_right_eq box13231_4_gram26_checked box13231_4_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
