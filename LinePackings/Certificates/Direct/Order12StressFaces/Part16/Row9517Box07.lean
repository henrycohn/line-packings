module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9517 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9517_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9517Pattern row9517Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box9517_7_start : Option (Grid 12) := box9517_7_startRows.map Grid.ofRows
private theorem box9517_7_start_eq : (some (angleStart row9517Pattern row9517Cuts (206373934487043, 206743370393976))) = box9517_7_start := by decide +kernel

private def box9517_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_start.bind (run row9517Orientation.signs 26 0x403143804310403143804310403143804310403143804310403143804310321092baba75403143802140431075ba85b750424021))).map Grid.toRows)
private def box9517_7_gram0_run0 : Option (Grid 12) := box9517_7_gram0_run0Rows.map Grid.ofRows
private theorem box9517_7_gram0_run0_eq : (box9517_7_start.bind (run row9517Orientation.signs 26 0x403143804310403143804310403143804310403143804310403143804310321092baba75403143802140431075ba85b750424021)) = box9517_7_gram0_run0 := by decide +kernel

private theorem box9517_7_gram0_run : box9517_7_start.bind (run row9517Orientation.signs 26 0x403143804310403143804310403143804310403143804310403143804310321092baba75403143802140431075ba85b750424021) = box9517_7_gram0_run0 :=
  box9517_7_gram0_run0_eq

private def box9517_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram0_run0 0 0 5 6 (113944985933378) false).map Grid.toRows)
private def box9517_7_gram0_left : Option (Grid 12) := box9517_7_gram0_leftRows.map Grid.ofRows
private theorem box9517_7_gram0_left_eq : splitChild? row9517Orientation.signs box9517_7_gram0_run0 0 0 5 6 (113944985933378) false = box9517_7_gram0_left := by decide +kernel

private def box9517_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram0_run0 0 0 5 6 (113944985933378) true).map Grid.toRows)
private def box9517_7_gram0_right : Option (Grid 12) := box9517_7_gram0_rightRows.map Grid.ofRows
private theorem box9517_7_gram0_right_eq : splitChild? row9517Orientation.signs box9517_7_gram0_run0 0 0 5 6 (113944985933378) true = box9517_7_gram0_right := by decide +kernel

private def box9517_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram0_left.bind (run row9517Orientation.signs 20 0x8143403143803240431040314380431040314380431040314380431040314310b265403143804310))).map Grid.toRows)
private def box9517_7_gram1_run0 : Option (Grid 12) := box9517_7_gram1_run0Rows.map Grid.ofRows
private theorem box9517_7_gram1_run0_eq : (box9517_7_gram0_left.bind (run row9517Orientation.signs 20 0x8143403143803240431040314380431040314380431040314380431040314310b265403143804310)) = box9517_7_gram1_run0 := by decide +kernel

private theorem box9517_7_gram1_run : box9517_7_gram0_left.bind (run row9517Orientation.signs 20 0x8143403143803240431040314380431040314380431040314380431040314310b265403143804310) = box9517_7_gram1_run0 :=
  box9517_7_gram1_run0_eq

private def box9517_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram1_run0 0 0 6 9 (-116139792878994) false).map Grid.toRows)
private def box9517_7_gram1_left : Option (Grid 12) := box9517_7_gram1_leftRows.map Grid.ofRows
private theorem box9517_7_gram1_left_eq : splitChild? row9517Orientation.signs box9517_7_gram1_run0 0 0 6 9 (-116139792878994) false = box9517_7_gram1_left := by decide +kernel

private def box9517_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram1_run0 0 0 6 9 (-116139792878994) true).map Grid.toRows)
private def box9517_7_gram1_right : Option (Grid 12) := box9517_7_gram1_rightRows.map Grid.ofRows
private theorem box9517_7_gram1_right_eq : splitChild? row9517Orientation.signs box9517_7_gram1_run0 0 0 6 9 (-116139792878994) true = box9517_7_gram1_right := by decide +kernel

private def box9517_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram1_left.bind (run row9517Orientation.signs 5 0x97a575ba82b6608486b9))).map Grid.toRows)
private def box9517_7_gram2_run0 : Option (Grid 12) := box9517_7_gram2_run0Rows.map Grid.ofRows
private theorem box9517_7_gram2_run0_eq : (box9517_7_gram1_left.bind (run row9517Orientation.signs 5 0x97a575ba82b6608486b9)) = box9517_7_gram2_run0 := by decide +kernel

private theorem box9517_7_gram2_run : box9517_7_gram1_left.bind (run row9517Orientation.signs 5 0x97a575ba82b6608486b9) = box9517_7_gram2_run0 :=
  box9517_7_gram2_run0_eq

private def box9517_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram2_run0 0 0 5 6 (67545793703079) false).map Grid.toRows)
private def box9517_7_gram2_left : Option (Grid 12) := box9517_7_gram2_leftRows.map Grid.ofRows
private theorem box9517_7_gram2_left_eq : splitChild? row9517Orientation.signs box9517_7_gram2_run0 0 0 5 6 (67545793703079) false = box9517_7_gram2_left := by decide +kernel

private def box9517_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram2_run0 0 0 5 6 (67545793703079) true).map Grid.toRows)
private def box9517_7_gram2_right : Option (Grid 12) := box9517_7_gram2_rightRows.map Grid.ofRows
private theorem box9517_7_gram2_right_eq : splitChild? row9517Orientation.signs box9517_7_gram2_run0 0 0 5 6 (67545793703079) true = box9517_7_gram2_right := by decide +kernel

private def box9517_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram2_left.bind (run row9517Orientation.signs 20 0x8730872082b972b980b970b990b8b09890b7b9a597a5ba92b062904275a99765926587b365b2b265))).map Grid.toRows)
private def box9517_7_gram3_run0 : Option (Grid 12) := box9517_7_gram3_run0Rows.map Grid.ofRows
private theorem box9517_7_gram3_run0_eq : (box9517_7_gram2_left.bind (run row9517Orientation.signs 20 0x8730872082b972b980b970b990b8b09890b7b9a597a5ba92b062904275a99765926587b365b2b265)) = box9517_7_gram3_run0 := by decide +kernel

private theorem box9517_7_gram3_run : box9517_7_gram2_left.bind (run row9517Orientation.signs 20 0x8730872082b972b980b970b990b8b09890b7b9a597a5ba92b062904275a99765926587b365b2b265) = box9517_7_gram3_run0 :=
  box9517_7_gram3_run0_eq

def box9517_7_gram3 : Tree 12 := .close 20 0x8730872082b972b980b970b990b8b09890b7b9a597a5ba92b062904275a99765926587b365b2b265
private theorem box9517_7_gram3_checked : box9517_7_gram3.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box9517_7_gram3_run (by decide +kernel)

private def box9517_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram2_right.bind (run row9517Orientation.signs 32 0x908290429041823182302130321092ba82b9ba9792769176217672b597a5ba75b9759675b265619492ba75a965a9a697917697a5ba75967575a997a575a99765))).map Grid.toRows)
private def box9517_7_gram4_run0 : Option (Grid 12) := box9517_7_gram4_run0Rows.map Grid.ofRows
private theorem box9517_7_gram4_run0_eq : (box9517_7_gram2_right.bind (run row9517Orientation.signs 32 0x908290429041823182302130321092ba82b9ba9792769176217672b597a5ba75b9759675b265619492ba75a965a9a697917697a5ba75967575a997a575a99765)) = box9517_7_gram4_run0 := by decide +kernel

private theorem box9517_7_gram4_run : box9517_7_gram2_right.bind (run row9517Orientation.signs 32 0x908290429041823182302130321092ba82b9ba9792769176217672b597a5ba75b9759675b265619492ba75a965a9a697917697a5ba75967575a997a575a99765) = box9517_7_gram4_run0 :=
  box9517_7_gram4_run0_eq

def box9517_7_gram4 : Tree 12 := .close 32 0x908290429041823182302130321092ba82b9ba9792769176217672b597a5ba75b9759675b265619492ba75a965a9a697917697a5ba75967575a997a575a99765
private theorem box9517_7_gram4_checked : box9517_7_gram4.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box9517_7_gram4_run (by decide +kernel)

def box9517_7_gram2 : Tree 12 := .split 5 0x97a575ba82b6608486b9 5 6 (67545793703079) box9517_7_gram3 box9517_7_gram4
private theorem box9517_7_gram2_checked : box9517_7_gram2.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box9517_7_gram2_run box9517_7_gram2_left_eq box9517_7_gram2_right_eq box9517_7_gram3_checked box9517_7_gram4_checked

private def box9517_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram1_right.bind (run row9517Orientation.signs 6 0x608486948241324021304310))).map Grid.toRows)
private def box9517_7_gram5_run0 : Option (Grid 12) := box9517_7_gram5_run0Rows.map Grid.ofRows
private theorem box9517_7_gram5_run0_eq : (box9517_7_gram1_right.bind (run row9517Orientation.signs 6 0x608486948241324021304310)) = box9517_7_gram5_run0 := by decide +kernel

private theorem box9517_7_gram5_run : box9517_7_gram1_right.bind (run row9517Orientation.signs 6 0x608486948241324021304310) = box9517_7_gram5_run0 :=
  box9517_7_gram5_run0_eq

private def box9517_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram5_run0 0 0 5 6 (67545793703079) false).map Grid.toRows)
private def box9517_7_gram5_left : Option (Grid 12) := box9517_7_gram5_leftRows.map Grid.ofRows
private theorem box9517_7_gram5_left_eq : splitChild? row9517Orientation.signs box9517_7_gram5_run0 0 0 5 6 (67545793703079) false = box9517_7_gram5_left := by decide +kernel

private def box9517_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram5_run0 0 0 5 6 (67545793703079) true).map Grid.toRows)
private def box9517_7_gram5_right : Option (Grid 12) := box9517_7_gram5_rightRows.map Grid.ofRows
private theorem box9517_7_gram5_right_eq : splitChild? row9517Orientation.signs box9517_7_gram5_run0 0 0 5 6 (67545793703079) true = box9517_7_gram5_right := by decide +kernel

private def box9517_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram5_left.bind (run row9517Orientation.signs 7 0xb26565b2b26565b2b26565b2b265))).map Grid.toRows)
private def box9517_7_gram6_run0 : Option (Grid 12) := box9517_7_gram6_run0Rows.map Grid.ofRows
private theorem box9517_7_gram6_run0_eq : (box9517_7_gram5_left.bind (run row9517Orientation.signs 7 0xb26565b2b26565b2b26565b2b265)) = box9517_7_gram6_run0 := by decide +kernel

private theorem box9517_7_gram6_run : box9517_7_gram5_left.bind (run row9517Orientation.signs 7 0xb26565b2b26565b2b26565b2b265) = box9517_7_gram6_run0 :=
  box9517_7_gram6_run0_eq

private def box9517_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram6_run0 0 0 6 9 (-70838004121503) false).map Grid.toRows)
private def box9517_7_gram6_left : Option (Grid 12) := box9517_7_gram6_leftRows.map Grid.ofRows
private theorem box9517_7_gram6_left_eq : splitChild? row9517Orientation.signs box9517_7_gram6_run0 0 0 6 9 (-70838004121503) false = box9517_7_gram6_left := by decide +kernel

private def box9517_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram6_run0 0 0 6 9 (-70838004121503) true).map Grid.toRows)
private def box9517_7_gram6_right : Option (Grid 12) := box9517_7_gram6_rightRows.map Grid.ofRows
private theorem box9517_7_gram6_right_eq : splitChild? row9517Orientation.signs box9517_7_gram6_run0 0 0 6 9 (-70838004121503) true = box9517_7_gram6_right := by decide +kernel

private def box9517_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram6_left.bind (run row9517Orientation.signs 19 0x40828042823140314380213043103210218481434382408282b992b682b6b965b265926565b2))).map Grid.toRows)
private def box9517_7_gram7_run0 : Option (Grid 12) := box9517_7_gram7_run0Rows.map Grid.ofRows
private theorem box9517_7_gram7_run0_eq : (box9517_7_gram6_left.bind (run row9517Orientation.signs 19 0x40828042823140314380213043103210218481434382408282b992b682b6b965b265926565b2)) = box9517_7_gram7_run0 := by decide +kernel

private theorem box9517_7_gram7_run : box9517_7_gram6_left.bind (run row9517Orientation.signs 19 0x40828042823140314380213043103210218481434382408282b992b682b6b965b265926565b2) = box9517_7_gram7_run0 :=
  box9517_7_gram7_run0_eq

def box9517_7_gram7 : Tree 12 := .close 19 0x40828042823140314380213043103210218481434382408282b992b682b6b965b265926565b2
private theorem box9517_7_gram7_checked : box9517_7_gram7.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box9517_7_gram7_run (by decide +kernel)

private def box9517_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram6_right.bind (run row9517Orientation.signs 3 0x86b9b9658694))).map Grid.toRows)
private def box9517_7_gram8_run0 : Option (Grid 12) := box9517_7_gram8_run0Rows.map Grid.ofRows
private theorem box9517_7_gram8_run0_eq : (box9517_7_gram6_right.bind (run row9517Orientation.signs 3 0x86b9b9658694)) = box9517_7_gram8_run0 := by decide +kernel

private theorem box9517_7_gram8_run : box9517_7_gram6_right.bind (run row9517Orientation.signs 3 0x86b9b9658694) = box9517_7_gram8_run0 :=
  box9517_7_gram8_run0_eq

def box9517_7_gram8 : Tree 12 := .close 3 0x86b9b9658694
private theorem box9517_7_gram8_checked : box9517_7_gram8.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box9517_7_gram8_run (by decide +kernel)

def box9517_7_gram6 : Tree 12 := .split 7 0xb26565b2b26565b2b26565b2b265 6 9 (-70838004121503) box9517_7_gram7 box9517_7_gram8
private theorem box9517_7_gram6_checked : box9517_7_gram6.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box9517_7_gram6_run box9517_7_gram6_left_eq box9517_7_gram6_right_eq box9517_7_gram7_checked box9517_7_gram8_checked

private def box9517_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram5_right.bind (run row9517Orientation.signs 1 0xb062))).map Grid.toRows)
private def box9517_7_gram9_run0 : Option (Grid 12) := box9517_7_gram9_run0Rows.map Grid.ofRows
private theorem box9517_7_gram9_run0_eq : (box9517_7_gram5_right.bind (run row9517Orientation.signs 1 0xb062)) = box9517_7_gram9_run0 := by decide +kernel

private theorem box9517_7_gram9_run : box9517_7_gram5_right.bind (run row9517Orientation.signs 1 0xb062) = box9517_7_gram9_run0 :=
  box9517_7_gram9_run0_eq

private def box9517_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram9_run0 0 0 6 9 (-70838004121503) false).map Grid.toRows)
private def box9517_7_gram9_left : Option (Grid 12) := box9517_7_gram9_leftRows.map Grid.ofRows
private theorem box9517_7_gram9_left_eq : splitChild? row9517Orientation.signs box9517_7_gram9_run0 0 0 6 9 (-70838004121503) false = box9517_7_gram9_left := by decide +kernel

private def box9517_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram9_run0 0 0 6 9 (-70838004121503) true).map Grid.toRows)
private def box9517_7_gram9_right : Option (Grid 12) := box9517_7_gram9_rightRows.map Grid.ofRows
private theorem box9517_7_gram9_right_eq : splitChild? row9517Orientation.signs box9517_7_gram9_run0 0 0 6 9 (-70838004121503) true = box9517_7_gram9_right := by decide +kernel

private theorem box9517_7_gram10_run : box9517_7_gram9_left.bind (run row9517Orientation.signs 0 0x0) = box9517_7_gram9_left :=
  run_from_zero row9517Orientation.signs 0 box9517_7_gram9_left

private def box9517_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram9_left 0 0 5 6 (90745389818228) false).map Grid.toRows)
private def box9517_7_gram10_left : Option (Grid 12) := box9517_7_gram10_leftRows.map Grid.ofRows
private theorem box9517_7_gram10_left_eq : splitChild? row9517Orientation.signs box9517_7_gram9_left 0 0 5 6 (90745389818228) false = box9517_7_gram10_left := by decide +kernel

private def box9517_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram9_left 0 0 5 6 (90745389818228) true).map Grid.toRows)
private def box9517_7_gram10_right : Option (Grid 12) := box9517_7_gram10_rightRows.map Grid.ofRows
private theorem box9517_7_gram10_right_eq : splitChild? row9517Orientation.signs box9517_7_gram9_left 0 0 5 6 (90745389818228) true = box9517_7_gram10_right := by decide +kernel

private def box9517_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram10_left.bind (run row9517Orientation.signs 2 0xb062b265))).map Grid.toRows)
private def box9517_7_gram11_run0 : Option (Grid 12) := box9517_7_gram11_run0Rows.map Grid.ofRows
private theorem box9517_7_gram11_run0_eq : (box9517_7_gram10_left.bind (run row9517Orientation.signs 2 0xb062b265)) = box9517_7_gram11_run0 := by decide +kernel

private theorem box9517_7_gram11_run : box9517_7_gram10_left.bind (run row9517Orientation.signs 2 0xb062b265) = box9517_7_gram11_run0 :=
  box9517_7_gram11_run0_eq

private def box9517_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram11_run0 0 0 6 9 (-93488898500249) false).map Grid.toRows)
private def box9517_7_gram11_left : Option (Grid 12) := box9517_7_gram11_leftRows.map Grid.ofRows
private theorem box9517_7_gram11_left_eq : splitChild? row9517Orientation.signs box9517_7_gram11_run0 0 0 6 9 (-93488898500249) false = box9517_7_gram11_left := by decide +kernel

private def box9517_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram11_run0 0 0 6 9 (-93488898500249) true).map Grid.toRows)
private def box9517_7_gram11_right : Option (Grid 12) := box9517_7_gram11_rightRows.map Grid.ofRows
private theorem box9517_7_gram11_right_eq : splitChild? row9517Orientation.signs box9517_7_gram11_run0 0 0 6 9 (-93488898500249) true = box9517_7_gram11_right := by decide +kernel

private def box9517_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram11_left.bind (run row9517Orientation.signs 5 0x75a997a575a997a59761))).map Grid.toRows)
private def box9517_7_gram12_run0 : Option (Grid 12) := box9517_7_gram12_run0Rows.map Grid.ofRows
private theorem box9517_7_gram12_run0_eq : (box9517_7_gram11_left.bind (run row9517Orientation.signs 5 0x75a997a575a997a59761)) = box9517_7_gram12_run0 := by decide +kernel

private theorem box9517_7_gram12_run : box9517_7_gram11_left.bind (run row9517Orientation.signs 5 0x75a997a575a997a59761) = box9517_7_gram12_run0 :=
  box9517_7_gram12_run0_eq

private def box9517_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram12_run0 0 0 5 6 (79145591760653) false).map Grid.toRows)
private def box9517_7_gram12_left : Option (Grid 12) := box9517_7_gram12_leftRows.map Grid.ofRows
private theorem box9517_7_gram12_left_eq : splitChild? row9517Orientation.signs box9517_7_gram12_run0 0 0 5 6 (79145591760653) false = box9517_7_gram12_left := by decide +kernel

private def box9517_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram12_run0 0 0 5 6 (79145591760653) true).map Grid.toRows)
private def box9517_7_gram12_right : Option (Grid 12) := box9517_7_gram12_rightRows.map Grid.ofRows
private theorem box9517_7_gram12_right_eq : splitChild? row9517Orientation.signs box9517_7_gram12_run0 0 0 5 6 (79145591760653) true = box9517_7_gram12_right := by decide +kernel

private def box9517_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram12_left.bind (run row9517Orientation.signs 28 0x75a9b09890b7749697a575a9b09890b797a575a9b09890b797a5976175a9917697a5708375a9b09897a587b3b062904275a997a5b2659265))).map Grid.toRows)
private def box9517_7_gram13_run0 : Option (Grid 12) := box9517_7_gram13_run0Rows.map Grid.ofRows
private theorem box9517_7_gram13_run0_eq : (box9517_7_gram12_left.bind (run row9517Orientation.signs 28 0x75a9b09890b7749697a575a9b09890b797a575a9b09890b797a5976175a9917697a5708375a9b09897a587b3b062904275a997a5b2659265)) = box9517_7_gram13_run0 := by decide +kernel

private theorem box9517_7_gram13_run : box9517_7_gram12_left.bind (run row9517Orientation.signs 28 0x75a9b09890b7749697a575a9b09890b797a575a9b09890b797a5976175a9917697a5708375a9b09897a587b3b062904275a997a5b2659265) = box9517_7_gram13_run0 :=
  box9517_7_gram13_run0_eq

private def box9517_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram13_run0 0 0 6 9 (-104814345689622) false).map Grid.toRows)
private def box9517_7_gram13_left : Option (Grid 12) := box9517_7_gram13_leftRows.map Grid.ofRows
private theorem box9517_7_gram13_left_eq : splitChild? row9517Orientation.signs box9517_7_gram13_run0 0 0 6 9 (-104814345689622) false = box9517_7_gram13_left := by decide +kernel

private def box9517_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_7_gram13_run0 0 0 6 9 (-104814345689622) true).map Grid.toRows)
private def box9517_7_gram13_right : Option (Grid 12) := box9517_7_gram13_rightRows.map Grid.ofRows
private theorem box9517_7_gram13_right_eq : splitChild? row9517Orientation.signs box9517_7_gram13_run0 0 0 6 9 (-104814345689622) true = box9517_7_gram13_right := by decide +kernel

private def box9517_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram13_left.bind (run row9517Orientation.signs 13 0x40b8b496b9a5ba92b092904292ba90b7b47697a5ba759265ba92))).map Grid.toRows)
private def box9517_7_gram14_run0 : Option (Grid 12) := box9517_7_gram14_run0Rows.map Grid.ofRows
private theorem box9517_7_gram14_run0_eq : (box9517_7_gram13_left.bind (run row9517Orientation.signs 13 0x40b8b496b9a5ba92b092904292ba90b7b47697a5ba759265ba92)) = box9517_7_gram14_run0 := by decide +kernel

private theorem box9517_7_gram14_run : box9517_7_gram13_left.bind (run row9517Orientation.signs 13 0x40b8b496b9a5ba92b092904292ba90b7b47697a5ba759265ba92) = box9517_7_gram14_run0 :=
  box9517_7_gram14_run0_eq

def box9517_7_gram14 : Tree 12 := .close 13 0x40b8b496b9a5ba92b092904292ba90b7b47697a5ba759265ba92
private theorem box9517_7_gram14_checked : box9517_7_gram14.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box9517_7_gram14_run (by decide +kernel)

private def box9517_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram13_right.bind (run row9517Orientation.signs 5 0x431040b8b496b476b965))).map Grid.toRows)
private def box9517_7_gram15_run0 : Option (Grid 12) := box9517_7_gram15_run0Rows.map Grid.ofRows
private theorem box9517_7_gram15_run0_eq : (box9517_7_gram13_right.bind (run row9517Orientation.signs 5 0x431040b8b496b476b965)) = box9517_7_gram15_run0 := by decide +kernel

private theorem box9517_7_gram15_run : box9517_7_gram13_right.bind (run row9517Orientation.signs 5 0x431040b8b496b476b965) = box9517_7_gram15_run0 :=
  box9517_7_gram15_run0_eq

def box9517_7_gram15 : Tree 12 := .close 5 0x431040b8b496b476b965
private theorem box9517_7_gram15_checked : box9517_7_gram15.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box9517_7_gram15_run (by decide +kernel)

def box9517_7_gram13 : Tree 12 := .split 28 0x75a9b09890b7749697a575a9b09890b797a575a9b09890b797a5976175a9917697a5708375a9b09897a587b3b062904275a997a5b2659265 6 9 (-104814345689622) box9517_7_gram14 box9517_7_gram15
private theorem box9517_7_gram13_checked : box9517_7_gram13.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box9517_7_gram13_run box9517_7_gram13_left_eq box9517_7_gram13_right_eq box9517_7_gram14_checked box9517_7_gram15_checked

private def box9517_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram12_right.bind (run row9517Orientation.signs 12 0x431040b8b496b9a5b4a2ba92b062a496a695ba75b2659265))).map Grid.toRows)
private def box9517_7_gram16_run0 : Option (Grid 12) := box9517_7_gram16_run0Rows.map Grid.ofRows
private theorem box9517_7_gram16_run0_eq : (box9517_7_gram12_right.bind (run row9517Orientation.signs 12 0x431040b8b496b9a5b4a2ba92b062a496a695ba75b2659265)) = box9517_7_gram16_run0 := by decide +kernel

private theorem box9517_7_gram16_run : box9517_7_gram12_right.bind (run row9517Orientation.signs 12 0x431040b8b496b9a5b4a2ba92b062a496a695ba75b2659265) = box9517_7_gram16_run0 :=
  box9517_7_gram16_run0_eq

def box9517_7_gram16 : Tree 12 := .close 12 0x431040b8b496b9a5b4a2ba92b062a496a695ba75b2659265
private theorem box9517_7_gram16_checked : box9517_7_gram16.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box9517_7_gram16_run (by decide +kernel)

def box9517_7_gram12 : Tree 12 := .split 5 0x75a997a575a997a59761 5 6 (79145591760653) box9517_7_gram13 box9517_7_gram16
private theorem box9517_7_gram12_checked : box9517_7_gram12.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box9517_7_gram12_run box9517_7_gram12_left_eq box9517_7_gram12_right_eq box9517_7_gram13_checked box9517_7_gram16_checked

private def box9517_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram11_right.bind (run row9517Orientation.signs 7 0x8430431040b8b496b48686b9b965))).map Grid.toRows)
private def box9517_7_gram17_run0 : Option (Grid 12) := box9517_7_gram17_run0Rows.map Grid.ofRows
private theorem box9517_7_gram17_run0_eq : (box9517_7_gram11_right.bind (run row9517Orientation.signs 7 0x8430431040b8b496b48686b9b965)) = box9517_7_gram17_run0 := by decide +kernel

private theorem box9517_7_gram17_run : box9517_7_gram11_right.bind (run row9517Orientation.signs 7 0x8430431040b8b496b48686b9b965) = box9517_7_gram17_run0 :=
  box9517_7_gram17_run0_eq

def box9517_7_gram17 : Tree 12 := .close 7 0x8430431040b8b496b48686b9b965
private theorem box9517_7_gram17_checked : box9517_7_gram17.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box9517_7_gram17_run (by decide +kernel)

def box9517_7_gram11 : Tree 12 := .split 2 0xb062b265 6 9 (-93488898500249) box9517_7_gram12 box9517_7_gram17
private theorem box9517_7_gram11_checked : box9517_7_gram11.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box9517_7_gram11_run box9517_7_gram11_left_eq box9517_7_gram11_right_eq box9517_7_gram12_checked box9517_7_gram17_checked

private def box9517_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram10_right.bind (run row9517Orientation.signs 20 0x4280824082303210218481434382824140312130321082b921848143438292ba82b982b6b2659265))).map Grid.toRows)
private def box9517_7_gram18_run0 : Option (Grid 12) := box9517_7_gram18_run0Rows.map Grid.ofRows
private theorem box9517_7_gram18_run0_eq : (box9517_7_gram10_right.bind (run row9517Orientation.signs 20 0x4280824082303210218481434382824140312130321082b921848143438292ba82b982b6b2659265)) = box9517_7_gram18_run0 := by decide +kernel

private theorem box9517_7_gram18_run : box9517_7_gram10_right.bind (run row9517Orientation.signs 20 0x4280824082303210218481434382824140312130321082b921848143438292ba82b982b6b2659265) = box9517_7_gram18_run0 :=
  box9517_7_gram18_run0_eq

def box9517_7_gram18 : Tree 12 := .close 20 0x4280824082303210218481434382824140312130321082b921848143438292ba82b982b6b2659265
private theorem box9517_7_gram18_checked : box9517_7_gram18.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box9517_7_gram18_run (by decide +kernel)

def box9517_7_gram10 : Tree 12 := .split 0 0x0 5 6 (90745389818228) box9517_7_gram11 box9517_7_gram18
private theorem box9517_7_gram10_checked : box9517_7_gram10.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box9517_7_gram10_run box9517_7_gram10_left_eq box9517_7_gram10_right_eq box9517_7_gram11_checked box9517_7_gram18_checked

private def box9517_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram9_right.bind (run row9517Orientation.signs 13 0x40b8b098b096b986b4869684908460849864904186b986949164))).map Grid.toRows)
private def box9517_7_gram19_run0 : Option (Grid 12) := box9517_7_gram19_run0Rows.map Grid.ofRows
private theorem box9517_7_gram19_run0_eq : (box9517_7_gram9_right.bind (run row9517Orientation.signs 13 0x40b8b098b096b986b4869684908460849864904186b986949164)) = box9517_7_gram19_run0 := by decide +kernel

private theorem box9517_7_gram19_run : box9517_7_gram9_right.bind (run row9517Orientation.signs 13 0x40b8b098b096b986b4869684908460849864904186b986949164) = box9517_7_gram19_run0 :=
  box9517_7_gram19_run0_eq

def box9517_7_gram19 : Tree 12 := .close 13 0x40b8b098b096b986b4869684908460849864904186b986949164
private theorem box9517_7_gram19_checked : box9517_7_gram19.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box9517_7_gram19_run (by decide +kernel)

def box9517_7_gram9 : Tree 12 := .split 1 0xb062 6 9 (-70838004121503) box9517_7_gram10 box9517_7_gram19
private theorem box9517_7_gram9_checked : box9517_7_gram9.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box9517_7_gram9_run box9517_7_gram9_left_eq box9517_7_gram9_right_eq box9517_7_gram10_checked box9517_7_gram19_checked

def box9517_7_gram5 : Tree 12 := .split 6 0x608486948241324021304310 5 6 (67545793703079) box9517_7_gram6 box9517_7_gram9
private theorem box9517_7_gram5_checked : box9517_7_gram5.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box9517_7_gram5_run box9517_7_gram5_left_eq box9517_7_gram5_right_eq box9517_7_gram6_checked box9517_7_gram9_checked

def box9517_7_gram1 : Tree 12 := .split 20 0x8143403143803240431040314380431040314380431040314380431040314310b265403143804310 6 9 (-116139792878994) box9517_7_gram2 box9517_7_gram5
private theorem box9517_7_gram1_checked : box9517_7_gram1.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box9517_7_gram1_run box9517_7_gram1_left_eq box9517_7_gram1_right_eq box9517_7_gram2_checked box9517_7_gram5_checked

private def box9517_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram0_right.bind (run row9517Orientation.signs 32 0x40b8b48686b58654546365435362b062b06160314031438085403240b2a985b6b1848654635492545463814353625062603140314380854032406354546353625062403143803240ba7560848654635454635362605263426571437175614031438032404310b48774655164403143804310))).map Grid.toRows)
private def box9517_7_gram20_run0 : Option (Grid 12) := box9517_7_gram20_run0Rows.map Grid.ofRows
private theorem box9517_7_gram20_run0_eq : (box9517_7_gram0_right.bind (run row9517Orientation.signs 32 0x40b8b48686b58654546365435362b062b06160314031438085403240b2a985b6b1848654635492545463814353625062603140314380854032406354546353625062403143803240ba7560848654635454635362605263426571437175614031438032404310b48774655164403143804310)) = box9517_7_gram20_run0 := by decide +kernel

private def box9517_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_7_gram20_run0.bind (run row9517Orientation.signs 25 0x40b8b48686b58654546365435362b062b06160314031438085403240b2a985b6b18486546354925454638143536250626031))).map Grid.toRows)
private def box9517_7_gram20_run32 : Option (Grid 12) := box9517_7_gram20_run32Rows.map Grid.ofRows
private theorem box9517_7_gram20_run32_eq : (box9517_7_gram20_run0.bind (run row9517Orientation.signs 25 0x40b8b48686b58654546365435362b062b06160314031438085403240b2a985b6b18486546354925454638143536250626031)) = box9517_7_gram20_run32 := by decide +kernel

private theorem box9517_7_gram20_run : box9517_7_gram0_right.bind (run row9517Orientation.signs 57 0x40b8b48686b58654546365435362b062b06160314031438085403240b2a985b6b1848654635492545463814353625062603140314380854032406354546353625062403143803240ba7560848654635454635362605263426571437175614031438032404310b48774655164403143804310) = box9517_7_gram20_run32 :=
  run_from_eq row9517Orientation.signs 32 25 0x40b8b48686b58654546365435362b062b06160314031438085403240b2a985b6b1848654635492545463814353625062603140314380854032406354546353625062403143803240ba7560848654635454635362605263426571437175614031438032404310b48774655164403143804310 box9517_7_gram20_run0_eq (box9517_7_gram20_run32_eq)

def box9517_7_gram20 : Tree 12 := .close 57 0x40b8b48686b58654546365435362b062b06160314031438085403240b2a985b6b1848654635492545463814353625062603140314380854032406354546353625062403143803240ba7560848654635454635362605263426571437175614031438032404310b48774655164403143804310
private theorem box9517_7_gram20_checked : box9517_7_gram20.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box9517_7_gram20_run (by decide +kernel)

def box9517_7_gram0 : Tree 12 := .split 26 0x403143804310403143804310403143804310403143804310403143804310321092baba75403143802140431075ba85b750424021 5 6 (113944985933378) box9517_7_gram1 box9517_7_gram20
private theorem box9517_7_gram0_checked : box9517_7_gram0.checkToFrom row9517Orientation.signs (fun _ => false) box9517_7_start = true :=
  Tree.checkToFrom_split_eq box9517_7_gram0_run box9517_7_gram0_left_eq box9517_7_gram0_right_eq box9517_7_gram1_checked box9517_7_gram20_checked

def box9517_7 : CoherenceTree 12 := .box box9517_7_gram0

theorem box9517_7_checked : box9517_7.withAngles row9517Pattern row9517Orientation.signs row9517Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9517Pattern) (s := row9517Orientation.signs) (cuts := row9517Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box9517_7_gram0)
    box9517_7_start_eq box9517_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
