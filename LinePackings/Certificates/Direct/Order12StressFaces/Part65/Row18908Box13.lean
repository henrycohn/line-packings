module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18908 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18908_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18908Pattern row18908Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box18908_13_start : Option (Grid 12) := box18908_13_startRows.map Grid.ofRows
private theorem box18908_13_start_eq : (some (angleStart row18908Pattern row18908Cuts (208590549928640, 208959985835573))) = box18908_13_start := by decide +kernel

private def box18908_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_13_start.bind (run row18908Orientation.signs 32 0x823021303210b4a8b1a7b1a575a481a471a4a374a1748174215375a174a154a1a4715471321075a471a4a174215374a121303210a174215374a1a47154712130321075a4a1742153325121303210))).map Grid.toRows)
private def box18908_13_gram0_run0 : Option (Grid 12) := box18908_13_gram0_run0Rows.map Grid.ofRows
private theorem box18908_13_gram0_run0_eq : (box18908_13_start.bind (run row18908Orientation.signs 32 0x823021303210b4a8b1a7b1a575a481a471a4a374a1748174215375a174a154a1a4715471321075a471a4a174215374a121303210a174215374a1a47154712130321075a4a1742153325121303210)) = box18908_13_gram0_run0 := by decide +kernel

private def box18908_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_13_gram0_run0.bind (run row18908Orientation.signs 7 0x823021303210b4a8b1a7b1a575a4))).map Grid.toRows)
private def box18908_13_gram0_run32 : Option (Grid 12) := box18908_13_gram0_run32Rows.map Grid.ofRows
private theorem box18908_13_gram0_run32_eq : (box18908_13_gram0_run0.bind (run row18908Orientation.signs 7 0x823021303210b4a8b1a7b1a575a4)) = box18908_13_gram0_run32 := by decide +kernel

private theorem box18908_13_gram0_run : box18908_13_start.bind (run row18908Orientation.signs 39 0x823021303210b4a8b1a7b1a575a481a471a4a374a1748174215375a174a154a1a4715471321075a471a4a174215374a121303210a174215374a1a47154712130321075a4a1742153325121303210) = box18908_13_gram0_run32 :=
  run_from_eq row18908Orientation.signs 32 7 0x823021303210b4a8b1a7b1a575a481a471a4a374a1748174215375a174a154a1a4715471321075a471a4a174215374a121303210a174215374a1a47154712130321075a4a1742153325121303210 box18908_13_gram0_run0_eq (box18908_13_gram0_run32_eq)

private def box18908_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_13_gram0_run32 0 0 2 8 (-25351641761774) false).map Grid.toRows)
private def box18908_13_gram0_left : Option (Grid 12) := box18908_13_gram0_leftRows.map Grid.ofRows
private theorem box18908_13_gram0_left_eq : splitChild? row18908Orientation.signs box18908_13_gram0_run32 0 0 2 8 (-25351641761774) false = box18908_13_gram0_left := by decide +kernel

private def box18908_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_13_gram0_run32 0 0 2 8 (-25351641761774) true).map Grid.toRows)
private def box18908_13_gram0_right : Option (Grid 12) := box18908_13_gram0_rightRows.map Grid.ofRows
private theorem box18908_13_gram0_right_eq : splitChild? row18908Orientation.signs box18908_13_gram0_run32 0 0 2 8 (-25351641761774) true = box18908_13_gram0_right := by decide +kernel

private def box18908_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_13_gram0_left.bind (run row18908Orientation.signs 15 0x21303210a285825321532130321021532130321021532130321021533210))).map Grid.toRows)
private def box18908_13_gram1_run0 : Option (Grid 12) := box18908_13_gram1_run0Rows.map Grid.ofRows
private theorem box18908_13_gram1_run0_eq : (box18908_13_gram0_left.bind (run row18908Orientation.signs 15 0x21303210a285825321532130321021532130321021532130321021533210)) = box18908_13_gram1_run0 := by decide +kernel

private theorem box18908_13_gram1_run : box18908_13_gram0_left.bind (run row18908Orientation.signs 15 0x21303210a285825321532130321021532130321021532130321021533210) = box18908_13_gram1_run0 :=
  box18908_13_gram1_run0_eq

private def box18908_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_13_gram1_run0 0 0 2 7 (28679597527549) false).map Grid.toRows)
private def box18908_13_gram1_left : Option (Grid 12) := box18908_13_gram1_leftRows.map Grid.ofRows
private theorem box18908_13_gram1_left_eq : splitChild? row18908Orientation.signs box18908_13_gram1_run0 0 0 2 7 (28679597527549) false = box18908_13_gram1_left := by decide +kernel

private def box18908_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_13_gram1_run0 0 0 2 7 (28679597527549) true).map Grid.toRows)
private def box18908_13_gram1_right : Option (Grid 12) := box18908_13_gram1_rightRows.map Grid.ofRows
private theorem box18908_13_gram1_right_eq : splitChild? row18908Orientation.signs box18908_13_gram1_run0 0 0 2 7 (28679597527549) true = box18908_13_gram1_right := by decide +kernel

private def box18908_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_13_gram1_left.bind (run row18908Orientation.signs 5 0x72a5b271a27172a572b3))).map Grid.toRows)
private def box18908_13_gram2_run0 : Option (Grid 12) := box18908_13_gram2_run0Rows.map Grid.ofRows
private theorem box18908_13_gram2_run0_eq : (box18908_13_gram1_left.bind (run row18908Orientation.signs 5 0x72a5b271a27172a572b3)) = box18908_13_gram2_run0 := by decide +kernel

private theorem box18908_13_gram2_run : box18908_13_gram1_left.bind (run row18908Orientation.signs 5 0x72a5b271a27172a572b3) = box18908_13_gram2_run0 :=
  box18908_13_gram2_run0_eq

private def box18908_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_13_gram2_run0 0 0 1 11 (51463345282109) false).map Grid.toRows)
private def box18908_13_gram2_left : Option (Grid 12) := box18908_13_gram2_leftRows.map Grid.ofRows
private theorem box18908_13_gram2_left_eq : splitChild? row18908Orientation.signs box18908_13_gram2_run0 0 0 1 11 (51463345282109) false = box18908_13_gram2_left := by decide +kernel

private def box18908_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_13_gram2_run0 0 0 1 11 (51463345282109) true).map Grid.toRows)
private def box18908_13_gram2_right : Option (Grid 12) := box18908_13_gram2_rightRows.map Grid.ofRows
private theorem box18908_13_gram2_right_eq : splitChild? row18908Orientation.signs box18908_13_gram2_run0 0 0 1 11 (51463345282109) true = box18908_13_gram2_right := by decide +kernel

private def box18908_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_13_gram2_left.bind (run row18908Orientation.signs 32 0x875287328532534143212130321082ba42b732b721b743a772a5a275b184817475b372b3b253b572b1728752a3b1b7a172a1b471b271a2714271b5312130321082baa2b821b7b5a772b38253b172b7a172a1b271a2712130321082ba21b772b3b172b7a172a1b271a27172b3b172b7a1b172))).map Grid.toRows)
private def box18908_13_gram3_run0 : Option (Grid 12) := box18908_13_gram3_run0Rows.map Grid.ofRows
private theorem box18908_13_gram3_run0_eq : (box18908_13_gram2_left.bind (run row18908Orientation.signs 32 0x875287328532534143212130321082ba42b732b721b743a772a5a275b184817475b372b3b253b572b1728752a3b1b7a172a1b471b271a2714271b5312130321082baa2b821b7b5a772b38253b172b7a172a1b271a2712130321082ba21b772b3b172b7a172a1b271a27172b3b172b7a1b172)) = box18908_13_gram3_run0 := by decide +kernel

private def box18908_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_13_gram3_run0.bind (run row18908Orientation.signs 25 0x875287328532534143212130321082ba42b732b721b743a772a5a275b184817475b372b3b253b572b1728752a3b1b7a172a1))).map Grid.toRows)
private def box18908_13_gram3_run32 : Option (Grid 12) := box18908_13_gram3_run32Rows.map Grid.ofRows
private theorem box18908_13_gram3_run32_eq : (box18908_13_gram3_run0.bind (run row18908Orientation.signs 25 0x875287328532534143212130321082ba42b732b721b743a772a5a275b184817475b372b3b253b572b1728752a3b1b7a172a1)) = box18908_13_gram3_run32 := by decide +kernel

private theorem box18908_13_gram3_run : box18908_13_gram2_left.bind (run row18908Orientation.signs 57 0x875287328532534143212130321082ba42b732b721b743a772a5a275b184817475b372b3b253b572b1728752a3b1b7a172a1b471b271a2714271b5312130321082baa2b821b7b5a772b38253b172b7a172a1b271a2712130321082ba21b772b3b172b7a172a1b271a27172b3b172b7a1b172) = box18908_13_gram3_run32 :=
  run_from_eq row18908Orientation.signs 32 25 0x875287328532534143212130321082ba42b732b721b743a772a5a275b184817475b372b3b253b572b1728752a3b1b7a172a1b471b271a2714271b5312130321082baa2b821b7b5a772b38253b172b7a172a1b271a2712130321082ba21b772b3b172b7a172a1b271a27172b3b172b7a1b172 box18908_13_gram3_run0_eq (box18908_13_gram3_run32_eq)

def box18908_13_gram3 : Tree 12 := .close 57 0x875287328532534143212130321082ba42b732b721b743a772a5a275b184817475b372b3b253b572b1728752a3b1b7a172a1b471b271a2714271b5312130321082baa2b821b7b5a772b38253b172b7a172a1b271a2712130321082ba21b772b3b172b7a172a1b271a27172b3b172b7a1b172
private theorem box18908_13_gram3_checked : box18908_13_gram3.checkToFrom row18908Orientation.signs (fun _ => false) box18908_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box18908_13_gram3_run (by decide +kernel)

private def box18908_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_13_gram2_right.bind (run row18908Orientation.signs 1 0xb721))).map Grid.toRows)
private def box18908_13_gram4_run0 : Option (Grid 12) := box18908_13_gram4_run0Rows.map Grid.ofRows
private theorem box18908_13_gram4_run0_eq : (box18908_13_gram2_right.bind (run row18908Orientation.signs 1 0xb721)) = box18908_13_gram4_run0 := by decide +kernel

private theorem box18908_13_gram4_run : box18908_13_gram2_right.bind (run row18908Orientation.signs 1 0xb721) = box18908_13_gram4_run0 :=
  box18908_13_gram4_run0_eq

def box18908_13_gram4 : Tree 12 := .close 1 0xb721
private theorem box18908_13_gram4_checked : box18908_13_gram4.checkToFrom row18908Orientation.signs (fun _ => false) box18908_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box18908_13_gram4_run (by decide +kernel)

def box18908_13_gram2 : Tree 12 := .split 5 0x72a5b271a27172a572b3 1 11 (51463345282109) box18908_13_gram3 box18908_13_gram4
private theorem box18908_13_gram2_checked : box18908_13_gram2.checkToFrom row18908Orientation.signs (fun _ => false) box18908_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box18908_13_gram2_run box18908_13_gram2_left_eq box18908_13_gram2_right_eq box18908_13_gram3_checked box18908_13_gram4_checked

private def box18908_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_13_gram1_right.bind (run row18908Orientation.signs 19 0x852082baa2b8a285a2738253321082ba217572b3b273a27375327251502121303210217572b3))).map Grid.toRows)
private def box18908_13_gram5_run0 : Option (Grid 12) := box18908_13_gram5_run0Rows.map Grid.ofRows
private theorem box18908_13_gram5_run0_eq : (box18908_13_gram1_right.bind (run row18908Orientation.signs 19 0x852082baa2b8a285a2738253321082ba217572b3b273a27375327251502121303210217572b3)) = box18908_13_gram5_run0 := by decide +kernel

private theorem box18908_13_gram5_run : box18908_13_gram1_right.bind (run row18908Orientation.signs 19 0x852082baa2b8a285a2738253321082ba217572b3b273a27375327251502121303210217572b3) = box18908_13_gram5_run0 :=
  box18908_13_gram5_run0_eq

def box18908_13_gram5 : Tree 12 := .close 19 0x852082baa2b8a285a2738253321082ba217572b3b273a27375327251502121303210217572b3
private theorem box18908_13_gram5_checked : box18908_13_gram5.checkToFrom row18908Orientation.signs (fun _ => false) box18908_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box18908_13_gram5_run (by decide +kernel)

def box18908_13_gram1 : Tree 12 := .split 15 0x21303210a285825321532130321021532130321021532130321021533210 2 7 (28679597527549) box18908_13_gram2 box18908_13_gram5
private theorem box18908_13_gram1_checked : box18908_13_gram1.checkToFrom row18908Orientation.signs (fun _ => false) box18908_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box18908_13_gram1_run box18908_13_gram1_left_eq box18908_13_gram1_right_eq box18908_13_gram2_checked box18908_13_gram5_checked

private def box18908_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_13_gram0_right.bind (run row18908Orientation.signs 5 0x81328231213081203210))).map Grid.toRows)
private def box18908_13_gram6_run0 : Option (Grid 12) := box18908_13_gram6_run0Rows.map Grid.ofRows
private theorem box18908_13_gram6_run0_eq : (box18908_13_gram0_right.bind (run row18908Orientation.signs 5 0x81328231213081203210)) = box18908_13_gram6_run0 := by decide +kernel

private theorem box18908_13_gram6_run : box18908_13_gram0_right.bind (run row18908Orientation.signs 5 0x81328231213081203210) = box18908_13_gram6_run0 :=
  box18908_13_gram6_run0_eq

def box18908_13_gram6 : Tree 12 := .close 5 0x81328231213081203210
private theorem box18908_13_gram6_checked : box18908_13_gram6.checkToFrom row18908Orientation.signs (fun _ => false) box18908_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box18908_13_gram6_run (by decide +kernel)

def box18908_13_gram0 : Tree 12 := .split 39 0x823021303210b4a8b1a7b1a575a481a471a4a374a1748174215375a174a154a1a4715471321075a471a4a174215374a121303210a174215374a1a47154712130321075a4a1742153325121303210 2 8 (-25351641761774) box18908_13_gram1 box18908_13_gram6
private theorem box18908_13_gram0_checked : box18908_13_gram0.checkToFrom row18908Orientation.signs (fun _ => false) box18908_13_start = true :=
  Tree.checkToFrom_split_eq box18908_13_gram0_run box18908_13_gram0_left_eq box18908_13_gram0_right_eq box18908_13_gram1_checked box18908_13_gram6_checked

def box18908_13 : CoherenceTree 12 := .box box18908_13_gram0

theorem box18908_13_checked : box18908_13.withAngles row18908Pattern row18908Orientation.signs row18908Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18908Pattern) (s := row18908Orientation.signs) (cuts := row18908Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box18908_13_gram0)
    box18908_13_start_eq box18908_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
