module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18908 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18908_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18908Pattern row18908Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box18908_12_start : Option (Grid 12) := box18908_12_startRows.map Grid.ofRows
private theorem box18908_12_start_eq : (some (angleStart row18908Pattern row18908Cuts (208221114021707, 208590549928640))) = box18908_12_start := by decide +kernel

private def box18908_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_12_start.bind (run row18908Orientation.signs 32 0x823021303210b1a7b1a575a481a471a4a17421533210215375a174a154a1a47154712130321075a471a4a174215374a121303210a174215374a1814021303210))).map Grid.toRows)
private def box18908_12_gram0_run0 : Option (Grid 12) := box18908_12_gram0_run0Rows.map Grid.ofRows
private theorem box18908_12_gram0_run0_eq : (box18908_12_start.bind (run row18908Orientation.signs 32 0x823021303210b1a7b1a575a481a471a4a17421533210215375a174a154a1a47154712130321075a471a4a174215374a121303210a174215374a1814021303210)) = box18908_12_gram0_run0 := by decide +kernel

private theorem box18908_12_gram0_run : box18908_12_start.bind (run row18908Orientation.signs 32 0x823021303210b1a7b1a575a481a471a4a17421533210215375a174a154a1a47154712130321075a471a4a174215374a121303210a174215374a1814021303210) = box18908_12_gram0_run0 :=
  box18908_12_gram0_run0_eq

private def box18908_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_12_gram0_run0 0 0 2 8 (-24811749830735) false).map Grid.toRows)
private def box18908_12_gram0_left : Option (Grid 12) := box18908_12_gram0_leftRows.map Grid.ofRows
private theorem box18908_12_gram0_left_eq : splitChild? row18908Orientation.signs box18908_12_gram0_run0 0 0 2 8 (-24811749830735) false = box18908_12_gram0_left := by decide +kernel

private def box18908_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_12_gram0_run0 0 0 2 8 (-24811749830735) true).map Grid.toRows)
private def box18908_12_gram0_right : Option (Grid 12) := box18908_12_gram0_rightRows.map Grid.ofRows
private theorem box18908_12_gram0_right_eq : splitChild? row18908Orientation.signs box18908_12_gram0_run0 0 0 2 8 (-24811749830735) true = box18908_12_gram0_right := by decide +kernel

private def box18908_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_12_gram0_left.bind (run row18908Orientation.signs 20 0x2130321072a5a2858253725321535021213032102153213032102153213032102130321021533210))).map Grid.toRows)
private def box18908_12_gram1_run0 : Option (Grid 12) := box18908_12_gram1_run0Rows.map Grid.ofRows
private theorem box18908_12_gram1_run0_eq : (box18908_12_gram0_left.bind (run row18908Orientation.signs 20 0x2130321072a5a2858253725321535021213032102153213032102153213032102130321021533210)) = box18908_12_gram1_run0 := by decide +kernel

private theorem box18908_12_gram1_run : box18908_12_gram0_left.bind (run row18908Orientation.signs 20 0x2130321072a5a2858253725321535021213032102153213032102153213032102130321021533210) = box18908_12_gram1_run0 :=
  box18908_12_gram1_run0_eq

private def box18908_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_12_gram1_run0 0 0 2 7 (27930885769599) false).map Grid.toRows)
private def box18908_12_gram1_left : Option (Grid 12) := box18908_12_gram1_leftRows.map Grid.ofRows
private theorem box18908_12_gram1_left_eq : splitChild? row18908Orientation.signs box18908_12_gram1_run0 0 0 2 7 (27930885769599) false = box18908_12_gram1_left := by decide +kernel

private def box18908_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_12_gram1_run0 0 0 2 7 (27930885769599) true).map Grid.toRows)
private def box18908_12_gram1_right : Option (Grid 12) := box18908_12_gram1_rightRows.map Grid.ofRows
private theorem box18908_12_gram1_right_eq : splitChild? row18908Orientation.signs box18908_12_gram1_run0 0 0 2 7 (27930885769599) true = box18908_12_gram1_right := by decide +kernel

private def box18908_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_12_gram1_left.bind (run row18908Orientation.signs 6 0x72a5b271a27172a572b3a271))).map Grid.toRows)
private def box18908_12_gram2_run0 : Option (Grid 12) := box18908_12_gram2_run0Rows.map Grid.ofRows
private theorem box18908_12_gram2_run0_eq : (box18908_12_gram1_left.bind (run row18908Orientation.signs 6 0x72a5b271a27172a572b3a271)) = box18908_12_gram2_run0 := by decide +kernel

private theorem box18908_12_gram2_run : box18908_12_gram1_left.bind (run row18908Orientation.signs 6 0x72a5b271a27172a572b3a271) = box18908_12_gram2_run0 :=
  box18908_12_gram2_run0_eq

private def box18908_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_12_gram2_run0 0 0 1 11 (51944158083722) false).map Grid.toRows)
private def box18908_12_gram2_left : Option (Grid 12) := box18908_12_gram2_leftRows.map Grid.ofRows
private theorem box18908_12_gram2_left_eq : splitChild? row18908Orientation.signs box18908_12_gram2_run0 0 0 1 11 (51944158083722) false = box18908_12_gram2_left := by decide +kernel

private def box18908_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_12_gram2_run0 0 0 1 11 (51944158083722) true).map Grid.toRows)
private def box18908_12_gram2_right : Option (Grid 12) := box18908_12_gram2_rightRows.map Grid.ofRows
private theorem box18908_12_gram2_right_eq : splitChild? row18908Orientation.signs box18908_12_gram2_run0 0 0 1 11 (51944158083722) true = box18908_12_gram2_right := by decide +kernel

private def box18908_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_12_gram2_left.bind (run row18908Orientation.signs 16 0xb172b7a172b3b172b7a172b3b172b7a172b3b172b7a172b3b172b7a1b231b172))).map Grid.toRows)
private def box18908_12_gram3_run0 : Option (Grid 12) := box18908_12_gram3_run0Rows.map Grid.ofRows
private theorem box18908_12_gram3_run0_eq : (box18908_12_gram2_left.bind (run row18908Orientation.signs 16 0xb172b7a172b3b172b7a172b3b172b7a172b3b172b7a172b3b172b7a1b231b172)) = box18908_12_gram3_run0 := by decide +kernel

private theorem box18908_12_gram3_run : box18908_12_gram2_left.bind (run row18908Orientation.signs 16 0xb172b7a172b3b172b7a172b3b172b7a172b3b172b7a172b3b172b7a1b231b172) = box18908_12_gram3_run0 :=
  box18908_12_gram3_run0_eq

private def box18908_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_12_gram3_run0 0 0 5 11 (119324128657441) false).map Grid.toRows)
private def box18908_12_gram3_left : Option (Grid 12) := box18908_12_gram3_leftRows.map Grid.ofRows
private theorem box18908_12_gram3_left_eq : splitChild? row18908Orientation.signs box18908_12_gram3_run0 0 0 5 11 (119324128657441) false = box18908_12_gram3_left := by decide +kernel

private def box18908_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_12_gram3_run0 0 0 5 11 (119324128657441) true).map Grid.toRows)
private def box18908_12_gram3_right : Option (Grid 12) := box18908_12_gram3_rightRows.map Grid.ofRows
private theorem box18908_12_gram3_right_eq : splitChild? row18908Orientation.signs box18908_12_gram3_run0 0 0 5 11 (119324128657441) true = box18908_12_gram3_right := by decide +kernel

private def box18908_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_12_gram3_left.bind (run row18908Orientation.signs 24 0x321032b721b772a571a5b184817472b3b253b172b7a12130321075ba21b787b572a5b1a5b47575b3b253b532b7a1a271))).map Grid.toRows)
private def box18908_12_gram4_run0 : Option (Grid 12) := box18908_12_gram4_run0Rows.map Grid.ofRows
private theorem box18908_12_gram4_run0_eq : (box18908_12_gram3_left.bind (run row18908Orientation.signs 24 0x321032b721b772a571a5b184817472b3b253b172b7a12130321075ba21b787b572a5b1a5b47575b3b253b532b7a1a271)) = box18908_12_gram4_run0 := by decide +kernel

private theorem box18908_12_gram4_run : box18908_12_gram3_left.bind (run row18908Orientation.signs 24 0x321032b721b772a571a5b184817472b3b253b172b7a12130321075ba21b787b572a5b1a5b47575b3b253b532b7a1a271) = box18908_12_gram4_run0 :=
  box18908_12_gram4_run0_eq

def box18908_12_gram4 : Tree 12 := .close 24 0x321032b721b772a571a5b184817472b3b253b172b7a12130321075ba21b787b572a5b1a5b47575b3b253b532b7a1a271
private theorem box18908_12_gram4_checked : box18908_12_gram4.checkToFrom row18908Orientation.signs (fun _ => false) box18908_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box18908_12_gram4_run (by decide +kernel)

private def box18908_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_12_gram3_right.bind (run row18908Orientation.signs 6 0x852082baa2b5b2a5b532a271))).map Grid.toRows)
private def box18908_12_gram5_run0 : Option (Grid 12) := box18908_12_gram5_run0Rows.map Grid.ofRows
private theorem box18908_12_gram5_run0_eq : (box18908_12_gram3_right.bind (run row18908Orientation.signs 6 0x852082baa2b5b2a5b532a271)) = box18908_12_gram5_run0 := by decide +kernel

private theorem box18908_12_gram5_run : box18908_12_gram3_right.bind (run row18908Orientation.signs 6 0x852082baa2b5b2a5b532a271) = box18908_12_gram5_run0 :=
  box18908_12_gram5_run0_eq

def box18908_12_gram5 : Tree 12 := .close 6 0x852082baa2b5b2a5b532a271
private theorem box18908_12_gram5_checked : box18908_12_gram5.checkToFrom row18908Orientation.signs (fun _ => false) box18908_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box18908_12_gram5_run (by decide +kernel)

def box18908_12_gram3 : Tree 12 := .split 16 0xb172b7a172b3b172b7a172b3b172b7a172b3b172b7a172b3b172b7a1b231b172 5 11 (119324128657441) box18908_12_gram4 box18908_12_gram5
private theorem box18908_12_gram3_checked : box18908_12_gram3.checkToFrom row18908Orientation.signs (fun _ => false) box18908_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box18908_12_gram3_run box18908_12_gram3_left_eq box18908_12_gram3_right_eq box18908_12_gram4_checked box18908_12_gram5_checked

private def box18908_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_12_gram2_right.bind (run row18908Orientation.signs 3 0x72b1b271b721))).map Grid.toRows)
private def box18908_12_gram6_run0 : Option (Grid 12) := box18908_12_gram6_run0Rows.map Grid.ofRows
private theorem box18908_12_gram6_run0_eq : (box18908_12_gram2_right.bind (run row18908Orientation.signs 3 0x72b1b271b721)) = box18908_12_gram6_run0 := by decide +kernel

private theorem box18908_12_gram6_run : box18908_12_gram2_right.bind (run row18908Orientation.signs 3 0x72b1b271b721) = box18908_12_gram6_run0 :=
  box18908_12_gram6_run0_eq

def box18908_12_gram6 : Tree 12 := .close 3 0x72b1b271b721
private theorem box18908_12_gram6_checked : box18908_12_gram6.checkToFrom row18908Orientation.signs (fun _ => false) box18908_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box18908_12_gram6_run (by decide +kernel)

def box18908_12_gram2 : Tree 12 := .split 6 0x72a5b271a27172a572b3a271 1 11 (51944158083722) box18908_12_gram3 box18908_12_gram6
private theorem box18908_12_gram2_checked : box18908_12_gram2.checkToFrom row18908Orientation.signs (fun _ => false) box18908_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box18908_12_gram2_run box18908_12_gram2_left_eq box18908_12_gram2_right_eq box18908_12_gram3_checked box18908_12_gram6_checked

private def box18908_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_12_gram1_right.bind (run row18908Orientation.signs 22 0x852082baa2b8a2858253321082bab2a8a285217572b3a273825375322130321082ba2175a273753272b3b273))).map Grid.toRows)
private def box18908_12_gram7_run0 : Option (Grid 12) := box18908_12_gram7_run0Rows.map Grid.ofRows
private theorem box18908_12_gram7_run0_eq : (box18908_12_gram1_right.bind (run row18908Orientation.signs 22 0x852082baa2b8a2858253321082bab2a8a285217572b3a273825375322130321082ba2175a273753272b3b273)) = box18908_12_gram7_run0 := by decide +kernel

private theorem box18908_12_gram7_run : box18908_12_gram1_right.bind (run row18908Orientation.signs 22 0x852082baa2b8a2858253321082bab2a8a285217572b3a273825375322130321082ba2175a273753272b3b273) = box18908_12_gram7_run0 :=
  box18908_12_gram7_run0_eq

def box18908_12_gram7 : Tree 12 := .close 22 0x852082baa2b8a2858253321082bab2a8a285217572b3a273825375322130321082ba2175a273753272b3b273
private theorem box18908_12_gram7_checked : box18908_12_gram7.checkToFrom row18908Orientation.signs (fun _ => false) box18908_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box18908_12_gram7_run (by decide +kernel)

def box18908_12_gram1 : Tree 12 := .split 20 0x2130321072a5a2858253725321535021213032102153213032102153213032102130321021533210 2 7 (27930885769599) box18908_12_gram2 box18908_12_gram7
private theorem box18908_12_gram1_checked : box18908_12_gram1.checkToFrom row18908Orientation.signs (fun _ => false) box18908_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box18908_12_gram1_run box18908_12_gram1_left_eq box18908_12_gram1_right_eq box18908_12_gram2_checked box18908_12_gram7_checked

private def box18908_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_12_gram0_right.bind (run row18908Orientation.signs 4 0x8132823181203210))).map Grid.toRows)
private def box18908_12_gram8_run0 : Option (Grid 12) := box18908_12_gram8_run0Rows.map Grid.ofRows
private theorem box18908_12_gram8_run0_eq : (box18908_12_gram0_right.bind (run row18908Orientation.signs 4 0x8132823181203210)) = box18908_12_gram8_run0 := by decide +kernel

private theorem box18908_12_gram8_run : box18908_12_gram0_right.bind (run row18908Orientation.signs 4 0x8132823181203210) = box18908_12_gram8_run0 :=
  box18908_12_gram8_run0_eq

def box18908_12_gram8 : Tree 12 := .close 4 0x8132823181203210
private theorem box18908_12_gram8_checked : box18908_12_gram8.checkToFrom row18908Orientation.signs (fun _ => false) box18908_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box18908_12_gram8_run (by decide +kernel)

def box18908_12_gram0 : Tree 12 := .split 32 0x823021303210b1a7b1a575a481a471a4a17421533210215375a174a154a1a47154712130321075a471a4a174215374a121303210a174215374a1814021303210 2 8 (-24811749830735) box18908_12_gram1 box18908_12_gram8
private theorem box18908_12_gram0_checked : box18908_12_gram0.checkToFrom row18908Orientation.signs (fun _ => false) box18908_12_start = true :=
  Tree.checkToFrom_split_eq box18908_12_gram0_run box18908_12_gram0_left_eq box18908_12_gram0_right_eq box18908_12_gram1_checked box18908_12_gram8_checked

def box18908_12 : CoherenceTree 12 := .box box18908_12_gram0

theorem box18908_12_checked : box18908_12.withAngles row18908Pattern row18908Orientation.signs row18908Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18908Pattern) (s := row18908Orientation.signs) (cuts := row18908Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box18908_12_gram0)
    box18908_12_start_eq box18908_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
