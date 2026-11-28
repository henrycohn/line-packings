module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11156 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11156_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11156Pattern row11156Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11156_2_start : Option (Grid 12) := box11156_2_startRows.map Grid.ofRows
private theorem box11156_2_start_eq : (some (angleStart row11156Pattern row11156Cuts (204526754952379, 204896190859312))) = box11156_2_start := by decide +kernel

private def box11156_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_start.bind (run row11156Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box11156_2_gram0_run0 : Option (Grid 12) := box11156_2_gram0_run0Rows.map Grid.ofRows
private theorem box11156_2_gram0_run0_eq : (box11156_2_start.bind (run row11156Orientation.signs 2 0x32102140)) = box11156_2_gram0_run0 := by decide +kernel

private theorem box11156_2_gram0_run : box11156_2_start.bind (run row11156Orientation.signs 2 0x32102140) = box11156_2_gram0_run0 :=
  box11156_2_gram0_run0_eq

private def box11156_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram0_run0 0 0 3 6 (110324860391599) false).map Grid.toRows)
private def box11156_2_gram0_left : Option (Grid 12) := box11156_2_gram0_leftRows.map Grid.ofRows
private theorem box11156_2_gram0_left_eq : splitChild? row11156Orientation.signs box11156_2_gram0_run0 0 0 3 6 (110324860391599) false = box11156_2_gram0_left := by decide +kernel

private def box11156_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram0_run0 0 0 3 6 (110324860391599) true).map Grid.toRows)
private def box11156_2_gram0_right : Option (Grid 12) := box11156_2_gram0_rightRows.map Grid.ofRows
private theorem box11156_2_gram0_right_eq : splitChild? row11156Orientation.signs box11156_2_gram0_run0 0 0 3 6 (110324860391599) true = box11156_2_gram0_right := by decide +kernel

private theorem box11156_2_gram1_run : box11156_2_gram0_left.bind (run row11156Orientation.signs 0 0x0) = box11156_2_gram0_left :=
  run_from_zero row11156Orientation.signs 0 box11156_2_gram0_left

private def box11156_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram0_left 0 0 3 4 (99661251729819) false).map Grid.toRows)
private def box11156_2_gram1_left : Option (Grid 12) := box11156_2_gram1_leftRows.map Grid.ofRows
private theorem box11156_2_gram1_left_eq : splitChild? row11156Orientation.signs box11156_2_gram0_left 0 0 3 4 (99661251729819) false = box11156_2_gram1_left := by decide +kernel

private def box11156_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram0_left 0 0 3 4 (99661251729819) true).map Grid.toRows)
private def box11156_2_gram1_right : Option (Grid 12) := box11156_2_gram1_rightRows.map Grid.ofRows
private theorem box11156_2_gram1_right_eq : splitChild? row11156Orientation.signs box11156_2_gram0_left 0 0 3 4 (99661251729819) true = box11156_2_gram1_right := by decide +kernel

private theorem box11156_2_gram2_run : box11156_2_gram1_left.bind (run row11156Orientation.signs 0 0x0) = box11156_2_gram1_left :=
  run_from_zero row11156Orientation.signs 0 box11156_2_gram1_left

private def box11156_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram1_left 0 0 3 6 (63039195157742) false).map Grid.toRows)
private def box11156_2_gram2_left : Option (Grid 12) := box11156_2_gram2_leftRows.map Grid.ofRows
private theorem box11156_2_gram2_left_eq : splitChild? row11156Orientation.signs box11156_2_gram1_left 0 0 3 6 (63039195157742) false = box11156_2_gram2_left := by decide +kernel

private def box11156_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram1_left 0 0 3 6 (63039195157742) true).map Grid.toRows)
private def box11156_2_gram2_right : Option (Grid 12) := box11156_2_gram2_rightRows.map Grid.ofRows
private theorem box11156_2_gram2_right_eq : splitChild? row11156Orientation.signs box11156_2_gram1_left 0 0 3 6 (63039195157742) true = box11156_2_gram2_right := by decide +kernel

private def box11156_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram2_left.bind (run row11156Orientation.signs 2 0x70636031))).map Grid.toRows)
private def box11156_2_gram3_run0 : Option (Grid 12) := box11156_2_gram3_run0Rows.map Grid.ofRows
private theorem box11156_2_gram3_run0_eq : (box11156_2_gram2_left.bind (run row11156Orientation.signs 2 0x70636031)) = box11156_2_gram3_run0 := by decide +kernel

private theorem box11156_2_gram3_run : box11156_2_gram2_left.bind (run row11156Orientation.signs 2 0x70636031) = box11156_2_gram3_run0 :=
  box11156_2_gram3_run0_eq

private def box11156_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram3_run0 0 0 3 4 (57707390826852) false).map Grid.toRows)
private def box11156_2_gram3_left : Option (Grid 12) := box11156_2_gram3_leftRows.map Grid.ofRows
private theorem box11156_2_gram3_left_eq : splitChild? row11156Orientation.signs box11156_2_gram3_run0 0 0 3 4 (57707390826852) false = box11156_2_gram3_left := by decide +kernel

private def box11156_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram3_run0 0 0 3 4 (57707390826852) true).map Grid.toRows)
private def box11156_2_gram3_right : Option (Grid 12) := box11156_2_gram3_rightRows.map Grid.ofRows
private theorem box11156_2_gram3_right_eq : splitChild? row11156Orientation.signs box11156_2_gram3_run0 0 0 3 4 (57707390826852) true = box11156_2_gram3_right := by decide +kernel

private def box11156_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram3_left.bind (run row11156Orientation.signs 5 0x91433240214093644031))).map Grid.toRows)
private def box11156_2_gram4_run0 : Option (Grid 12) := box11156_2_gram4_run0Rows.map Grid.ofRows
private theorem box11156_2_gram4_run0_eq : (box11156_2_gram3_left.bind (run row11156Orientation.signs 5 0x91433240214093644031)) = box11156_2_gram4_run0 := by decide +kernel

private theorem box11156_2_gram4_run : box11156_2_gram3_left.bind (run row11156Orientation.signs 5 0x91433240214093644031) = box11156_2_gram4_run0 :=
  box11156_2_gram4_run0_eq

private def box11156_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram4_run0 0 0 3 6 (39396362540814) false).map Grid.toRows)
private def box11156_2_gram4_left : Option (Grid 12) := box11156_2_gram4_leftRows.map Grid.ofRows
private theorem box11156_2_gram4_left_eq : splitChild? row11156Orientation.signs box11156_2_gram4_run0 0 0 3 6 (39396362540814) false = box11156_2_gram4_left := by decide +kernel

private def box11156_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram4_run0 0 0 3 6 (39396362540814) true).map Grid.toRows)
private def box11156_2_gram4_right : Option (Grid 12) := box11156_2_gram4_rightRows.map Grid.ofRows
private theorem box11156_2_gram4_right_eq : splitChild? row11156Orientation.signs box11156_2_gram4_run0 0 0 3 6 (39396362540814) true = box11156_2_gram4_right := by decide +kernel

private def box11156_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram4_left.bind (run row11156Orientation.signs 27 0x519491549583534251422130321054ba5398b4a59583426321635342b4322130321054ba42632163b432213032109364916461732163))).map Grid.toRows)
private def box11156_2_gram5_run0 : Option (Grid 12) := box11156_2_gram5_run0Rows.map Grid.ofRows
private theorem box11156_2_gram5_run0_eq : (box11156_2_gram4_left.bind (run row11156Orientation.signs 27 0x519491549583534251422130321054ba5398b4a59583426321635342b4322130321054ba42632163b432213032109364916461732163)) = box11156_2_gram5_run0 := by decide +kernel

private theorem box11156_2_gram5_run : box11156_2_gram4_left.bind (run row11156Orientation.signs 27 0x519491549583534251422130321054ba5398b4a59583426321635342b4322130321054ba42632163b432213032109364916461732163) = box11156_2_gram5_run0 :=
  box11156_2_gram5_run0_eq

def box11156_2_gram5 : Tree 12 := .close 27 0x519491549583534251422130321054ba5398b4a59583426321635342b4322130321054ba42632163b432213032109364916461732163
private theorem box11156_2_gram5_checked : box11156_2_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box11156_2_gram5_run (by decide +kernel)

private def box11156_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram4_right.bind (run row11156Orientation.signs 32 0x54ba87a9b4a5b432321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a52163b4322130321054bab4a542632163b4322130321054ba2163b432213032102163213032102163213032102163213032102163))).map Grid.toRows)
private def box11156_2_gram6_run0 : Option (Grid 12) := box11156_2_gram6_run0Rows.map Grid.ofRows
private theorem box11156_2_gram6_run0_eq : (box11156_2_gram4_right.bind (run row11156Orientation.signs 32 0x54ba87a9b4a5b432321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a52163b4322130321054bab4a542632163b4322130321054ba2163b432213032102163213032102163213032102163213032102163)) = box11156_2_gram6_run0 := by decide +kernel

private def box11156_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram6_run0.bind (run row11156Orientation.signs 15 0x54ba87a9b4a5b432321054bab4a542632163b4322130321054bab4a54263))).map Grid.toRows)
private def box11156_2_gram6_run32 : Option (Grid 12) := box11156_2_gram6_run32Rows.map Grid.ofRows
private theorem box11156_2_gram6_run32_eq : (box11156_2_gram6_run0.bind (run row11156Orientation.signs 15 0x54ba87a9b4a5b432321054bab4a542632163b4322130321054bab4a54263)) = box11156_2_gram6_run32 := by decide +kernel

private theorem box11156_2_gram6_run : box11156_2_gram4_right.bind (run row11156Orientation.signs 47 0x54ba87a9b4a5b432321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a52163b4322130321054bab4a542632163b4322130321054ba2163b432213032102163213032102163213032102163213032102163) = box11156_2_gram6_run32 :=
  run_from_eq row11156Orientation.signs 32 15 0x54ba87a9b4a5b432321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a52163b4322130321054bab4a542632163b4322130321054ba2163b432213032102163213032102163213032102163213032102163 box11156_2_gram6_run0_eq (box11156_2_gram6_run32_eq)

private def box11156_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram6_run32 0 0 3 4 (39182839457521) false).map Grid.toRows)
private def box11156_2_gram6_left : Option (Grid 12) := box11156_2_gram6_leftRows.map Grid.ofRows
private theorem box11156_2_gram6_left_eq : splitChild? row11156Orientation.signs box11156_2_gram6_run32 0 0 3 4 (39182839457521) false = box11156_2_gram6_left := by decide +kernel

private def box11156_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram6_run32 0 0 3 4 (39182839457521) true).map Grid.toRows)
private def box11156_2_gram6_right : Option (Grid 12) := box11156_2_gram6_rightRows.map Grid.ofRows
private theorem box11156_2_gram6_right_eq : splitChild? row11156Orientation.signs box11156_2_gram6_run32 0 0 3 4 (39182839457521) true = box11156_2_gram6_right := by decide +kernel

private def box11156_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram6_left.bind (run row11156Orientation.signs 6 0x439884b5b4a59364b873b342))).map Grid.toRows)
private def box11156_2_gram7_run0 : Option (Grid 12) := box11156_2_gram7_run0Rows.map Grid.ofRows
private theorem box11156_2_gram7_run0_eq : (box11156_2_gram6_left.bind (run row11156Orientation.signs 6 0x439884b5b4a59364b873b342)) = box11156_2_gram7_run0 := by decide +kernel

private theorem box11156_2_gram7_run : box11156_2_gram6_left.bind (run row11156Orientation.signs 6 0x439884b5b4a59364b873b342) = box11156_2_gram7_run0 :=
  box11156_2_gram7_run0_eq

def box11156_2_gram7 : Tree 12 := .close 6 0x439884b5b4a59364b873b342
private theorem box11156_2_gram7_checked : box11156_2_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box11156_2_gram7_run (by decide +kernel)

private def box11156_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram6_right.bind (run row11156Orientation.signs 27 0x80548493548380435042403154b084908450534090a84398a09884b5b4a5a08550b49364b873b07342639043b3425042a04190414031))).map Grid.toRows)
private def box11156_2_gram8_run0 : Option (Grid 12) := box11156_2_gram8_run0Rows.map Grid.ofRows
private theorem box11156_2_gram8_run0_eq : (box11156_2_gram6_right.bind (run row11156Orientation.signs 27 0x80548493548380435042403154b084908450534090a84398a09884b5b4a5a08550b49364b873b07342639043b3425042a04190414031)) = box11156_2_gram8_run0 := by decide +kernel

private theorem box11156_2_gram8_run : box11156_2_gram6_right.bind (run row11156Orientation.signs 27 0x80548493548380435042403154b084908450534090a84398a09884b5b4a5a08550b49364b873b07342639043b3425042a04190414031) = box11156_2_gram8_run0 :=
  box11156_2_gram8_run0_eq

def box11156_2_gram8 : Tree 12 := .close 27 0x80548493548380435042403154b084908450534090a84398a09884b5b4a5a08550b49364b873b07342639043b3425042a04190414031
private theorem box11156_2_gram8_checked : box11156_2_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box11156_2_gram8_run (by decide +kernel)

def box11156_2_gram6 : Tree 12 := .split 47 0x54ba87a9b4a5b432321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a52163b4322130321054bab4a542632163b4322130321054ba2163b432213032102163213032102163213032102163213032102163 3 4 (39182839457521) box11156_2_gram7 box11156_2_gram8
private theorem box11156_2_gram6_checked : box11156_2_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box11156_2_gram6_run box11156_2_gram6_left_eq box11156_2_gram6_right_eq box11156_2_gram7_checked box11156_2_gram8_checked

def box11156_2_gram4 : Tree 12 := .split 5 0x91433240214093644031 3 6 (39396362540814) box11156_2_gram5 box11156_2_gram6
private theorem box11156_2_gram4_checked : box11156_2_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box11156_2_gram4_run box11156_2_gram4_left_eq box11156_2_gram4_right_eq box11156_2_gram5_checked box11156_2_gram6_checked

private def box11156_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram3_right.bind (run row11156Orientation.signs 32 0x916461a3a693a983a643a1439143a132a34193a8a398a3b2a1b2b342b142b130b176a3b5b4a5a254b342b042b1325340b14054bab4a5b073b34253425042a34154bab4a5a142213054ba2143b632b432324093644031))).map Grid.toRows)
private def box11156_2_gram9_run0 : Option (Grid 12) := box11156_2_gram9_run0Rows.map Grid.ofRows
private theorem box11156_2_gram9_run0_eq : (box11156_2_gram3_right.bind (run row11156Orientation.signs 32 0x916461a3a693a983a643a1439143a132a34193a8a398a3b2a1b2b342b142b130b176a3b5b4a5a254b342b042b1325340b14054bab4a5b073b34253425042a34154bab4a5a142213054ba2143b632b432324093644031)) = box11156_2_gram9_run0 := by decide +kernel

private def box11156_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram9_run0.bind (run row11156Orientation.signs 11 0x916461a3a693a983a643a1439143a132a34193a8a398))).map Grid.toRows)
private def box11156_2_gram9_run32 : Option (Grid 12) := box11156_2_gram9_run32Rows.map Grid.ofRows
private theorem box11156_2_gram9_run32_eq : (box11156_2_gram9_run0.bind (run row11156Orientation.signs 11 0x916461a3a693a983a643a1439143a132a34193a8a398)) = box11156_2_gram9_run32 := by decide +kernel

private theorem box11156_2_gram9_run : box11156_2_gram3_right.bind (run row11156Orientation.signs 43 0x916461a3a693a983a643a1439143a132a34193a8a398a3b2a1b2b342b142b130b176a3b5b4a5a254b342b042b1325340b14054bab4a5b073b34253425042a34154bab4a5a142213054ba2143b632b432324093644031) = box11156_2_gram9_run32 :=
  run_from_eq row11156Orientation.signs 32 11 0x916461a3a693a983a643a1439143a132a34193a8a398a3b2a1b2b342b142b130b176a3b5b4a5a254b342b042b1325340b14054bab4a5b073b34253425042a34154bab4a5a142213054ba2143b632b432324093644031 box11156_2_gram9_run0_eq (box11156_2_gram9_run32_eq)

def box11156_2_gram9 : Tree 12 := .close 43 0x916461a3a693a983a643a1439143a132a34193a8a398a3b2a1b2b342b142b130b176a3b5b4a5a254b342b042b1325340b14054bab4a5b073b34253425042a34154bab4a5a142213054ba2143b632b432324093644031
private theorem box11156_2_gram9_checked : box11156_2_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box11156_2_gram9_run (by decide +kernel)

def box11156_2_gram3 : Tree 12 := .split 2 0x70636031 3 4 (57707390826852) box11156_2_gram4 box11156_2_gram9
private theorem box11156_2_gram3_checked : box11156_2_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_2_gram3_run box11156_2_gram3_left_eq box11156_2_gram3_right_eq box11156_2_gram4_checked box11156_2_gram9_checked

private theorem box11156_2_gram10_run : box11156_2_gram2_right.bind (run row11156Orientation.signs 0 0x0) = box11156_2_gram2_right :=
  run_from_zero row11156Orientation.signs 0 box11156_2_gram2_right

private def box11156_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram2_right 0 0 3 4 (57707390826852) false).map Grid.toRows)
private def box11156_2_gram10_left : Option (Grid 12) := box11156_2_gram10_leftRows.map Grid.ofRows
private theorem box11156_2_gram10_left_eq : splitChild? row11156Orientation.signs box11156_2_gram2_right 0 0 3 4 (57707390826852) false = box11156_2_gram10_left := by decide +kernel

private def box11156_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram2_right 0 0 3 4 (57707390826852) true).map Grid.toRows)
private def box11156_2_gram10_right : Option (Grid 12) := box11156_2_gram10_rightRows.map Grid.ofRows
private theorem box11156_2_gram10_right_eq : splitChild? row11156Orientation.signs box11156_2_gram2_right 0 0 3 4 (57707390826852) true = box11156_2_gram10_right := by decide +kernel

private theorem box11156_2_gram11_run : box11156_2_gram10_left.bind (run row11156Orientation.signs 0 0x0) = box11156_2_gram10_left :=
  run_from_zero row11156Orientation.signs 0 box11156_2_gram10_left

private def box11156_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram10_left 0 0 3 6 (86682027774670) false).map Grid.toRows)
private def box11156_2_gram11_left : Option (Grid 12) := box11156_2_gram11_leftRows.map Grid.ofRows
private theorem box11156_2_gram11_left_eq : splitChild? row11156Orientation.signs box11156_2_gram10_left 0 0 3 6 (86682027774670) false = box11156_2_gram11_left := by decide +kernel

private def box11156_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram10_left 0 0 3 6 (86682027774670) true).map Grid.toRows)
private def box11156_2_gram11_right : Option (Grid 12) := box11156_2_gram11_rightRows.map Grid.ofRows
private theorem box11156_2_gram11_right_eq : splitChild? row11156Orientation.signs box11156_2_gram10_left 0 0 3 6 (86682027774670) true = box11156_2_gram11_right := by decide +kernel

private theorem box11156_2_gram12_run : box11156_2_gram11_left.bind (run row11156Orientation.signs 0 0x0) = box11156_2_gram11_left :=
  run_from_zero row11156Orientation.signs 0 box11156_2_gram11_left

private def box11156_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram11_left 0 0 3 4 (36730460375369) false).map Grid.toRows)
private def box11156_2_gram12_left : Option (Grid 12) := box11156_2_gram12_leftRows.map Grid.ofRows
private theorem box11156_2_gram12_left_eq : splitChild? row11156Orientation.signs box11156_2_gram11_left 0 0 3 4 (36730460375369) false = box11156_2_gram12_left := by decide +kernel

private def box11156_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram11_left 0 0 3 4 (36730460375369) true).map Grid.toRows)
private def box11156_2_gram12_right : Option (Grid 12) := box11156_2_gram12_rightRows.map Grid.ofRows
private theorem box11156_2_gram12_right_eq : splitChild? row11156Orientation.signs box11156_2_gram11_left 0 0 3 4 (36730460375369) true = box11156_2_gram12_right := by decide +kernel

private def box11156_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram12_left.bind (run row11156Orientation.signs 32 0x321032b621b6b2a5b3a4b1a4a254b673b163b143b342b632b432b4a5b2a5b3a4a193b673a243b34254baa398b4a5a254a38054baa0989043b432324021409364a042a34190414031))).map Grid.toRows)
private def box11156_2_gram13_run0 : Option (Grid 12) := box11156_2_gram13_run0Rows.map Grid.ofRows
private theorem box11156_2_gram13_run0_eq : (box11156_2_gram12_left.bind (run row11156Orientation.signs 32 0x321032b621b6b2a5b3a4b1a4a254b673b163b143b342b632b432b4a5b2a5b3a4a193b673a243b34254baa398b4a5a254a38054baa0989043b432324021409364a042a34190414031)) = box11156_2_gram13_run0 := by decide +kernel

private def box11156_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram13_run0.bind (run row11156Orientation.signs 4 0x321032b621b6b2a5))).map Grid.toRows)
private def box11156_2_gram13_run32 : Option (Grid 12) := box11156_2_gram13_run32Rows.map Grid.ofRows
private theorem box11156_2_gram13_run32_eq : (box11156_2_gram13_run0.bind (run row11156Orientation.signs 4 0x321032b621b6b2a5)) = box11156_2_gram13_run32 := by decide +kernel

private theorem box11156_2_gram13_run : box11156_2_gram12_left.bind (run row11156Orientation.signs 36 0x321032b621b6b2a5b3a4b1a4a254b673b163b143b342b632b432b4a5b2a5b3a4a193b673a243b34254baa398b4a5a254a38054baa0989043b432324021409364a042a34190414031) = box11156_2_gram13_run32 :=
  run_from_eq row11156Orientation.signs 32 4 0x321032b621b6b2a5b3a4b1a4a254b673b163b143b342b632b432b4a5b2a5b3a4a193b673a243b34254baa398b4a5a254a38054baa0989043b432324021409364a042a34190414031 box11156_2_gram13_run0_eq (box11156_2_gram13_run32_eq)

def box11156_2_gram13 : Tree 12 := .close 36 0x321032b621b6b2a5b3a4b1a4a254b673b163b143b342b632b432b4a5b2a5b3a4a193b673a243b34254baa398b4a5a254a38054baa0989043b432324021409364a042a34190414031
private theorem box11156_2_gram13_checked : box11156_2_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box11156_2_gram13_run (by decide +kernel)

private def box11156_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram12_right.bind (run row11156Orientation.signs 9 0xb372b34232b77263b3423240b4a554634031))).map Grid.toRows)
private def box11156_2_gram14_run0 : Option (Grid 12) := box11156_2_gram14_run0Rows.map Grid.ofRows
private theorem box11156_2_gram14_run0_eq : (box11156_2_gram12_right.bind (run row11156Orientation.signs 9 0xb372b34232b77263b3423240b4a554634031)) = box11156_2_gram14_run0 := by decide +kernel

private theorem box11156_2_gram14_run : box11156_2_gram12_right.bind (run row11156Orientation.signs 9 0xb372b34232b77263b3423240b4a554634031) = box11156_2_gram14_run0 :=
  box11156_2_gram14_run0_eq

def box11156_2_gram14 : Tree 12 := .close 9 0xb372b34232b77263b3423240b4a554634031
private theorem box11156_2_gram14_checked : box11156_2_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box11156_2_gram14_run (by decide +kernel)

def box11156_2_gram12 : Tree 12 := .split 0 0x0 3 4 (36730460375369) box11156_2_gram13 box11156_2_gram14
private theorem box11156_2_gram12_checked : box11156_2_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box11156_2_gram12_run box11156_2_gram12_left_eq box11156_2_gram12_right_eq box11156_2_gram13_checked box11156_2_gram14_checked

private theorem box11156_2_gram15_run : box11156_2_gram11_right.bind (run row11156Orientation.signs 0 0x0) = box11156_2_gram11_right :=
  run_from_zero row11156Orientation.signs 0 box11156_2_gram11_right

private def box11156_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram11_right 0 0 3 4 (36730460375369) false).map Grid.toRows)
private def box11156_2_gram15_left : Option (Grid 12) := box11156_2_gram15_leftRows.map Grid.ofRows
private theorem box11156_2_gram15_left_eq : splitChild? row11156Orientation.signs box11156_2_gram11_right 0 0 3 4 (36730460375369) false = box11156_2_gram15_left := by decide +kernel

private def box11156_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram11_right 0 0 3 4 (36730460375369) true).map Grid.toRows)
private def box11156_2_gram15_right : Option (Grid 12) := box11156_2_gram15_rightRows.map Grid.ofRows
private theorem box11156_2_gram15_right_eq : splitChild? row11156Orientation.signs box11156_2_gram11_right 0 0 3 4 (36730460375369) true = box11156_2_gram15_right := by decide +kernel

private def box11156_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram15_left.bind (run row11156Orientation.signs 31 0x32b6b183b873b673b36232b6b673b36232b6b673b36232b6b673b362b673b362b673b342b4a554bab4a554bab4a554bab4a554ba87a9b432324081434031))).map Grid.toRows)
private def box11156_2_gram16_run0 : Option (Grid 12) := box11156_2_gram16_run0Rows.map Grid.ofRows
private theorem box11156_2_gram16_run0_eq : (box11156_2_gram15_left.bind (run row11156Orientation.signs 31 0x32b6b183b873b673b36232b6b673b36232b6b673b36232b6b673b362b673b362b673b342b4a554bab4a554bab4a554bab4a554ba87a9b432324081434031)) = box11156_2_gram16_run0 := by decide +kernel

private theorem box11156_2_gram16_run : box11156_2_gram15_left.bind (run row11156Orientation.signs 31 0x32b6b183b873b673b36232b6b673b36232b6b673b36232b6b673b362b673b362b673b342b4a554bab4a554bab4a554bab4a554ba87a9b432324081434031) = box11156_2_gram16_run0 :=
  box11156_2_gram16_run0_eq

private def box11156_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram16_run0 0 0 3 6 (98503444083134) false).map Grid.toRows)
private def box11156_2_gram16_left : Option (Grid 12) := box11156_2_gram16_leftRows.map Grid.ofRows
private theorem box11156_2_gram16_left_eq : splitChild? row11156Orientation.signs box11156_2_gram16_run0 0 0 3 6 (98503444083134) false = box11156_2_gram16_left := by decide +kernel

private def box11156_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram16_run0 0 0 3 6 (98503444083134) true).map Grid.toRows)
private def box11156_2_gram16_right : Option (Grid 12) := box11156_2_gram16_rightRows.map Grid.ofRows
private theorem box11156_2_gram16_right_eq : splitChild? row11156Orientation.signs box11156_2_gram16_run0 0 0 3 6 (98503444083134) true = box11156_2_gram16_right := by decide +kernel

private def box11156_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram16_left.bind (run row11156Orientation.signs 10 0x321021b732b6b6737263b163b362b162b6322130))).map Grid.toRows)
private def box11156_2_gram17_run0 : Option (Grid 12) := box11156_2_gram17_run0Rows.map Grid.ofRows
private theorem box11156_2_gram17_run0_eq : (box11156_2_gram16_left.bind (run row11156Orientation.signs 10 0x321021b732b6b6737263b163b362b162b6322130)) = box11156_2_gram17_run0 := by decide +kernel

private theorem box11156_2_gram17_run : box11156_2_gram16_left.bind (run row11156Orientation.signs 10 0x321021b732b6b6737263b163b362b162b6322130) = box11156_2_gram17_run0 :=
  box11156_2_gram17_run0_eq

def box11156_2_gram17 : Tree 12 := .close 10 0x321021b732b6b6737263b163b362b162b6322130
private theorem box11156_2_gram17_checked : box11156_2_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box11156_2_gram17_run (by decide +kernel)

private def box11156_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram16_right.bind (run row11156Orientation.signs 11 0x321021b732b6b376b6737263b163b362b162b6322130))).map Grid.toRows)
private def box11156_2_gram18_run0 : Option (Grid 12) := box11156_2_gram18_run0Rows.map Grid.ofRows
private theorem box11156_2_gram18_run0_eq : (box11156_2_gram16_right.bind (run row11156Orientation.signs 11 0x321021b732b6b376b6737263b163b362b162b6322130)) = box11156_2_gram18_run0 := by decide +kernel

private theorem box11156_2_gram18_run : box11156_2_gram16_right.bind (run row11156Orientation.signs 11 0x321021b732b6b376b6737263b163b362b162b6322130) = box11156_2_gram18_run0 :=
  box11156_2_gram18_run0_eq

def box11156_2_gram18 : Tree 12 := .close 11 0x321021b732b6b376b6737263b163b362b162b6322130
private theorem box11156_2_gram18_checked : box11156_2_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box11156_2_gram18_run (by decide +kernel)

def box11156_2_gram16 : Tree 12 := .split 31 0x32b6b183b873b673b36232b6b673b36232b6b673b36232b6b673b362b673b362b673b342b4a554bab4a554bab4a554bab4a554ba87a9b432324081434031 3 6 (98503444083134) box11156_2_gram17 box11156_2_gram18
private theorem box11156_2_gram16_checked : box11156_2_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box11156_2_gram16_run box11156_2_gram16_left_eq box11156_2_gram16_right_eq box11156_2_gram17_checked box11156_2_gram18_checked

private def box11156_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram15_right.bind (run row11156Orientation.signs 7 0xb2737263b3423240b4a554634031))).map Grid.toRows)
private def box11156_2_gram19_run0 : Option (Grid 12) := box11156_2_gram19_run0Rows.map Grid.ofRows
private theorem box11156_2_gram19_run0_eq : (box11156_2_gram15_right.bind (run row11156Orientation.signs 7 0xb2737263b3423240b4a554634031)) = box11156_2_gram19_run0 := by decide +kernel

private theorem box11156_2_gram19_run : box11156_2_gram15_right.bind (run row11156Orientation.signs 7 0xb2737263b3423240b4a554634031) = box11156_2_gram19_run0 :=
  box11156_2_gram19_run0_eq

def box11156_2_gram19 : Tree 12 := .close 7 0xb2737263b3423240b4a554634031
private theorem box11156_2_gram19_checked : box11156_2_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box11156_2_gram19_run (by decide +kernel)

def box11156_2_gram15 : Tree 12 := .split 0 0x0 3 4 (36730460375369) box11156_2_gram16 box11156_2_gram19
private theorem box11156_2_gram15_checked : box11156_2_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box11156_2_gram15_run box11156_2_gram15_left_eq box11156_2_gram15_right_eq box11156_2_gram16_checked box11156_2_gram19_checked

def box11156_2_gram11 : Tree 12 := .split 0 0x0 3 6 (86682027774670) box11156_2_gram12 box11156_2_gram15
private theorem box11156_2_gram11_checked : box11156_2_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box11156_2_gram11_run box11156_2_gram11_left_eq box11156_2_gram11_right_eq box11156_2_gram12_checked box11156_2_gram15_checked

private def box11156_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram10_right.bind (run row11156Orientation.signs 25 0xb372b34232b7b376b4a5b6737263b342b6327261324054bab4a542632143b342b432324054ba4263b4323240b4a554634031))).map Grid.toRows)
private def box11156_2_gram20_run0 : Option (Grid 12) := box11156_2_gram20_run0Rows.map Grid.ofRows
private theorem box11156_2_gram20_run0_eq : (box11156_2_gram10_right.bind (run row11156Orientation.signs 25 0xb372b34232b7b376b4a5b6737263b342b6327261324054bab4a542632143b342b432324054ba4263b4323240b4a554634031)) = box11156_2_gram20_run0 := by decide +kernel

private theorem box11156_2_gram20_run : box11156_2_gram10_right.bind (run row11156Orientation.signs 25 0xb372b34232b7b376b4a5b6737263b342b6327261324054bab4a542632143b342b432324054ba4263b4323240b4a554634031) = box11156_2_gram20_run0 :=
  box11156_2_gram20_run0_eq

def box11156_2_gram20 : Tree 12 := .close 25 0xb372b34232b7b376b4a5b6737263b342b6327261324054bab4a542632143b342b432324054ba4263b4323240b4a554634031
private theorem box11156_2_gram20_checked : box11156_2_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box11156_2_gram20_run (by decide +kernel)

def box11156_2_gram10 : Tree 12 := .split 0 0x0 3 4 (57707390826852) box11156_2_gram11 box11156_2_gram20
private theorem box11156_2_gram10_checked : box11156_2_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_2_gram10_run box11156_2_gram10_left_eq box11156_2_gram10_right_eq box11156_2_gram11_checked box11156_2_gram20_checked

def box11156_2_gram2 : Tree 12 := .split 0 0x0 3 6 (63039195157742) box11156_2_gram3 box11156_2_gram10
private theorem box11156_2_gram2_checked : box11156_2_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_2_gram2_run box11156_2_gram2_left_eq box11156_2_gram2_right_eq box11156_2_gram3_checked box11156_2_gram10_checked

private def box11156_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram1_right.bind (run row11156Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11156_2_gram21_run0 : Option (Grid 12) := box11156_2_gram21_run0Rows.map Grid.ofRows
private theorem box11156_2_gram21_run0_eq : (box11156_2_gram1_right.bind (run row11156Orientation.signs 1 0x3041)) = box11156_2_gram21_run0 := by decide +kernel

private theorem box11156_2_gram21_run : box11156_2_gram1_right.bind (run row11156Orientation.signs 1 0x3041) = box11156_2_gram21_run0 :=
  box11156_2_gram21_run0_eq

def box11156_2_gram21 : Tree 12 := .close 1 0x3041
private theorem box11156_2_gram21_checked : box11156_2_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box11156_2_gram21_run (by decide +kernel)

def box11156_2_gram1 : Tree 12 := .split 0 0x0 3 4 (99661251729819) box11156_2_gram2 box11156_2_gram21
private theorem box11156_2_gram1_checked : box11156_2_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_2_gram1_run box11156_2_gram1_left_eq box11156_2_gram1_right_eq box11156_2_gram2_checked box11156_2_gram21_checked

private def box11156_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram0_right.bind (run row11156Orientation.signs 1 0x4362))).map Grid.toRows)
private def box11156_2_gram22_run0 : Option (Grid 12) := box11156_2_gram22_run0Rows.map Grid.ofRows
private theorem box11156_2_gram22_run0_eq : (box11156_2_gram0_right.bind (run row11156Orientation.signs 1 0x4362)) = box11156_2_gram22_run0 := by decide +kernel

private theorem box11156_2_gram22_run : box11156_2_gram0_right.bind (run row11156Orientation.signs 1 0x4362) = box11156_2_gram22_run0 :=
  box11156_2_gram22_run0_eq

private def box11156_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram22_run0 0 0 3 4 (73419994800799) false).map Grid.toRows)
private def box11156_2_gram22_left : Option (Grid 12) := box11156_2_gram22_leftRows.map Grid.ofRows
private theorem box11156_2_gram22_left_eq : splitChild? row11156Orientation.signs box11156_2_gram22_run0 0 0 3 4 (73419994800799) false = box11156_2_gram22_left := by decide +kernel

private def box11156_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram22_run0 0 0 3 4 (73419994800799) true).map Grid.toRows)
private def box11156_2_gram22_right : Option (Grid 12) := box11156_2_gram22_rightRows.map Grid.ofRows
private theorem box11156_2_gram22_right_eq : splitChild? row11156Orientation.signs box11156_2_gram22_run0 0 0 3 4 (73419994800799) true = box11156_2_gram22_right := by decide +kernel

private def box11156_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram22_left.bind (run row11156Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11156_2_gram23_run0 : Option (Grid 12) := box11156_2_gram23_run0Rows.map Grid.ofRows
private theorem box11156_2_gram23_run0_eq : (box11156_2_gram22_left.bind (run row11156Orientation.signs 2 0x32404031)) = box11156_2_gram23_run0 := by decide +kernel

private theorem box11156_2_gram23_run : box11156_2_gram22_left.bind (run row11156Orientation.signs 2 0x32404031) = box11156_2_gram23_run0 :=
  box11156_2_gram23_run0_eq

private def box11156_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram23_run0 0 0 3 6 (145566186080326) false).map Grid.toRows)
private def box11156_2_gram23_left : Option (Grid 12) := box11156_2_gram23_leftRows.map Grid.ofRows
private theorem box11156_2_gram23_left_eq : splitChild? row11156Orientation.signs box11156_2_gram23_run0 0 0 3 6 (145566186080326) false = box11156_2_gram23_left := by decide +kernel

private def box11156_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram23_run0 0 0 3 6 (145566186080326) true).map Grid.toRows)
private def box11156_2_gram23_right : Option (Grid 12) := box11156_2_gram23_rightRows.map Grid.ofRows
private theorem box11156_2_gram23_right_eq : splitChild? row11156Orientation.signs box11156_2_gram23_run0 0 0 3 6 (145566186080326) true = box11156_2_gram23_right := by decide +kernel

private theorem box11156_2_gram24_run : box11156_2_gram23_left.bind (run row11156Orientation.signs 0 0x0) = box11156_2_gram23_left :=
  run_from_zero row11156Orientation.signs 0 box11156_2_gram23_left

private def box11156_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram23_left 0 0 3 4 (44586762362342) false).map Grid.toRows)
private def box11156_2_gram24_left : Option (Grid 12) := box11156_2_gram24_leftRows.map Grid.ofRows
private theorem box11156_2_gram24_left_eq : splitChild? row11156Orientation.signs box11156_2_gram23_left 0 0 3 4 (44586762362342) false = box11156_2_gram24_left := by decide +kernel

private def box11156_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram23_left 0 0 3 4 (44586762362342) true).map Grid.toRows)
private def box11156_2_gram24_right : Option (Grid 12) := box11156_2_gram24_rightRows.map Grid.ofRows
private theorem box11156_2_gram24_right_eq : splitChild? row11156Orientation.signs box11156_2_gram23_left 0 0 3 4 (44586762362342) true = box11156_2_gram24_right := by decide +kernel

private def box11156_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram24_left.bind (run row11156Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11156_2_gram25_run0 : Option (Grid 12) := box11156_2_gram25_run0Rows.map Grid.ofRows
private theorem box11156_2_gram25_run0_eq : (box11156_2_gram24_left.bind (run row11156Orientation.signs 2 0x32404031)) = box11156_2_gram25_run0 := by decide +kernel

private theorem box11156_2_gram25_run : box11156_2_gram24_left.bind (run row11156Orientation.signs 2 0x32404031) = box11156_2_gram25_run0 :=
  box11156_2_gram25_run0_eq

private def box11156_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram25_run0 0 0 3 6 (127945523235962) false).map Grid.toRows)
private def box11156_2_gram25_left : Option (Grid 12) := box11156_2_gram25_leftRows.map Grid.ofRows
private theorem box11156_2_gram25_left_eq : splitChild? row11156Orientation.signs box11156_2_gram25_run0 0 0 3 6 (127945523235962) false = box11156_2_gram25_left := by decide +kernel

private def box11156_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram25_run0 0 0 3 6 (127945523235962) true).map Grid.toRows)
private def box11156_2_gram25_right : Option (Grid 12) := box11156_2_gram25_rightRows.map Grid.ofRows
private theorem box11156_2_gram25_right_eq : splitChild? row11156Orientation.signs box11156_2_gram25_run0 0 0 3 6 (127945523235962) true = box11156_2_gram25_right := by decide +kernel

private theorem box11156_2_gram26_run : box11156_2_gram25_left.bind (run row11156Orientation.signs 0 0x0) = box11156_2_gram25_left :=
  run_from_zero row11156Orientation.signs 0 box11156_2_gram25_left

private def box11156_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram25_left 0 0 3 4 (30170146143114) false).map Grid.toRows)
private def box11156_2_gram26_left : Option (Grid 12) := box11156_2_gram26_leftRows.map Grid.ofRows
private theorem box11156_2_gram26_left_eq : splitChild? row11156Orientation.signs box11156_2_gram25_left 0 0 3 4 (30170146143114) false = box11156_2_gram26_left := by decide +kernel

private def box11156_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_2_gram25_left 0 0 3 4 (30170146143114) true).map Grid.toRows)
private def box11156_2_gram26_right : Option (Grid 12) := box11156_2_gram26_rightRows.map Grid.ofRows
private theorem box11156_2_gram26_right_eq : splitChild? row11156Orientation.signs box11156_2_gram25_left 0 0 3 4 (30170146143114) true = box11156_2_gram26_right := by decide +kernel

private def box11156_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram26_left.bind (run row11156Orientation.signs 21 0xb183b372b172b842b14272618231213032b7b143b342b4a584937263324054ba936432648143b4324031))).map Grid.toRows)
private def box11156_2_gram27_run0 : Option (Grid 12) := box11156_2_gram27_run0Rows.map Grid.ofRows
private theorem box11156_2_gram27_run0_eq : (box11156_2_gram26_left.bind (run row11156Orientation.signs 21 0xb183b372b172b842b14272618231213032b7b143b342b4a584937263324054ba936432648143b4324031)) = box11156_2_gram27_run0 := by decide +kernel

private theorem box11156_2_gram27_run : box11156_2_gram26_left.bind (run row11156Orientation.signs 21 0xb183b372b172b842b14272618231213032b7b143b342b4a584937263324054ba936432648143b4324031) = box11156_2_gram27_run0 :=
  box11156_2_gram27_run0_eq

def box11156_2_gram27 : Tree 12 := .close 21 0xb183b372b172b842b14272618231213032b7b143b342b4a584937263324054ba936432648143b4324031
private theorem box11156_2_gram27_checked : box11156_2_gram27.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box11156_2_gram27_run (by decide +kernel)

private def box11156_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram26_right.bind (run row11156Orientation.signs 9 0x73b2b372b3423240b4a55463726340313240))).map Grid.toRows)
private def box11156_2_gram28_run0 : Option (Grid 12) := box11156_2_gram28_run0Rows.map Grid.ofRows
private theorem box11156_2_gram28_run0_eq : (box11156_2_gram26_right.bind (run row11156Orientation.signs 9 0x73b2b372b3423240b4a55463726340313240)) = box11156_2_gram28_run0 := by decide +kernel

private theorem box11156_2_gram28_run : box11156_2_gram26_right.bind (run row11156Orientation.signs 9 0x73b2b372b3423240b4a55463726340313240) = box11156_2_gram28_run0 :=
  box11156_2_gram28_run0_eq

def box11156_2_gram28 : Tree 12 := .close 9 0x73b2b372b3423240b4a55463726340313240
private theorem box11156_2_gram28_checked : box11156_2_gram28.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box11156_2_gram28_run (by decide +kernel)

def box11156_2_gram26 : Tree 12 := .split 0 0x0 3 4 (30170146143114) box11156_2_gram27 box11156_2_gram28
private theorem box11156_2_gram26_checked : box11156_2_gram26.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box11156_2_gram26_run box11156_2_gram26_left_eq box11156_2_gram26_right_eq box11156_2_gram27_checked box11156_2_gram28_checked

private def box11156_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram25_right.bind (run row11156Orientation.signs 15 0xb27672b3b673b372b362b632321032b7b6737263b3422130b4a532645463))).map Grid.toRows)
private def box11156_2_gram29_run0 : Option (Grid 12) := box11156_2_gram29_run0Rows.map Grid.ofRows
private theorem box11156_2_gram29_run0_eq : (box11156_2_gram25_right.bind (run row11156Orientation.signs 15 0xb27672b3b673b372b362b632321032b7b6737263b3422130b4a532645463)) = box11156_2_gram29_run0 := by decide +kernel

private theorem box11156_2_gram29_run : box11156_2_gram25_right.bind (run row11156Orientation.signs 15 0xb27672b3b673b372b362b632321032b7b6737263b3422130b4a532645463) = box11156_2_gram29_run0 :=
  box11156_2_gram29_run0_eq

def box11156_2_gram29 : Tree 12 := .close 15 0xb27672b3b673b372b362b632321032b7b6737263b3422130b4a532645463
private theorem box11156_2_gram29_checked : box11156_2_gram29.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box11156_2_gram29_run (by decide +kernel)

def box11156_2_gram25 : Tree 12 := .split 2 0x32404031 3 6 (127945523235962) box11156_2_gram26 box11156_2_gram29
private theorem box11156_2_gram25_checked : box11156_2_gram25.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box11156_2_gram25_run box11156_2_gram25_left_eq box11156_2_gram25_right_eq box11156_2_gram26_checked box11156_2_gram29_checked

private def box11156_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram24_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_2_gram30_run0 : Option (Grid 12) := box11156_2_gram30_run0Rows.map Grid.ofRows
private theorem box11156_2_gram30_run0_eq : (box11156_2_gram24_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_2_gram30_run0 := by decide +kernel

private theorem box11156_2_gram30_run : box11156_2_gram24_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_2_gram30_run0 :=
  box11156_2_gram30_run0_eq

def box11156_2_gram30 : Tree 12 := .close 3 0x432032644031
private theorem box11156_2_gram30_checked : box11156_2_gram30.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box11156_2_gram30_run (by decide +kernel)

def box11156_2_gram24 : Tree 12 := .split 0 0x0 3 4 (44586762362342) box11156_2_gram25 box11156_2_gram30
private theorem box11156_2_gram24_checked : box11156_2_gram24.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box11156_2_gram24_run box11156_2_gram24_left_eq box11156_2_gram24_right_eq box11156_2_gram25_checked box11156_2_gram30_checked

private def box11156_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram23_right.bind (run row11156Orientation.signs 14 0x73b2b372b3427261324121303210b4a5326454634321213063943264))).map Grid.toRows)
private def box11156_2_gram31_run0 : Option (Grid 12) := box11156_2_gram31_run0Rows.map Grid.ofRows
private theorem box11156_2_gram31_run0_eq : (box11156_2_gram23_right.bind (run row11156Orientation.signs 14 0x73b2b372b3427261324121303210b4a5326454634321213063943264)) = box11156_2_gram31_run0 := by decide +kernel

private theorem box11156_2_gram31_run : box11156_2_gram23_right.bind (run row11156Orientation.signs 14 0x73b2b372b3427261324121303210b4a5326454634321213063943264) = box11156_2_gram31_run0 :=
  box11156_2_gram31_run0_eq

def box11156_2_gram31 : Tree 12 := .close 14 0x73b2b372b3427261324121303210b4a5326454634321213063943264
private theorem box11156_2_gram31_checked : box11156_2_gram31.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box11156_2_gram31_run (by decide +kernel)

def box11156_2_gram23 : Tree 12 := .split 2 0x32404031 3 6 (145566186080326) box11156_2_gram24 box11156_2_gram31
private theorem box11156_2_gram23_checked : box11156_2_gram23.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box11156_2_gram23_run box11156_2_gram23_left_eq box11156_2_gram23_right_eq box11156_2_gram24_checked box11156_2_gram31_checked

private def box11156_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_2_gram22_right.bind (run row11156Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11156_2_gram32_run0 : Option (Grid 12) := box11156_2_gram32_run0Rows.map Grid.ofRows
private theorem box11156_2_gram32_run0_eq : (box11156_2_gram22_right.bind (run row11156Orientation.signs 2 0x31203264)) = box11156_2_gram32_run0 := by decide +kernel

private theorem box11156_2_gram32_run : box11156_2_gram22_right.bind (run row11156Orientation.signs 2 0x31203264) = box11156_2_gram32_run0 :=
  box11156_2_gram32_run0_eq

def box11156_2_gram32 : Tree 12 := .close 2 0x31203264
private theorem box11156_2_gram32_checked : box11156_2_gram32.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box11156_2_gram32_run (by decide +kernel)

def box11156_2_gram22 : Tree 12 := .split 1 0x4362 3 4 (73419994800799) box11156_2_gram23 box11156_2_gram32
private theorem box11156_2_gram22_checked : box11156_2_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_2_gram22_run box11156_2_gram22_left_eq box11156_2_gram22_right_eq box11156_2_gram23_checked box11156_2_gram32_checked

def box11156_2_gram0 : Tree 12 := .split 2 0x32102140 3 6 (110324860391599) box11156_2_gram1 box11156_2_gram22
private theorem box11156_2_gram0_checked : box11156_2_gram0.checkToFrom row11156Orientation.signs (fun _ => false) box11156_2_start = true :=
  Tree.checkToFrom_split_eq box11156_2_gram0_run box11156_2_gram0_left_eq box11156_2_gram0_right_eq box11156_2_gram1_checked box11156_2_gram22_checked

def box11156_2 : CoherenceTree 12 := .box box11156_2_gram0

theorem box11156_2_checked : box11156_2.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11156Pattern) (s := row11156Orientation.signs) (cuts := row11156Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11156_2_gram0)
    box11156_2_start_eq box11156_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
