module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30376 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30376_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30376Pattern row30376Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30376_7_start : Option (Grid 12) := box30376_7_startRows.map Grid.ofRows
private theorem box30376_7_start_eq : (some (angleStart row30376Pattern row30376Cuts (207112806300908, 207482242207841))) = box30376_7_start := by decide +kernel

private def box30376_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_7_start.bind (run row30376Orientation.signs 13 0x60827083806360826387728632868063706363a872a8a0836082))).map Grid.toRows)
private def box30376_7_gram0_run0 : Option (Grid 12) := box30376_7_gram0_run0Rows.map Grid.ofRows
private theorem box30376_7_gram0_run0_eq : (box30376_7_start.bind (run row30376Orientation.signs 13 0x60827083806360826387728632868063706363a872a8a0836082)) = box30376_7_gram0_run0 := by decide +kernel

private theorem box30376_7_gram0_run : box30376_7_start.bind (run row30376Orientation.signs 13 0x60827083806360826387728632868063706363a872a8a0836082) = box30376_7_gram0_run0 :=
  box30376_7_gram0_run0_eq

private def box30376_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_7_gram0_run0 0 0 5 6 (89680347156055) false).map Grid.toRows)
private def box30376_7_gram0_left : Option (Grid 12) := box30376_7_gram0_leftRows.map Grid.ofRows
private theorem box30376_7_gram0_left_eq : splitChild? row30376Orientation.signs box30376_7_gram0_run0 0 0 5 6 (89680347156055) false = box30376_7_gram0_left := by decide +kernel

private def box30376_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_7_gram0_run0 0 0 5 6 (89680347156055) true).map Grid.toRows)
private def box30376_7_gram0_right : Option (Grid 12) := box30376_7_gram0_rightRows.map Grid.ofRows
private theorem box30376_7_gram0_right_eq : splitChild? row30376Orientation.signs box30376_7_gram0_run0 0 0 5 6 (89680347156055) true = box30376_7_gram0_right := by decide +kernel

private def box30376_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_7_gram0_left.bind (run row30376Orientation.signs 2 0x50735386))).map Grid.toRows)
private def box30376_7_gram1_run0 : Option (Grid 12) := box30376_7_gram1_run0Rows.map Grid.ofRows
private theorem box30376_7_gram1_run0_eq : (box30376_7_gram0_left.bind (run row30376Orientation.signs 2 0x50735386)) = box30376_7_gram1_run0 := by decide +kernel

private theorem box30376_7_gram1_run : box30376_7_gram0_left.bind (run row30376Orientation.signs 2 0x50735386) = box30376_7_gram1_run0 :=
  box30376_7_gram1_run0_eq

private def box30376_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_7_gram1_run0 0 0 5 6 (56498877008984) false).map Grid.toRows)
private def box30376_7_gram1_left : Option (Grid 12) := box30376_7_gram1_leftRows.map Grid.ofRows
private theorem box30376_7_gram1_left_eq : splitChild? row30376Orientation.signs box30376_7_gram1_run0 0 0 5 6 (56498877008984) false = box30376_7_gram1_left := by decide +kernel

private def box30376_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_7_gram1_run0 0 0 5 6 (56498877008984) true).map Grid.toRows)
private def box30376_7_gram1_right : Option (Grid 12) := box30376_7_gram1_rightRows.map Grid.ofRows
private theorem box30376_7_gram1_right_eq : splitChild? row30376Orientation.signs box30376_7_gram1_run0 0 0 5 6 (56498877008984) true = box30376_7_gram1_right := by decide +kernel

private def box30376_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_7_gram1_left.bind (run row30376Orientation.signs 1 0xb652))).map Grid.toRows)
private def box30376_7_gram2_run0 : Option (Grid 12) := box30376_7_gram2_run0Rows.map Grid.ofRows
private theorem box30376_7_gram2_run0_eq : (box30376_7_gram1_left.bind (run row30376Orientation.signs 1 0xb652)) = box30376_7_gram2_run0 := by decide +kernel

private theorem box30376_7_gram2_run : box30376_7_gram1_left.bind (run row30376Orientation.signs 1 0xb652) = box30376_7_gram2_run0 :=
  box30376_7_gram2_run0_eq

def box30376_7_gram2 : Tree 12 := .close 1 0xb652
private theorem box30376_7_gram2_checked : box30376_7_gram2.checkToFrom row30376Orientation.signs (fun _ => false) box30376_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box30376_7_gram2_run (by decide +kernel)

private def box30376_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_7_gram1_right.bind (run row30376Orientation.signs 32 0xba40ba20a276a0b4b0a4a063ba536082b362b0524051504140ba54b7b497328682b5ba85b375b8655073a0639753b862b05275a850a895b7a58675865386b2658265a563))).map Grid.toRows)
private def box30376_7_gram3_run0 : Option (Grid 12) := box30376_7_gram3_run0Rows.map Grid.ofRows
private theorem box30376_7_gram3_run0_eq : (box30376_7_gram1_right.bind (run row30376Orientation.signs 32 0xba40ba20a276a0b4b0a4a063ba536082b362b0524051504140ba54b7b497328682b5ba85b375b8655073a0639753b862b05275a850a895b7a58675865386b2658265a563)) = box30376_7_gram3_run0 := by decide +kernel

private def box30376_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_7_gram3_run0.bind (run row30376Orientation.signs 2 0xba40ba20))).map Grid.toRows)
private def box30376_7_gram3_run32 : Option (Grid 12) := box30376_7_gram3_run32Rows.map Grid.ofRows
private theorem box30376_7_gram3_run32_eq : (box30376_7_gram3_run0.bind (run row30376Orientation.signs 2 0xba40ba20)) = box30376_7_gram3_run32 := by decide +kernel

private theorem box30376_7_gram3_run : box30376_7_gram1_right.bind (run row30376Orientation.signs 34 0xba40ba20a276a0b4b0a4a063ba536082b362b0524051504140ba54b7b497328682b5ba85b375b8655073a0639753b862b05275a850a895b7a58675865386b2658265a563) = box30376_7_gram3_run32 :=
  run_from_eq row30376Orientation.signs 32 2 0xba40ba20a276a0b4b0a4a063ba536082b362b0524051504140ba54b7b497328682b5ba85b375b8655073a0639753b862b05275a850a895b7a58675865386b2658265a563 box30376_7_gram3_run0_eq (box30376_7_gram3_run32_eq)

def box30376_7_gram3 : Tree 12 := .close 34 0xba40ba20a276a0b4b0a4a063ba536082b362b0524051504140ba54b7b497328682b5ba85b375b8655073a0639753b862b05275a850a895b7a58675865386b2658265a563
private theorem box30376_7_gram3_checked : box30376_7_gram3.checkToFrom row30376Orientation.signs (fun _ => false) box30376_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box30376_7_gram3_run (by decide +kernel)

def box30376_7_gram1 : Tree 12 := .split 2 0x50735386 5 6 (56498877008984) box30376_7_gram2 box30376_7_gram3
private theorem box30376_7_gram1_checked : box30376_7_gram1.checkToFrom row30376Orientation.signs (fun _ => false) box30376_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30376_7_gram1_run box30376_7_gram1_left_eq box30376_7_gram1_right_eq box30376_7_gram2_checked box30376_7_gram3_checked

private def box30376_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_7_gram0_right.bind (run row30376Orientation.signs 4 0x6583536221505062))).map Grid.toRows)
private def box30376_7_gram4_run0 : Option (Grid 12) := box30376_7_gram4_run0Rows.map Grid.ofRows
private theorem box30376_7_gram4_run0_eq : (box30376_7_gram0_right.bind (run row30376Orientation.signs 4 0x6583536221505062)) = box30376_7_gram4_run0 := by decide +kernel

private theorem box30376_7_gram4_run : box30376_7_gram0_right.bind (run row30376Orientation.signs 4 0x6583536221505062) = box30376_7_gram4_run0 :=
  box30376_7_gram4_run0_eq

private def box30376_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_7_gram4_run0 0 0 5 6 (119539964790062) false).map Grid.toRows)
private def box30376_7_gram4_left : Option (Grid 12) := box30376_7_gram4_leftRows.map Grid.ofRows
private theorem box30376_7_gram4_left_eq : splitChild? row30376Orientation.signs box30376_7_gram4_run0 0 0 5 6 (119539964790062) false = box30376_7_gram4_left := by decide +kernel

private def box30376_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_7_gram4_run0 0 0 5 6 (119539964790062) true).map Grid.toRows)
private def box30376_7_gram4_right : Option (Grid 12) := box30376_7_gram4_rightRows.map Grid.ofRows
private theorem box30376_7_gram4_right_eq : splitChild? row30376Orientation.signs box30376_7_gram4_run0 0 0 5 6 (119539964790062) true = box30376_7_gram4_right := by decide +kernel

private def box30376_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_7_gram4_left.bind (run row30376Orientation.signs 29 0x6082b4715471215071207165316570a35073a0638063608250626152215070a35073a06380636082b86295b75497a586758653863286b2658265))).map Grid.toRows)
private def box30376_7_gram5_run0 : Option (Grid 12) := box30376_7_gram5_run0Rows.map Grid.ofRows
private theorem box30376_7_gram5_run0_eq : (box30376_7_gram4_left.bind (run row30376Orientation.signs 29 0x6082b4715471215071207165316570a35073a0638063608250626152215070a35073a06380636082b86295b75497a586758653863286b2658265)) = box30376_7_gram5_run0 := by decide +kernel

private theorem box30376_7_gram5_run : box30376_7_gram4_left.bind (run row30376Orientation.signs 29 0x6082b4715471215071207165316570a35073a0638063608250626152215070a35073a06380636082b86295b75497a586758653863286b2658265) = box30376_7_gram5_run0 :=
  box30376_7_gram5_run0_eq

private def box30376_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_7_gram5_run0 0 0 5 6 (104610155973058) false).map Grid.toRows)
private def box30376_7_gram5_left : Option (Grid 12) := box30376_7_gram5_leftRows.map Grid.ofRows
private theorem box30376_7_gram5_left_eq : splitChild? row30376Orientation.signs box30376_7_gram5_run0 0 0 5 6 (104610155973058) false = box30376_7_gram5_left := by decide +kernel

private def box30376_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_7_gram5_run0 0 0 5 6 (104610155973058) true).map Grid.toRows)
private def box30376_7_gram5_right : Option (Grid 12) := box30376_7_gram5_rightRows.map Grid.ofRows
private theorem box30376_7_gram5_right_eq : splitChild? row30376Orientation.signs box30376_7_gram5_run0 0 0 5 6 (104610155973058) true = box30376_7_gram5_right := by decide +kernel

private def box30376_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_7_gram5_left.bind (run row30376Orientation.signs 32 0x917591a4715454a3a953975343a2a152a1325471425142317120312043b975a895b754b7b497a58675865386a2867286328682b5b865b765b365b2657165a5636152))).map Grid.toRows)
private def box30376_7_gram6_run0 : Option (Grid 12) := box30376_7_gram6_run0Rows.map Grid.ofRows
private theorem box30376_7_gram6_run0_eq : (box30376_7_gram5_left.bind (run row30376Orientation.signs 32 0x917591a4715454a3a953975343a2a152a1325471425142317120312043b975a895b754b7b497a58675865386a2867286328682b5b865b765b365b2657165a5636152)) = box30376_7_gram6_run0 := by decide +kernel

private def box30376_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_7_gram6_run0.bind (run row30376Orientation.signs 1 0x9175))).map Grid.toRows)
private def box30376_7_gram6_run32 : Option (Grid 12) := box30376_7_gram6_run32Rows.map Grid.ofRows
private theorem box30376_7_gram6_run32_eq : (box30376_7_gram6_run0.bind (run row30376Orientation.signs 1 0x9175)) = box30376_7_gram6_run32 := by decide +kernel

private theorem box30376_7_gram6_run : box30376_7_gram5_left.bind (run row30376Orientation.signs 33 0x917591a4715454a3a953975343a2a152a1325471425142317120312043b975a895b754b7b497a58675865386a2867286328682b5b865b765b365b2657165a5636152) = box30376_7_gram6_run32 :=
  run_from_eq row30376Orientation.signs 32 1 0x917591a4715454a3a953975343a2a152a1325471425142317120312043b975a895b754b7b497a58675865386a2867286328682b5b865b765b365b2657165a5636152 box30376_7_gram6_run0_eq (box30376_7_gram6_run32_eq)

def box30376_7_gram6 : Tree 12 := .close 33 0x917591a4715454a3a953975343a2a152a1325471425142317120312043b975a895b754b7b497a58675865386a2867286328682b5b865b765b365b2657165a5636152
private theorem box30376_7_gram6_checked : box30376_7_gram6.checkToFrom row30376Orientation.signs (fun _ => false) box30376_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box30376_7_gram6_run (by decide +kernel)

private def box30376_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_7_gram5_right.bind (run row30376Orientation.signs 19 0x50212150213031b991b73286b375b765b365826591a4a1637163a95397536153536250626152))).map Grid.toRows)
private def box30376_7_gram7_run0 : Option (Grid 12) := box30376_7_gram7_run0Rows.map Grid.ofRows
private theorem box30376_7_gram7_run0_eq : (box30376_7_gram5_right.bind (run row30376Orientation.signs 19 0x50212150213031b991b73286b375b765b365826591a4a1637163a95397536153536250626152)) = box30376_7_gram7_run0 := by decide +kernel

private theorem box30376_7_gram7_run : box30376_7_gram5_right.bind (run row30376Orientation.signs 19 0x50212150213031b991b73286b375b765b365826591a4a1637163a95397536153536250626152) = box30376_7_gram7_run0 :=
  box30376_7_gram7_run0_eq

def box30376_7_gram7 : Tree 12 := .close 19 0x50212150213031b991b73286b375b765b365826591a4a1637163a95397536153536250626152
private theorem box30376_7_gram7_checked : box30376_7_gram7.checkToFrom row30376Orientation.signs (fun _ => false) box30376_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box30376_7_gram7_run (by decide +kernel)

def box30376_7_gram5 : Tree 12 := .split 29 0x6082b4715471215071207165316570a35073a0638063608250626152215070a35073a06380636082b86295b75497a586758653863286b2658265 5 6 (104610155973058) box30376_7_gram6 box30376_7_gram7
private theorem box30376_7_gram5_checked : box30376_7_gram5.checkToFrom row30376Orientation.signs (fun _ => false) box30376_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box30376_7_gram5_run box30376_7_gram5_left_eq box30376_7_gram5_right_eq box30376_7_gram6_checked box30376_7_gram7_checked

private def box30376_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_7_gram4_right.bind (run row30376Orientation.signs 27 0x319696b5316591a4a194957475836583a163a95361525471536195b791b7a58653863185816571656583716361532153756253626152))).map Grid.toRows)
private def box30376_7_gram8_run0 : Option (Grid 12) := box30376_7_gram8_run0Rows.map Grid.ofRows
private theorem box30376_7_gram8_run0_eq : (box30376_7_gram4_right.bind (run row30376Orientation.signs 27 0x319696b5316591a4a194957475836583a163a95361525471536195b791b7a58653863185816571656583716361532153756253626152)) = box30376_7_gram8_run0 := by decide +kernel

private theorem box30376_7_gram8_run : box30376_7_gram4_right.bind (run row30376Orientation.signs 27 0x319696b5316591a4a194957475836583a163a95361525471536195b791b7a58653863185816571656583716361532153756253626152) = box30376_7_gram8_run0 :=
  box30376_7_gram8_run0_eq

def box30376_7_gram8 : Tree 12 := .close 27 0x319696b5316591a4a194957475836583a163a95361525471536195b791b7a58653863185816571656583716361532153756253626152
private theorem box30376_7_gram8_checked : box30376_7_gram8.checkToFrom row30376Orientation.signs (fun _ => false) box30376_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box30376_7_gram8_run (by decide +kernel)

def box30376_7_gram4 : Tree 12 := .split 4 0x6583536221505062 5 6 (119539964790062) box30376_7_gram5 box30376_7_gram8
private theorem box30376_7_gram4_checked : box30376_7_gram4.checkToFrom row30376Orientation.signs (fun _ => false) box30376_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30376_7_gram4_run box30376_7_gram4_left_eq box30376_7_gram4_right_eq box30376_7_gram5_checked box30376_7_gram8_checked

def box30376_7_gram0 : Tree 12 := .split 13 0x60827083806360826387728632868063706363a872a8a0836082 5 6 (89680347156055) box30376_7_gram1 box30376_7_gram4
private theorem box30376_7_gram0_checked : box30376_7_gram0.checkToFrom row30376Orientation.signs (fun _ => false) box30376_7_start = true :=
  Tree.checkToFrom_split_eq box30376_7_gram0_run box30376_7_gram0_left_eq box30376_7_gram0_right_eq box30376_7_gram1_checked box30376_7_gram4_checked

def box30376_7 : CoherenceTree 12 := .box box30376_7_gram0

theorem box30376_7_checked : box30376_7.withAngles row30376Pattern row30376Orientation.signs row30376Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30376Pattern) (s := row30376Orientation.signs) (cuts := row30376Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30376_7_gram0)
    box30376_7_start_eq box30376_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
