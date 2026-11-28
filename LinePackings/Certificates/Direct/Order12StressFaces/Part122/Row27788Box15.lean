module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27788 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27788_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27788Pattern row27788Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27788_15_start : Option (Grid 12) := box27788_15_startRows.map Grid.ofRows
private theorem box27788_15_start_eq : (some (angleStart row27788Pattern row27788Cuts (209329421742506, 209698857649439))) = box27788_15_start := by decide +kernel

private def box27788_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_start.bind (run row27788Orientation.signs 4 0x3210439021303210))).map Grid.toRows)
private def box27788_15_gram0_run0 : Option (Grid 12) := box27788_15_gram0_run0Rows.map Grid.ofRows
private theorem box27788_15_gram0_run0_eq : (box27788_15_start.bind (run row27788Orientation.signs 4 0x3210439021303210)) = box27788_15_gram0_run0 := by decide +kernel

private theorem box27788_15_gram0_run : box27788_15_start.bind (run row27788Orientation.signs 4 0x3210439021303210) = box27788_15_gram0_run0 :=
  box27788_15_gram0_run0_eq

private def box27788_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram0_run0 0 0 4 8 (-109046027133178) false).map Grid.toRows)
private def box27788_15_gram0_left : Option (Grid 12) := box27788_15_gram0_leftRows.map Grid.ofRows
private theorem box27788_15_gram0_left_eq : splitChild? row27788Orientation.signs box27788_15_gram0_run0 0 0 4 8 (-109046027133178) false = box27788_15_gram0_left := by decide +kernel

private def box27788_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram0_run0 0 0 4 8 (-109046027133178) true).map Grid.toRows)
private def box27788_15_gram0_right : Option (Grid 12) := box27788_15_gram0_rightRows.map Grid.ofRows
private theorem box27788_15_gram0_right_eq : splitChild? row27788Orientation.signs box27788_15_gram0_run0 0 0 4 8 (-109046027133178) true = box27788_15_gram0_right := by decide +kernel

private def box27788_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram0_left.bind (run row27788Orientation.signs 4 0x92303240b4984381))).map Grid.toRows)
private def box27788_15_gram1_run0 : Option (Grid 12) := box27788_15_gram1_run0Rows.map Grid.ofRows
private theorem box27788_15_gram1_run0_eq : (box27788_15_gram0_left.bind (run row27788Orientation.signs 4 0x92303240b4984381)) = box27788_15_gram1_run0 := by decide +kernel

private theorem box27788_15_gram1_run : box27788_15_gram0_left.bind (run row27788Orientation.signs 4 0x92303240b4984381) = box27788_15_gram1_run0 :=
  box27788_15_gram1_run0_eq

private def box27788_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram1_run0 0 0 3 4 (94357703424879) false).map Grid.toRows)
private def box27788_15_gram1_left : Option (Grid 12) := box27788_15_gram1_leftRows.map Grid.ofRows
private theorem box27788_15_gram1_left_eq : splitChild? row27788Orientation.signs box27788_15_gram1_run0 0 0 3 4 (94357703424879) false = box27788_15_gram1_left := by decide +kernel

private def box27788_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram1_run0 0 0 3 4 (94357703424879) true).map Grid.toRows)
private def box27788_15_gram1_right : Option (Grid 12) := box27788_15_gram1_rightRows.map Grid.ofRows
private theorem box27788_15_gram1_right_eq : splitChild? row27788Orientation.signs box27788_15_gram1_run0 0 0 3 4 (94357703424879) true = box27788_15_gram1_right := by decide +kernel

private def box27788_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram1_left.bind (run row27788Orientation.signs 10 0xb0719240324070329231403132402130b1949143))).map Grid.toRows)
private def box27788_15_gram2_run0 : Option (Grid 12) := box27788_15_gram2_run0Rows.map Grid.ofRows
private theorem box27788_15_gram2_run0_eq : (box27788_15_gram1_left.bind (run row27788Orientation.signs 10 0xb0719240324070329231403132402130b1949143)) = box27788_15_gram2_run0 := by decide +kernel

private theorem box27788_15_gram2_run : box27788_15_gram1_left.bind (run row27788Orientation.signs 10 0xb0719240324070329231403132402130b1949143) = box27788_15_gram2_run0 :=
  box27788_15_gram2_run0_eq

private def box27788_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram2_run0 0 0 4 8 (-141249866018152) false).map Grid.toRows)
private def box27788_15_gram2_left : Option (Grid 12) := box27788_15_gram2_leftRows.map Grid.ofRows
private theorem box27788_15_gram2_left_eq : splitChild? row27788Orientation.signs box27788_15_gram2_run0 0 0 4 8 (-141249866018152) false = box27788_15_gram2_left := by decide +kernel

private def box27788_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram2_run0 0 0 4 8 (-141249866018152) true).map Grid.toRows)
private def box27788_15_gram2_right : Option (Grid 12) := box27788_15_gram2_rightRows.map Grid.ofRows
private theorem box27788_15_gram2_right_eq : splitChild? row27788Orientation.signs box27788_15_gram2_run0 0 0 4 8 (-141249866018152) true = box27788_15_gram2_right := by decide +kernel

private def box27788_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram2_left.bind (run row27788Orientation.signs 3 0x804343919184))).map Grid.toRows)
private def box27788_15_gram3_run0 : Option (Grid 12) := box27788_15_gram3_run0Rows.map Grid.ofRows
private theorem box27788_15_gram3_run0_eq : (box27788_15_gram2_left.bind (run row27788Orientation.signs 3 0x804343919184)) = box27788_15_gram3_run0 := by decide +kernel

private theorem box27788_15_gram3_run : box27788_15_gram2_left.bind (run row27788Orientation.signs 3 0x804343919184) = box27788_15_gram3_run0 :=
  box27788_15_gram3_run0_eq

def box27788_15_gram3 : Tree 12 := .close 3 0x804343919184
private theorem box27788_15_gram3_checked : box27788_15_gram3.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27788_15_gram3_run (by decide +kernel)

private def box27788_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram2_right.bind (run row27788Orientation.signs 9 0x92b7974292b7974292b797849742b2812130))).map Grid.toRows)
private def box27788_15_gram4_run0 : Option (Grid 12) := box27788_15_gram4_run0Rows.map Grid.ofRows
private theorem box27788_15_gram4_run0_eq : (box27788_15_gram2_right.bind (run row27788Orientation.signs 9 0x92b7974292b7974292b797849742b2812130)) = box27788_15_gram4_run0 := by decide +kernel

private theorem box27788_15_gram4_run : box27788_15_gram2_right.bind (run row27788Orientation.signs 9 0x92b7974292b7974292b797849742b2812130) = box27788_15_gram4_run0 :=
  box27788_15_gram4_run0_eq

private def box27788_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram4_run0 0 0 3 4 (74957744038032) false).map Grid.toRows)
private def box27788_15_gram4_left : Option (Grid 12) := box27788_15_gram4_leftRows.map Grid.ofRows
private theorem box27788_15_gram4_left_eq : splitChild? row27788Orientation.signs box27788_15_gram4_run0 0 0 3 4 (74957744038032) false = box27788_15_gram4_left := by decide +kernel

private def box27788_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram4_run0 0 0 3 4 (74957744038032) true).map Grid.toRows)
private def box27788_15_gram4_right : Option (Grid 12) := box27788_15_gram4_rightRows.map Grid.ofRows
private theorem box27788_15_gram4_right_eq : splitChild? row27788Orientation.signs box27788_15_gram4_run0 0 0 3 4 (74957744038032) true = box27788_15_gram4_right := by decide +kernel

private def box27788_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram4_left.bind (run row27788Orientation.signs 12 0xb490b420b294b07270327041b29092403240b09440939043))).map Grid.toRows)
private def box27788_15_gram5_run0 : Option (Grid 12) := box27788_15_gram5_run0Rows.map Grid.ofRows
private theorem box27788_15_gram5_run0_eq : (box27788_15_gram4_left.bind (run row27788Orientation.signs 12 0xb490b420b294b07270327041b29092403240b09440939043)) = box27788_15_gram5_run0 := by decide +kernel

private theorem box27788_15_gram5_run : box27788_15_gram4_left.bind (run row27788Orientation.signs 12 0xb490b420b294b07270327041b29092403240b09440939043) = box27788_15_gram5_run0 :=
  box27788_15_gram5_run0_eq

def box27788_15_gram5 : Tree 12 := .close 12 0xb490b420b294b07270327041b29092403240b09440939043
private theorem box27788_15_gram5_checked : box27788_15_gram5.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box27788_15_gram5_run (by decide +kernel)

private def box27788_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram4_right.bind (run row27788Orientation.signs 16 0x94b0b490b420b294b07292b7b2947094b243974292403240b394b09490434031))).map Grid.toRows)
private def box27788_15_gram6_run0 : Option (Grid 12) := box27788_15_gram6_run0Rows.map Grid.ofRows
private theorem box27788_15_gram6_run0_eq : (box27788_15_gram4_right.bind (run row27788Orientation.signs 16 0x94b0b490b420b294b07292b7b2947094b243974292403240b394b09490434031)) = box27788_15_gram6_run0 := by decide +kernel

private theorem box27788_15_gram6_run : box27788_15_gram4_right.bind (run row27788Orientation.signs 16 0x94b0b490b420b294b07292b7b2947094b243974292403240b394b09490434031) = box27788_15_gram6_run0 :=
  box27788_15_gram6_run0_eq

def box27788_15_gram6 : Tree 12 := .close 16 0x94b0b490b420b294b07292b7b2947094b243974292403240b394b09490434031
private theorem box27788_15_gram6_checked : box27788_15_gram6.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box27788_15_gram6_run (by decide +kernel)

def box27788_15_gram4 : Tree 12 := .split 9 0x92b7974292b7974292b797849742b2812130 3 4 (74957744038032) box27788_15_gram5 box27788_15_gram6
private theorem box27788_15_gram4_checked : box27788_15_gram4.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27788_15_gram4_run box27788_15_gram4_left_eq box27788_15_gram4_right_eq box27788_15_gram5_checked box27788_15_gram6_checked

def box27788_15_gram2 : Tree 12 := .split 10 0xb0719240324070329231403132402130b1949143 4 8 (-141249866018152) box27788_15_gram3 box27788_15_gram4
private theorem box27788_15_gram2_checked : box27788_15_gram2.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27788_15_gram2_run box27788_15_gram2_left_eq box27788_15_gram2_right_eq box27788_15_gram3_checked box27788_15_gram4_checked

private def box27788_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram1_right.bind (run row27788Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27788_15_gram7_run0 : Option (Grid 12) := box27788_15_gram7_run0Rows.map Grid.ofRows
private theorem box27788_15_gram7_run0_eq : (box27788_15_gram1_right.bind (run row27788Orientation.signs 1 0x8043)) = box27788_15_gram7_run0 := by decide +kernel

private theorem box27788_15_gram7_run : box27788_15_gram1_right.bind (run row27788Orientation.signs 1 0x8043) = box27788_15_gram7_run0 :=
  box27788_15_gram7_run0_eq

def box27788_15_gram7 : Tree 12 := .close 1 0x8043
private theorem box27788_15_gram7_checked : box27788_15_gram7.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box27788_15_gram7_run (by decide +kernel)

def box27788_15_gram1 : Tree 12 := .split 4 0x92303240b4984381 3 4 (94357703424879) box27788_15_gram2 box27788_15_gram7
private theorem box27788_15_gram1_checked : box27788_15_gram1.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27788_15_gram1_run box27788_15_gram1_left_eq box27788_15_gram1_right_eq box27788_15_gram2_checked box27788_15_gram7_checked

private def box27788_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram0_right.bind (run row27788Orientation.signs 1 0xb487))).map Grid.toRows)
private def box27788_15_gram8_run0 : Option (Grid 12) := box27788_15_gram8_run0Rows.map Grid.ofRows
private theorem box27788_15_gram8_run0_eq : (box27788_15_gram0_right.bind (run row27788Orientation.signs 1 0xb487)) = box27788_15_gram8_run0 := by decide +kernel

private theorem box27788_15_gram8_run : box27788_15_gram0_right.bind (run row27788Orientation.signs 1 0xb487) = box27788_15_gram8_run0 :=
  box27788_15_gram8_run0_eq

private def box27788_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram8_run0 0 0 3 4 (125114827408375) false).map Grid.toRows)
private def box27788_15_gram8_left : Option (Grid 12) := box27788_15_gram8_leftRows.map Grid.ofRows
private theorem box27788_15_gram8_left_eq : splitChild? row27788Orientation.signs box27788_15_gram8_run0 0 0 3 4 (125114827408375) false = box27788_15_gram8_left := by decide +kernel

private def box27788_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram8_run0 0 0 3 4 (125114827408375) true).map Grid.toRows)
private def box27788_15_gram8_right : Option (Grid 12) := box27788_15_gram8_rightRows.map Grid.ofRows
private theorem box27788_15_gram8_right_eq : splitChild? row27788Orientation.signs box27788_15_gram8_run0 0 0 3 4 (125114827408375) true = box27788_15_gram8_right := by decide +kernel

private def box27788_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram8_left.bind (run row27788Orientation.signs 4 0x9230213091433240))).map Grid.toRows)
private def box27788_15_gram9_run0 : Option (Grid 12) := box27788_15_gram9_run0Rows.map Grid.ofRows
private theorem box27788_15_gram9_run0_eq : (box27788_15_gram8_left.bind (run row27788Orientation.signs 4 0x9230213091433240)) = box27788_15_gram9_run0 := by decide +kernel

private theorem box27788_15_gram9_run : box27788_15_gram8_left.bind (run row27788Orientation.signs 4 0x9230213091433240) = box27788_15_gram9_run0 :=
  box27788_15_gram9_run0_eq

private def box27788_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram9_run0 0 0 4 8 (-71399955355035) false).map Grid.toRows)
private def box27788_15_gram9_left : Option (Grid 12) := box27788_15_gram9_leftRows.map Grid.ofRows
private theorem box27788_15_gram9_left_eq : splitChild? row27788Orientation.signs box27788_15_gram9_run0 0 0 4 8 (-71399955355035) false = box27788_15_gram9_left := by decide +kernel

private def box27788_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram9_run0 0 0 4 8 (-71399955355035) true).map Grid.toRows)
private def box27788_15_gram9_right : Option (Grid 12) := box27788_15_gram9_rightRows.map Grid.ofRows
private theorem box27788_15_gram9_right_eq : splitChild? row27788Orientation.signs box27788_15_gram9_run0 0 0 4 8 (-71399955355035) true = box27788_15_gram9_right := by decide +kernel

private def box27788_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram9_left.bind (run row27788Orientation.signs 5 0xba74a7849784b2848274))).map Grid.toRows)
private def box27788_15_gram10_run0 : Option (Grid 12) := box27788_15_gram10_run0Rows.map Grid.ofRows
private theorem box27788_15_gram10_run0_eq : (box27788_15_gram9_left.bind (run row27788Orientation.signs 5 0xba74a7849784b2848274)) = box27788_15_gram10_run0 := by decide +kernel

private theorem box27788_15_gram10_run : box27788_15_gram9_left.bind (run row27788Orientation.signs 5 0xba74a7849784b2848274) = box27788_15_gram10_run0 :=
  box27788_15_gram10_run0_eq

private def box27788_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram10_run0 0 0 3 4 (88642940384707) false).map Grid.toRows)
private def box27788_15_gram10_left : Option (Grid 12) := box27788_15_gram10_leftRows.map Grid.ofRows
private theorem box27788_15_gram10_left_eq : splitChild? row27788Orientation.signs box27788_15_gram10_run0 0 0 3 4 (88642940384707) false = box27788_15_gram10_left := by decide +kernel

private def box27788_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram10_run0 0 0 3 4 (88642940384707) true).map Grid.toRows)
private def box27788_15_gram10_right : Option (Grid 12) := box27788_15_gram10_rightRows.map Grid.ofRows
private theorem box27788_15_gram10_right_eq : splitChild? row27788Orientation.signs box27788_15_gram10_run0 0 0 3 4 (88642940384707) true = box27788_15_gram10_right := by decide +kernel

private def box27788_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram10_left.bind (run row27788Orientation.signs 4 0x9240409392313240))).map Grid.toRows)
private def box27788_15_gram11_run0 : Option (Grid 12) := box27788_15_gram11_run0Rows.map Grid.ofRows
private theorem box27788_15_gram11_run0_eq : (box27788_15_gram10_left.bind (run row27788Orientation.signs 4 0x9240409392313240)) = box27788_15_gram11_run0 := by decide +kernel

private theorem box27788_15_gram11_run : box27788_15_gram10_left.bind (run row27788Orientation.signs 4 0x9240409392313240) = box27788_15_gram11_run0 :=
  box27788_15_gram11_run0_eq

private def box27788_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram11_run0 0 0 4 8 (-90222991244107) false).map Grid.toRows)
private def box27788_15_gram11_left : Option (Grid 12) := box27788_15_gram11_leftRows.map Grid.ofRows
private theorem box27788_15_gram11_left_eq : splitChild? row27788Orientation.signs box27788_15_gram11_run0 0 0 4 8 (-90222991244107) false = box27788_15_gram11_left := by decide +kernel

private def box27788_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram11_run0 0 0 4 8 (-90222991244107) true).map Grid.toRows)
private def box27788_15_gram11_right : Option (Grid 12) := box27788_15_gram11_rightRows.map Grid.ofRows
private theorem box27788_15_gram11_right_eq : splitChild? row27788Orientation.signs box27788_15_gram11_run0 0 0 4 8 (-90222991244107) true = box27788_15_gram11_right := by decide +kernel

private def box27788_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram11_left.bind (run row27788Orientation.signs 10 0xb294b072974292b7b2947094974292b797849742))).map Grid.toRows)
private def box27788_15_gram12_run0 : Option (Grid 12) := box27788_15_gram12_run0Rows.map Grid.ofRows
private theorem box27788_15_gram12_run0_eq : (box27788_15_gram11_left.bind (run row27788Orientation.signs 10 0xb294b072974292b7b2947094974292b797849742)) = box27788_15_gram12_run0 := by decide +kernel

private theorem box27788_15_gram12_run : box27788_15_gram11_left.bind (run row27788Orientation.signs 10 0xb294b072974292b7b2947094974292b797849742) = box27788_15_gram12_run0 :=
  box27788_15_gram12_run0_eq

private def box27788_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram12_run0 0 0 3 4 (73442470514898) false).map Grid.toRows)
private def box27788_15_gram12_left : Option (Grid 12) := box27788_15_gram12_leftRows.map Grid.ofRows
private theorem box27788_15_gram12_left_eq : splitChild? row27788Orientation.signs box27788_15_gram12_run0 0 0 3 4 (73442470514898) false = box27788_15_gram12_left := by decide +kernel

private def box27788_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram12_run0 0 0 3 4 (73442470514898) true).map Grid.toRows)
private def box27788_15_gram12_right : Option (Grid 12) := box27788_15_gram12_rightRows.map Grid.ofRows
private theorem box27788_15_gram12_right_eq : splitChild? row27788Orientation.signs box27788_15_gram12_run0 0 0 3 4 (73442470514898) true = box27788_15_gram12_right := by decide +kernel

private def box27788_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram12_left.bind (run row27788Orientation.signs 2 0x43104093))).map Grid.toRows)
private def box27788_15_gram13_run0 : Option (Grid 12) := box27788_15_gram13_run0Rows.map Grid.ofRows
private theorem box27788_15_gram13_run0_eq : (box27788_15_gram12_left.bind (run row27788Orientation.signs 2 0x43104093)) = box27788_15_gram13_run0 := by decide +kernel

private theorem box27788_15_gram13_run : box27788_15_gram12_left.bind (run row27788Orientation.signs 2 0x43104093) = box27788_15_gram13_run0 :=
  box27788_15_gram13_run0_eq

def box27788_15_gram13 : Tree 12 := .close 2 0x43104093
private theorem box27788_15_gram13_checked : box27788_15_gram13.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box27788_15_gram13_run (by decide +kernel)

private def box27788_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram12_right.bind (run row27788Orientation.signs 7 0x40b9b0727042b420b09470944031))).map Grid.toRows)
private def box27788_15_gram14_run0 : Option (Grid 12) := box27788_15_gram14_run0Rows.map Grid.ofRows
private theorem box27788_15_gram14_run0_eq : (box27788_15_gram12_right.bind (run row27788Orientation.signs 7 0x40b9b0727042b420b09470944031)) = box27788_15_gram14_run0 := by decide +kernel

private theorem box27788_15_gram14_run : box27788_15_gram12_right.bind (run row27788Orientation.signs 7 0x40b9b0727042b420b09470944031) = box27788_15_gram14_run0 :=
  box27788_15_gram14_run0_eq

def box27788_15_gram14 : Tree 12 := .close 7 0x40b9b0727042b420b09470944031
private theorem box27788_15_gram14_checked : box27788_15_gram14.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box27788_15_gram14_run (by decide +kernel)

def box27788_15_gram12 : Tree 12 := .split 10 0xb294b072974292b7b2947094974292b797849742 3 4 (73442470514898) box27788_15_gram13 box27788_15_gram14
private theorem box27788_15_gram12_checked : box27788_15_gram12.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box27788_15_gram12_run box27788_15_gram12_left_eq box27788_15_gram12_right_eq box27788_15_gram13_checked box27788_15_gram14_checked

private def box27788_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram11_right.bind (run row27788Orientation.signs 5 0x30848043804280328243))).map Grid.toRows)
private def box27788_15_gram15_run0 : Option (Grid 12) := box27788_15_gram15_run0Rows.map Grid.ofRows
private theorem box27788_15_gram15_run0_eq : (box27788_15_gram11_right.bind (run row27788Orientation.signs 5 0x30848043804280328243)) = box27788_15_gram15_run0 := by decide +kernel

private theorem box27788_15_gram15_run : box27788_15_gram11_right.bind (run row27788Orientation.signs 5 0x30848043804280328243) = box27788_15_gram15_run0 :=
  box27788_15_gram15_run0_eq

def box27788_15_gram15 : Tree 12 := .close 5 0x30848043804280328243
private theorem box27788_15_gram15_checked : box27788_15_gram15.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box27788_15_gram15_run (by decide +kernel)

def box27788_15_gram11 : Tree 12 := .split 4 0x9240409392313240 4 8 (-90222991244107) box27788_15_gram12 box27788_15_gram15
private theorem box27788_15_gram11_checked : box27788_15_gram11.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box27788_15_gram11_run box27788_15_gram11_left_eq box27788_15_gram11_right_eq box27788_15_gram12_checked box27788_15_gram15_checked

private def box27788_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram10_right.bind (run row27788Orientation.signs 27 0x431040b9b072b420b294b094b42092b7b2947094b072974292b7b29470949742b2a992b7a287b094b074974270329240324092314031))).map Grid.toRows)
private def box27788_15_gram16_run0 : Option (Grid 12) := box27788_15_gram16_run0Rows.map Grid.ofRows
private theorem box27788_15_gram16_run0_eq : (box27788_15_gram10_right.bind (run row27788Orientation.signs 27 0x431040b9b072b420b294b094b42092b7b2947094b072974292b7b29470949742b2a992b7a287b094b074974270329240324092314031)) = box27788_15_gram16_run0 := by decide +kernel

private theorem box27788_15_gram16_run : box27788_15_gram10_right.bind (run row27788Orientation.signs 27 0x431040b9b072b420b294b094b42092b7b2947094b072974292b7b29470949742b2a992b7a287b094b074974270329240324092314031) = box27788_15_gram16_run0 :=
  box27788_15_gram16_run0_eq

def box27788_15_gram16 : Tree 12 := .close 27 0x431040b9b072b420b294b094b42092b7b2947094b072974292b7b29470949742b2a992b7a287b094b074974270329240324092314031
private theorem box27788_15_gram16_checked : box27788_15_gram16.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box27788_15_gram16_run (by decide +kernel)

def box27788_15_gram10 : Tree 12 := .split 5 0xba74a7849784b2848274 3 4 (88642940384707) box27788_15_gram11 box27788_15_gram16
private theorem box27788_15_gram10_checked : box27788_15_gram10.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box27788_15_gram10_run box27788_15_gram10_left_eq box27788_15_gram10_right_eq box27788_15_gram11_checked box27788_15_gram16_checked

private def box27788_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram9_right.bind (run row27788Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27788_15_gram17_run0 : Option (Grid 12) := box27788_15_gram17_run0Rows.map Grid.ofRows
private theorem box27788_15_gram17_run0_eq : (box27788_15_gram9_right.bind (run row27788Orientation.signs 2 0xa487a784)) = box27788_15_gram17_run0 := by decide +kernel

private theorem box27788_15_gram17_run : box27788_15_gram9_right.bind (run row27788Orientation.signs 2 0xa487a784) = box27788_15_gram17_run0 :=
  box27788_15_gram17_run0_eq

def box27788_15_gram17 : Tree 12 := .close 2 0xa487a784
private theorem box27788_15_gram17_checked : box27788_15_gram17.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box27788_15_gram17_run (by decide +kernel)

def box27788_15_gram9 : Tree 12 := .split 4 0x9230213091433240 4 8 (-71399955355035) box27788_15_gram10 box27788_15_gram17
private theorem box27788_15_gram9_checked : box27788_15_gram9.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box27788_15_gram9_run box27788_15_gram9_left_eq box27788_15_gram9_right_eq box27788_15_gram10_checked box27788_15_gram17_checked

private def box27788_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram8_right.bind (run row27788Orientation.signs 1 0xb473))).map Grid.toRows)
private def box27788_15_gram18_run0 : Option (Grid 12) := box27788_15_gram18_run0Rows.map Grid.ofRows
private theorem box27788_15_gram18_run0_eq : (box27788_15_gram8_right.bind (run row27788Orientation.signs 1 0xb473)) = box27788_15_gram18_run0 := by decide +kernel

private theorem box27788_15_gram18_run : box27788_15_gram8_right.bind (run row27788Orientation.signs 1 0xb473) = box27788_15_gram18_run0 :=
  box27788_15_gram18_run0_eq

private def box27788_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram18_run0 0 0 4 8 (-71399955355035) false).map Grid.toRows)
private def box27788_15_gram18_left : Option (Grid 12) := box27788_15_gram18_leftRows.map Grid.ofRows
private theorem box27788_15_gram18_left_eq : splitChild? row27788Orientation.signs box27788_15_gram18_run0 0 0 4 8 (-71399955355035) false = box27788_15_gram18_left := by decide +kernel

private def box27788_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram18_run0 0 0 4 8 (-71399955355035) true).map Grid.toRows)
private def box27788_15_gram18_right : Option (Grid 12) := box27788_15_gram18_rightRows.map Grid.ofRows
private theorem box27788_15_gram18_right_eq : splitChild? row27788Orientation.signs box27788_15_gram18_run0 0 0 4 8 (-71399955355035) true = box27788_15_gram18_right := by decide +kernel

private def box27788_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram18_left.bind (run row27788Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box27788_15_gram19_run0 : Option (Grid 12) := box27788_15_gram19_run0Rows.map Grid.ofRows
private theorem box27788_15_gram19_run0_eq : (box27788_15_gram18_left.bind (run row27788Orientation.signs 2 0x40314381)) = box27788_15_gram19_run0 := by decide +kernel

private theorem box27788_15_gram19_run : box27788_15_gram18_left.bind (run row27788Orientation.signs 2 0x40314381) = box27788_15_gram19_run0 :=
  box27788_15_gram19_run0_eq

private def box27788_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram19_run0 0 0 3 4 (147139727304532) false).map Grid.toRows)
private def box27788_15_gram19_left : Option (Grid 12) := box27788_15_gram19_leftRows.map Grid.ofRows
private theorem box27788_15_gram19_left_eq : splitChild? row27788Orientation.signs box27788_15_gram19_run0 0 0 3 4 (147139727304532) false = box27788_15_gram19_left := by decide +kernel

private def box27788_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_15_gram19_run0 0 0 3 4 (147139727304532) true).map Grid.toRows)
private def box27788_15_gram19_right : Option (Grid 12) := box27788_15_gram19_rightRows.map Grid.ofRows
private theorem box27788_15_gram19_right_eq : splitChild? row27788Orientation.signs box27788_15_gram19_run0 0 0 3 4 (147139727304532) true = box27788_15_gram19_right := by decide +kernel

private def box27788_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram19_left.bind (run row27788Orientation.signs 19 0xb193b182b3727342b28142318240324084302130b394b1948274827391438043734240313240))).map Grid.toRows)
private def box27788_15_gram20_run0 : Option (Grid 12) := box27788_15_gram20_run0Rows.map Grid.ofRows
private theorem box27788_15_gram20_run0_eq : (box27788_15_gram19_left.bind (run row27788Orientation.signs 19 0xb193b182b3727342b28142318240324084302130b394b1948274827391438043734240313240)) = box27788_15_gram20_run0 := by decide +kernel

private theorem box27788_15_gram20_run : box27788_15_gram19_left.bind (run row27788Orientation.signs 19 0xb193b182b3727342b28142318240324084302130b394b1948274827391438043734240313240) = box27788_15_gram20_run0 :=
  box27788_15_gram20_run0_eq

def box27788_15_gram20 : Tree 12 := .close 19 0xb193b182b3727342b28142318240324084302130b394b1948274827391438043734240313240
private theorem box27788_15_gram20_checked : box27788_15_gram20.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box27788_15_gram20_run (by decide +kernel)

private def box27788_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram19_right.bind (run row27788Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27788_15_gram21_run0 : Option (Grid 12) := box27788_15_gram21_run0Rows.map Grid.ofRows
private theorem box27788_15_gram21_run0_eq : (box27788_15_gram19_right.bind (run row27788Orientation.signs 1 0x8043)) = box27788_15_gram21_run0 := by decide +kernel

private theorem box27788_15_gram21_run : box27788_15_gram19_right.bind (run row27788Orientation.signs 1 0x8043) = box27788_15_gram21_run0 :=
  box27788_15_gram21_run0_eq

def box27788_15_gram21 : Tree 12 := .close 1 0x8043
private theorem box27788_15_gram21_checked : box27788_15_gram21.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box27788_15_gram21_run (by decide +kernel)

def box27788_15_gram19 : Tree 12 := .split 2 0x40314381 3 4 (147139727304532) box27788_15_gram20 box27788_15_gram21
private theorem box27788_15_gram19_checked : box27788_15_gram19.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box27788_15_gram19_run box27788_15_gram19_left_eq box27788_15_gram19_right_eq box27788_15_gram20_checked box27788_15_gram21_checked

private def box27788_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_15_gram18_right.bind (run row27788Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27788_15_gram22_run0 : Option (Grid 12) := box27788_15_gram22_run0Rows.map Grid.ofRows
private theorem box27788_15_gram22_run0_eq : (box27788_15_gram18_right.bind (run row27788Orientation.signs 2 0xa487a784)) = box27788_15_gram22_run0 := by decide +kernel

private theorem box27788_15_gram22_run : box27788_15_gram18_right.bind (run row27788Orientation.signs 2 0xa487a784) = box27788_15_gram22_run0 :=
  box27788_15_gram22_run0_eq

def box27788_15_gram22 : Tree 12 := .close 2 0xa487a784
private theorem box27788_15_gram22_checked : box27788_15_gram22.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box27788_15_gram22_run (by decide +kernel)

def box27788_15_gram18 : Tree 12 := .split 1 0xb473 4 8 (-71399955355035) box27788_15_gram19 box27788_15_gram22
private theorem box27788_15_gram18_checked : box27788_15_gram18.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box27788_15_gram18_run box27788_15_gram18_left_eq box27788_15_gram18_right_eq box27788_15_gram19_checked box27788_15_gram22_checked

def box27788_15_gram8 : Tree 12 := .split 1 0xb487 3 4 (125114827408375) box27788_15_gram9 box27788_15_gram18
private theorem box27788_15_gram8_checked : box27788_15_gram8.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27788_15_gram8_run box27788_15_gram8_left_eq box27788_15_gram8_right_eq box27788_15_gram9_checked box27788_15_gram18_checked

def box27788_15_gram0 : Tree 12 := .split 4 0x3210439021303210 4 8 (-109046027133178) box27788_15_gram1 box27788_15_gram8
private theorem box27788_15_gram0_checked : box27788_15_gram0.checkToFrom row27788Orientation.signs (fun _ => false) box27788_15_start = true :=
  Tree.checkToFrom_split_eq box27788_15_gram0_run box27788_15_gram0_left_eq box27788_15_gram0_right_eq box27788_15_gram1_checked box27788_15_gram8_checked

def box27788_15 : CoherenceTree 12 := .box box27788_15_gram0

theorem box27788_15_checked : box27788_15.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27788Pattern) (s := row27788Orientation.signs) (cuts := row27788Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27788_15_gram0)
    box27788_15_start_eq box27788_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
