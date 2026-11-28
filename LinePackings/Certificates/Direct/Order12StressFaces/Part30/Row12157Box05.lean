module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12157_5_start : Option (Grid 12) := box12157_5_startRows.map Grid.ofRows
private theorem box12157_5_start_eq : (some (angleStart row12157Pattern row12157Cuts (205635062673177, 206004498580110))) = box12157_5_start := by decide +kernel

private def box12157_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_5_start.bind (run row12157Orientation.signs 20 0x7296957650622130321064b9b6a9a9b697b621303210b6a9a9b6b6a9b2964285a964403121303210))).map Grid.toRows)
private def box12157_5_gram0_run0 : Option (Grid 12) := box12157_5_gram0_run0Rows.map Grid.ofRows
private theorem box12157_5_gram0_run0_eq : (box12157_5_start.bind (run row12157Orientation.signs 20 0x7296957650622130321064b9b6a9a9b697b621303210b6a9a9b6b6a9b2964285a964403121303210)) = box12157_5_gram0_run0 := by decide +kernel

private theorem box12157_5_gram0_run : box12157_5_start.bind (run row12157Orientation.signs 20 0x7296957650622130321064b9b6a9a9b697b621303210b6a9a9b6b6a9b2964285a964403121303210) = box12157_5_gram0_run0 :=
  box12157_5_gram0_run0_eq

private def box12157_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_5_gram0_run0 0 0 5 11 (-122472681448770) false).map Grid.toRows)
private def box12157_5_gram0_left : Option (Grid 12) := box12157_5_gram0_leftRows.map Grid.ofRows
private theorem box12157_5_gram0_left_eq : splitChild? row12157Orientation.signs box12157_5_gram0_run0 0 0 5 11 (-122472681448770) false = box12157_5_gram0_left := by decide +kernel

private def box12157_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_5_gram0_run0 0 0 5 11 (-122472681448770) true).map Grid.toRows)
private def box12157_5_gram0_right : Option (Grid 12) := box12157_5_gram0_rightRows.map Grid.ofRows
private theorem box12157_5_gram0_right_eq : splitChild? row12157Orientation.signs box12157_5_gram0_run0 0 0 5 11 (-122472681448770) true = box12157_5_gram0_right := by decide +kernel

private def box12157_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_5_gram0_left.bind (run row12157Orientation.signs 1 0xb375))).map Grid.toRows)
private def box12157_5_gram1_run0 : Option (Grid 12) := box12157_5_gram1_run0Rows.map Grid.ofRows
private theorem box12157_5_gram1_run0_eq : (box12157_5_gram0_left.bind (run row12157Orientation.signs 1 0xb375)) = box12157_5_gram1_run0 := by decide +kernel

private theorem box12157_5_gram1_run : box12157_5_gram0_left.bind (run row12157Orientation.signs 1 0xb375) = box12157_5_gram1_run0 :=
  box12157_5_gram1_run0_eq

private def box12157_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_5_gram1_run0 0 0 6 11 (62301855098221) false).map Grid.toRows)
private def box12157_5_gram1_left : Option (Grid 12) := box12157_5_gram1_leftRows.map Grid.ofRows
private theorem box12157_5_gram1_left_eq : splitChild? row12157Orientation.signs box12157_5_gram1_run0 0 0 6 11 (62301855098221) false = box12157_5_gram1_left := by decide +kernel

private def box12157_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_5_gram1_run0 0 0 6 11 (62301855098221) true).map Grid.toRows)
private def box12157_5_gram1_right : Option (Grid 12) := box12157_5_gram1_rightRows.map Grid.ofRows
private theorem box12157_5_gram1_right_eq : splitChild? row12157Orientation.signs box12157_5_gram1_run0 0 0 6 11 (62301855098221) true = box12157_5_gram1_right := by decide +kernel

private theorem box12157_5_gram2_run : box12157_5_gram1_left.bind (run row12157Orientation.signs 0 0x0) = box12157_5_gram1_left :=
  run_from_zero row12157Orientation.signs 0 box12157_5_gram1_left

private def box12157_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_5_gram1_left 0 0 5 11 (-164238590014440) false).map Grid.toRows)
private def box12157_5_gram2_left : Option (Grid 12) := box12157_5_gram2_leftRows.map Grid.ofRows
private theorem box12157_5_gram2_left_eq : splitChild? row12157Orientation.signs box12157_5_gram1_left 0 0 5 11 (-164238590014440) false = box12157_5_gram2_left := by decide +kernel

private def box12157_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_5_gram1_left 0 0 5 11 (-164238590014440) true).map Grid.toRows)
private def box12157_5_gram2_right : Option (Grid 12) := box12157_5_gram2_rightRows.map Grid.ofRows
private theorem box12157_5_gram2_right_eq : splitChild? row12157Orientation.signs box12157_5_gram1_left 0 0 5 11 (-164238590014440) true = box12157_5_gram2_right := by decide +kernel

private def box12157_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_5_gram2_left.bind (run row12157Orientation.signs 25 0x218381b2b192b132213032b8b293b1838173b392938293626352321087a52130321032b8b2a5a285213032b8a8b5b375b265))).map Grid.toRows)
private def box12157_5_gram3_run0 : Option (Grid 12) := box12157_5_gram3_run0Rows.map Grid.ofRows
private theorem box12157_5_gram3_run0_eq : (box12157_5_gram2_left.bind (run row12157Orientation.signs 25 0x218381b2b192b132213032b8b293b1838173b392938293626352321087a52130321032b8b2a5a285213032b8a8b5b375b265)) = box12157_5_gram3_run0 := by decide +kernel

private theorem box12157_5_gram3_run : box12157_5_gram2_left.bind (run row12157Orientation.signs 25 0x218381b2b192b132213032b8b293b1838173b392938293626352321087a52130321032b8b2a5a285213032b8a8b5b375b265) = box12157_5_gram3_run0 :=
  box12157_5_gram3_run0_eq

def box12157_5_gram3 : Tree 12 := .close 25 0x218381b2b192b132213032b8b293b1838173b392938293626352321087a52130321032b8b2a5a285213032b8a8b5b375b265
private theorem box12157_5_gram3_checked : box12157_5_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box12157_5_gram3_run (by decide +kernel)

private def box12157_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_5_gram2_right.bind (run row12157Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box12157_5_gram4_run0 : Option (Grid 12) := box12157_5_gram4_run0Rows.map Grid.ofRows
private theorem box12157_5_gram4_run0_eq : (box12157_5_gram2_right.bind (run row12157Orientation.signs 1 0x53b8)) = box12157_5_gram4_run0 := by decide +kernel

private theorem box12157_5_gram4_run : box12157_5_gram2_right.bind (run row12157Orientation.signs 1 0x53b8) = box12157_5_gram4_run0 :=
  box12157_5_gram4_run0_eq

private def box12157_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_5_gram4_run0 0 0 6 11 (40642704667953) false).map Grid.toRows)
private def box12157_5_gram4_left : Option (Grid 12) := box12157_5_gram4_leftRows.map Grid.ofRows
private theorem box12157_5_gram4_left_eq : splitChild? row12157Orientation.signs box12157_5_gram4_run0 0 0 6 11 (40642704667953) false = box12157_5_gram4_left := by decide +kernel

private def box12157_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_5_gram4_run0 0 0 6 11 (40642704667953) true).map Grid.toRows)
private def box12157_5_gram4_right : Option (Grid 12) := box12157_5_gram4_rightRows.map Grid.ofRows
private theorem box12157_5_gram4_right_eq : splitChild? row12157Orientation.signs box12157_5_gram4_run0 0 0 6 11 (40642704667953) true = box12157_5_gram4_right := by decide +kernel

private def box12157_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_5_gram4_left.bind (run row12157Orientation.signs 5 0x95baa7b9b4a964a9a9b6))).map Grid.toRows)
private def box12157_5_gram5_run0 : Option (Grid 12) := box12157_5_gram5_run0Rows.map Grid.ofRows
private theorem box12157_5_gram5_run0_eq : (box12157_5_gram4_left.bind (run row12157Orientation.signs 5 0x95baa7b9b4a964a9a9b6)) = box12157_5_gram5_run0 := by decide +kernel

private theorem box12157_5_gram5_run : box12157_5_gram4_left.bind (run row12157Orientation.signs 5 0x95baa7b9b4a964a9a9b6) = box12157_5_gram5_run0 :=
  box12157_5_gram5_run0_eq

private def box12157_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_5_gram5_run0 0 0 5 11 (-143355635731605) false).map Grid.toRows)
private def box12157_5_gram5_left : Option (Grid 12) := box12157_5_gram5_leftRows.map Grid.ofRows
private theorem box12157_5_gram5_left_eq : splitChild? row12157Orientation.signs box12157_5_gram5_run0 0 0 5 11 (-143355635731605) false = box12157_5_gram5_left := by decide +kernel

private def box12157_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_5_gram5_run0 0 0 5 11 (-143355635731605) true).map Grid.toRows)
private def box12157_5_gram5_right : Option (Grid 12) := box12157_5_gram5_rightRows.map Grid.ofRows
private theorem box12157_5_gram5_right_eq : splitChild? row12157Orientation.signs box12157_5_gram5_run0 0 0 5 11 (-143355635731605) true = box12157_5_gram5_right := by decide +kernel

private def box12157_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_5_gram5_left.bind (run row12157Orientation.signs 32 0x904140319130431090b640b6b0a6a0869365b0839083b073706386536082b362635291326380863032109365708391b2608290626352a05260522130321087a586a5b2a5a285b1835083b173213053b832b8a8b586b5b375b265))).map Grid.toRows)
private def box12157_5_gram6_run0 : Option (Grid 12) := box12157_5_gram6_run0Rows.map Grid.ofRows
private theorem box12157_5_gram6_run0_eq : (box12157_5_gram5_left.bind (run row12157Orientation.signs 32 0x904140319130431090b640b6b0a6a0869365b0839083b073706386536082b362635291326380863032109365708391b2608290626352a05260522130321087a586a5b2a5a285b1835083b173213053b832b8a8b586b5b375b265)) = box12157_5_gram6_run0 := by decide +kernel

private def box12157_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_5_gram6_run0.bind (run row12157Orientation.signs 13 0x904140319130431090b640b6b0a6a0869365b0839083b0737063))).map Grid.toRows)
private def box12157_5_gram6_run32 : Option (Grid 12) := box12157_5_gram6_run32Rows.map Grid.ofRows
private theorem box12157_5_gram6_run32_eq : (box12157_5_gram6_run0.bind (run row12157Orientation.signs 13 0x904140319130431090b640b6b0a6a0869365b0839083b0737063)) = box12157_5_gram6_run32 := by decide +kernel

private theorem box12157_5_gram6_run : box12157_5_gram5_left.bind (run row12157Orientation.signs 45 0x904140319130431090b640b6b0a6a0869365b0839083b073706386536082b362635291326380863032109365708391b2608290626352a05260522130321087a586a5b2a5a285b1835083b173213053b832b8a8b586b5b375b265) = box12157_5_gram6_run32 :=
  run_from_eq row12157Orientation.signs 32 13 0x904140319130431090b640b6b0a6a0869365b0839083b073706386536082b362635291326380863032109365708391b2608290626352a05260522130321087a586a5b2a5a285b1835083b173213053b832b8a8b586b5b375b265 box12157_5_gram6_run0_eq (box12157_5_gram6_run32_eq)

def box12157_5_gram6 : Tree 12 := .close 45 0x904140319130431090b640b6b0a6a0869365b0839083b073706386536082b362635291326380863032109365708391b2608290626352a05260522130321087a586a5b2a5a285b1835083b173213053b832b8a8b586b5b375b265
private theorem box12157_5_gram6_checked : box12157_5_gram6.checkToFrom row12157Orientation.signs (fun _ => false) box12157_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box12157_5_gram6_run (by decide +kernel)

private def box12157_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_5_gram5_right.bind (run row12157Orientation.signs 19 0x62536392935263523241213053b83298b38787b692b642b686b593b5b26586ba95b6a8b5b295))).map Grid.toRows)
private def box12157_5_gram7_run0 : Option (Grid 12) := box12157_5_gram7_run0Rows.map Grid.ofRows
private theorem box12157_5_gram7_run0_eq : (box12157_5_gram5_right.bind (run row12157Orientation.signs 19 0x62536392935263523241213053b83298b38787b692b642b686b593b5b26586ba95b6a8b5b295)) = box12157_5_gram7_run0 := by decide +kernel

private theorem box12157_5_gram7_run : box12157_5_gram5_right.bind (run row12157Orientation.signs 19 0x62536392935263523241213053b83298b38787b692b642b686b593b5b26586ba95b6a8b5b295) = box12157_5_gram7_run0 :=
  box12157_5_gram7_run0_eq

def box12157_5_gram7 : Tree 12 := .close 19 0x62536392935263523241213053b83298b38787b692b642b686b593b5b26586ba95b6a8b5b295
private theorem box12157_5_gram7_checked : box12157_5_gram7.checkToFrom row12157Orientation.signs (fun _ => false) box12157_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box12157_5_gram7_run (by decide +kernel)

def box12157_5_gram5 : Tree 12 := .split 5 0x95baa7b9b4a964a9a9b6 5 11 (-143355635731605) box12157_5_gram6 box12157_5_gram7
private theorem box12157_5_gram5_checked : box12157_5_gram5.checkToFrom row12157Orientation.signs (fun _ => false) box12157_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box12157_5_gram5_run box12157_5_gram5_left_eq box12157_5_gram5_right_eq box12157_5_gram6_checked box12157_5_gram7_checked

private def box12157_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_5_gram4_right.bind (run row12157Orientation.signs 15 0x321032b8219772b6b293b39293829362635221303210219797b6b296b276))).map Grid.toRows)
private def box12157_5_gram8_run0 : Option (Grid 12) := box12157_5_gram8_run0Rows.map Grid.ofRows
private theorem box12157_5_gram8_run0_eq : (box12157_5_gram4_right.bind (run row12157Orientation.signs 15 0x321032b8219772b6b293b39293829362635221303210219797b6b296b276)) = box12157_5_gram8_run0 := by decide +kernel

private theorem box12157_5_gram8_run : box12157_5_gram4_right.bind (run row12157Orientation.signs 15 0x321032b8219772b6b293b39293829362635221303210219797b6b296b276) = box12157_5_gram8_run0 :=
  box12157_5_gram8_run0_eq

def box12157_5_gram8 : Tree 12 := .close 15 0x321032b8219772b6b293b39293829362635221303210219797b6b296b276
private theorem box12157_5_gram8_checked : box12157_5_gram8.checkToFrom row12157Orientation.signs (fun _ => false) box12157_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box12157_5_gram8_run (by decide +kernel)

def box12157_5_gram4 : Tree 12 := .split 1 0x53b8 6 11 (40642704667953) box12157_5_gram5 box12157_5_gram8
private theorem box12157_5_gram4_checked : box12157_5_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box12157_5_gram4_run box12157_5_gram4_left_eq box12157_5_gram4_right_eq box12157_5_gram5_checked box12157_5_gram8_checked

def box12157_5_gram2 : Tree 12 := .split 0 0x0 5 11 (-164238590014440) box12157_5_gram3 box12157_5_gram4
private theorem box12157_5_gram2_checked : box12157_5_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12157_5_gram2_run box12157_5_gram2_left_eq box12157_5_gram2_right_eq box12157_5_gram3_checked box12157_5_gram4_checked

private def box12157_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_5_gram1_right.bind (run row12157Orientation.signs 13 0xb983b97393b2b3929382936263523210219797b6b9a6b296b276))).map Grid.toRows)
private def box12157_5_gram9_run0 : Option (Grid 12) := box12157_5_gram9_run0Rows.map Grid.ofRows
private theorem box12157_5_gram9_run0_eq : (box12157_5_gram1_right.bind (run row12157Orientation.signs 13 0xb983b97393b2b3929382936263523210219797b6b9a6b296b276)) = box12157_5_gram9_run0 := by decide +kernel

private theorem box12157_5_gram9_run : box12157_5_gram1_right.bind (run row12157Orientation.signs 13 0xb983b97393b2b3929382936263523210219797b6b9a6b296b276) = box12157_5_gram9_run0 :=
  box12157_5_gram9_run0_eq

def box12157_5_gram9 : Tree 12 := .close 13 0xb983b97393b2b3929382936263523210219797b6b9a6b296b276
private theorem box12157_5_gram9_checked : box12157_5_gram9.checkToFrom row12157Orientation.signs (fun _ => false) box12157_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box12157_5_gram9_run (by decide +kernel)

def box12157_5_gram1 : Tree 12 := .split 1 0xb375 6 11 (62301855098221) box12157_5_gram2 box12157_5_gram9
private theorem box12157_5_gram1_checked : box12157_5_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_5_gram1_run box12157_5_gram1_left_eq box12157_5_gram1_right_eq box12157_5_gram2_checked box12157_5_gram9_checked

private def box12157_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_5_gram0_right.bind (run row12157Orientation.signs 17 0x938293626352932121303210917221303210329893b5213095bab5a995b8329893b5))).map Grid.toRows)
private def box12157_5_gram10_run0 : Option (Grid 12) := box12157_5_gram10_run0Rows.map Grid.ofRows
private theorem box12157_5_gram10_run0_eq : (box12157_5_gram0_right.bind (run row12157Orientation.signs 17 0x938293626352932121303210917221303210329893b5213095bab5a995b8329893b5)) = box12157_5_gram10_run0 := by decide +kernel

private theorem box12157_5_gram10_run : box12157_5_gram0_right.bind (run row12157Orientation.signs 17 0x938293626352932121303210917221303210329893b5213095bab5a995b8329893b5) = box12157_5_gram10_run0 :=
  box12157_5_gram10_run0_eq

def box12157_5_gram10 : Tree 12 := .close 17 0x938293626352932121303210917221303210329893b5213095bab5a995b8329893b5
private theorem box12157_5_gram10_checked : box12157_5_gram10.checkToFrom row12157Orientation.signs (fun _ => false) box12157_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_5_gram10_run (by decide +kernel)

def box12157_5_gram0 : Tree 12 := .split 20 0x7296957650622130321064b9b6a9a9b697b621303210b6a9a9b6b6a9b2964285a964403121303210 5 11 (-122472681448770) box12157_5_gram1 box12157_5_gram10
private theorem box12157_5_gram0_checked : box12157_5_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_5_start = true :=
  Tree.checkToFrom_split_eq box12157_5_gram0_run box12157_5_gram0_left_eq box12157_5_gram0_right_eq box12157_5_gram1_checked box12157_5_gram10_checked

def box12157_5 : CoherenceTree 12 := .box box12157_5_gram0

theorem box12157_5_checked : box12157_5.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12157_5_gram0)
    box12157_5_start_eq box12157_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
