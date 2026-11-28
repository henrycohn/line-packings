module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29682 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29682_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29682Pattern row29682Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box29682_13_start : Option (Grid 12) := box29682_13_startRows.map Grid.ofRows
private theorem box29682_13_start_eq : (some (angleStart row29682Pattern row29682Cuts (209329421742506, 209698857649439))) = box29682_13_start := by decide +kernel

private def box29682_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_13_start.bind (run row29682Orientation.signs 6 0xa59695632130b7a9329795a3))).map Grid.toRows)
private def box29682_13_gram0_run0 : Option (Grid 12) := box29682_13_gram0_run0Rows.map Grid.ofRows
private theorem box29682_13_gram0_run0_eq : (box29682_13_start.bind (run row29682Orientation.signs 6 0xa59695632130b7a9329795a3)) = box29682_13_gram0_run0 := by decide +kernel

private theorem box29682_13_gram0_run : box29682_13_start.bind (run row29682Orientation.signs 6 0xa59695632130b7a9329795a3) = box29682_13_gram0_run0 :=
  box29682_13_gram0_run0_eq

private def box29682_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_13_gram0_run0 0 0 0 6 (104381289651095) false).map Grid.toRows)
private def box29682_13_gram0_left : Option (Grid 12) := box29682_13_gram0_leftRows.map Grid.ofRows
private theorem box29682_13_gram0_left_eq : splitChild? row29682Orientation.signs box29682_13_gram0_run0 0 0 0 6 (104381289651095) false = box29682_13_gram0_left := by decide +kernel

private def box29682_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_13_gram0_run0 0 0 0 6 (104381289651095) true).map Grid.toRows)
private def box29682_13_gram0_right : Option (Grid 12) := box29682_13_gram0_rightRows.map Grid.ofRows
private theorem box29682_13_gram0_right_eq : splitChild? row29682Orientation.signs box29682_13_gram0_run0 0 0 0 6 (104381289651095) true = box29682_13_gram0_right := by decide +kernel

private def box29682_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_13_gram0_left.bind (run row29682Orientation.signs 1 0xa063))).map Grid.toRows)
private def box29682_13_gram1_run0 : Option (Grid 12) := box29682_13_gram1_run0Rows.map Grid.ofRows
private theorem box29682_13_gram1_run0_eq : (box29682_13_gram0_left.bind (run row29682Orientation.signs 1 0xa063)) = box29682_13_gram1_run0 := by decide +kernel

private theorem box29682_13_gram1_run : box29682_13_gram0_left.bind (run row29682Orientation.signs 1 0xa063) = box29682_13_gram1_run0 :=
  box29682_13_gram1_run0_eq

private def box29682_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_13_gram1_run0 0 0 0 6 (69067586613993) false).map Grid.toRows)
private def box29682_13_gram1_left : Option (Grid 12) := box29682_13_gram1_leftRows.map Grid.ofRows
private theorem box29682_13_gram1_left_eq : splitChild? row29682Orientation.signs box29682_13_gram1_run0 0 0 0 6 (69067586613993) false = box29682_13_gram1_left := by decide +kernel

private def box29682_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_13_gram1_run0 0 0 0 6 (69067586613993) true).map Grid.toRows)
private def box29682_13_gram1_right : Option (Grid 12) := box29682_13_gram1_rightRows.map Grid.ofRows
private theorem box29682_13_gram1_right_eq : splitChild? row29682Orientation.signs box29682_13_gram1_run0 0 0 0 6 (69067586613993) true = box29682_13_gram1_right := by decide +kernel

private def box29682_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_13_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130))).map Grid.toRows)
private def box29682_13_gram2_run0 : Option (Grid 12) := box29682_13_gram2_run0Rows.map Grid.ofRows
private theorem box29682_13_gram2_run0_eq : (box29682_13_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130)) = box29682_13_gram2_run0 := by decide +kernel

private theorem box29682_13_gram2_run : box29682_13_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130) = box29682_13_gram2_run0 :=
  box29682_13_gram2_run0_eq

def box29682_13_gram2 : Tree 12 := .close 8 0x1082807280627062872176a021606130
private theorem box29682_13_gram2_checked : box29682_13_gram2.checkToFrom row29682Orientation.signs (fun _ => false) box29682_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box29682_13_gram2_run (by decide +kernel)

private def box29682_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_13_gram1_right.bind (run row29682Orientation.signs 32 0x83928092987254a0876050ba92a6a263b092321092a6a260a26397a0a470a2767362706276a0a19091302130321064a7a0939063a4702130321090a6a163a0635063216061307620))).map Grid.toRows)
private def box29682_13_gram3_run0 : Option (Grid 12) := box29682_13_gram3_run0Rows.map Grid.ofRows
private theorem box29682_13_gram3_run0_eq : (box29682_13_gram1_right.bind (run row29682Orientation.signs 32 0x83928092987254a0876050ba92a6a263b092321092a6a260a26397a0a470a2767362706276a0a19091302130321064a7a0939063a4702130321090a6a163a0635063216061307620)) = box29682_13_gram3_run0 := by decide +kernel

private def box29682_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_13_gram3_run0.bind (run row29682Orientation.signs 4 0x83928092987254a0))).map Grid.toRows)
private def box29682_13_gram3_run32 : Option (Grid 12) := box29682_13_gram3_run32Rows.map Grid.ofRows
private theorem box29682_13_gram3_run32_eq : (box29682_13_gram3_run0.bind (run row29682Orientation.signs 4 0x83928092987254a0)) = box29682_13_gram3_run32 := by decide +kernel

private theorem box29682_13_gram3_run : box29682_13_gram1_right.bind (run row29682Orientation.signs 36 0x83928092987254a0876050ba92a6a263b092321092a6a260a26397a0a470a2767362706276a0a19091302130321064a7a0939063a4702130321090a6a163a0635063216061307620) = box29682_13_gram3_run32 :=
  run_from_eq row29682Orientation.signs 32 4 0x83928092987254a0876050ba92a6a263b092321092a6a260a26397a0a470a2767362706276a0a19091302130321064a7a0939063a4702130321090a6a163a0635063216061307620 box29682_13_gram3_run0_eq (box29682_13_gram3_run32_eq)

private def box29682_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_13_gram3_run32 0 0 0 6 (86724438132544) false).map Grid.toRows)
private def box29682_13_gram3_left : Option (Grid 12) := box29682_13_gram3_leftRows.map Grid.ofRows
private theorem box29682_13_gram3_left_eq : splitChild? row29682Orientation.signs box29682_13_gram3_run32 0 0 0 6 (86724438132544) false = box29682_13_gram3_left := by decide +kernel

private def box29682_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_13_gram3_run32 0 0 0 6 (86724438132544) true).map Grid.toRows)
private def box29682_13_gram3_right : Option (Grid 12) := box29682_13_gram3_rightRows.map Grid.ofRows
private theorem box29682_13_gram3_right_eq : splitChild? row29682Orientation.signs box29682_13_gram3_run32 0 0 0 6 (86724438132544) true = box29682_13_gram3_right := by decide +kernel

private def box29682_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_13_gram3_left.bind (run row29682Orientation.signs 21 0x8074876476a387637382708286728372807273627062873283618061645176a064a08760326061307620))).map Grid.toRows)
private def box29682_13_gram4_run0 : Option (Grid 12) := box29682_13_gram4_run0Rows.map Grid.ofRows
private theorem box29682_13_gram4_run0_eq : (box29682_13_gram3_left.bind (run row29682Orientation.signs 21 0x8074876476a387637382708286728372807273627062873283618061645176a064a08760326061307620)) = box29682_13_gram4_run0 := by decide +kernel

private theorem box29682_13_gram4_run : box29682_13_gram3_left.bind (run row29682Orientation.signs 21 0x8074876476a387637382708286728372807273627062873283618061645176a064a08760326061307620) = box29682_13_gram4_run0 :=
  box29682_13_gram4_run0_eq

def box29682_13_gram4 : Tree 12 := .close 21 0x8074876476a387637382708286728372807273627062873283618061645176a064a08760326061307620
private theorem box29682_13_gram4_checked : box29682_13_gram4.checkToFrom row29682Orientation.signs (fun _ => false) box29682_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box29682_13_gram4_run (by decide +kernel)

private def box29682_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_13_gram3_right.bind (run row29682Orientation.signs 30 0xb297b784b283b792b392b7a097a0b4a0b2a8b0a883a692a6b2a5b0a5a863a2635263a06390635063a872a891869198618361a821a260326081606130))).map Grid.toRows)
private def box29682_13_gram5_run0 : Option (Grid 12) := box29682_13_gram5_run0Rows.map Grid.ofRows
private theorem box29682_13_gram5_run0_eq : (box29682_13_gram3_right.bind (run row29682Orientation.signs 30 0xb297b784b283b792b392b7a097a0b4a0b2a8b0a883a692a6b2a5b0a5a863a2635263a06390635063a872a891869198618361a821a260326081606130)) = box29682_13_gram5_run0 := by decide +kernel

private theorem box29682_13_gram5_run : box29682_13_gram3_right.bind (run row29682Orientation.signs 30 0xb297b784b283b792b392b7a097a0b4a0b2a8b0a883a692a6b2a5b0a5a863a2635263a06390635063a872a891869198618361a821a260326081606130) = box29682_13_gram5_run0 :=
  box29682_13_gram5_run0_eq

def box29682_13_gram5 : Tree 12 := .close 30 0xb297b784b283b792b392b7a097a0b4a0b2a8b0a883a692a6b2a5b0a5a863a2635263a06390635063a872a891869198618361a821a260326081606130
private theorem box29682_13_gram5_checked : box29682_13_gram5.checkToFrom row29682Orientation.signs (fun _ => false) box29682_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box29682_13_gram5_run (by decide +kernel)

def box29682_13_gram3 : Tree 12 := .split 36 0x83928092987254a0876050ba92a6a263b092321092a6a260a26397a0a470a2767362706276a0a19091302130321064a7a0939063a4702130321090a6a163a0635063216061307620 0 6 (86724438132544) box29682_13_gram4 box29682_13_gram5
private theorem box29682_13_gram3_checked : box29682_13_gram3.checkToFrom row29682Orientation.signs (fun _ => false) box29682_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box29682_13_gram3_run box29682_13_gram3_left_eq box29682_13_gram3_right_eq box29682_13_gram4_checked box29682_13_gram5_checked

def box29682_13_gram1 : Tree 12 := .split 1 0xa063 0 6 (69067586613993) box29682_13_gram2 box29682_13_gram3
private theorem box29682_13_gram1_checked : box29682_13_gram1.checkToFrom row29682Orientation.signs (fun _ => false) box29682_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box29682_13_gram1_run box29682_13_gram1_left_eq box29682_13_gram1_right_eq box29682_13_gram2_checked box29682_13_gram3_checked

private def box29682_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_13_gram0_right.bind (run row29682Orientation.signs 2 0xa1909063))).map Grid.toRows)
private def box29682_13_gram6_run0 : Option (Grid 12) := box29682_13_gram6_run0Rows.map Grid.ofRows
private theorem box29682_13_gram6_run0_eq : (box29682_13_gram0_right.bind (run row29682Orientation.signs 2 0xa1909063)) = box29682_13_gram6_run0 := by decide +kernel

private theorem box29682_13_gram6_run : box29682_13_gram0_right.bind (run row29682Orientation.signs 2 0xa1909063) = box29682_13_gram6_run0 :=
  box29682_13_gram6_run0_eq

private def box29682_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_13_gram6_run0 0 0 0 6 (133381472949098) false).map Grid.toRows)
private def box29682_13_gram6_left : Option (Grid 12) := box29682_13_gram6_leftRows.map Grid.ofRows
private theorem box29682_13_gram6_left_eq : splitChild? row29682Orientation.signs box29682_13_gram6_run0 0 0 0 6 (133381472949098) false = box29682_13_gram6_left := by decide +kernel

private def box29682_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_13_gram6_run0 0 0 0 6 (133381472949098) true).map Grid.toRows)
private def box29682_13_gram6_right : Option (Grid 12) := box29682_13_gram6_rightRows.map Grid.ofRows
private theorem box29682_13_gram6_right_eq : splitChild? row29682Orientation.signs box29682_13_gram6_run0 0 0 0 6 (133381472949098) true = box29682_13_gram6_right := by decide +kernel

private theorem box29682_13_gram7_run : box29682_13_gram6_left.bind (run row29682Orientation.signs 0 0x0) = box29682_13_gram6_left :=
  run_from_zero row29682Orientation.signs 0 box29682_13_gram6_left

private def box29682_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_13_gram6_left 0 0 0 6 (118881381300096) false).map Grid.toRows)
private def box29682_13_gram7_left : Option (Grid 12) := box29682_13_gram7_leftRows.map Grid.ofRows
private theorem box29682_13_gram7_left_eq : splitChild? row29682Orientation.signs box29682_13_gram6_left 0 0 0 6 (118881381300096) false = box29682_13_gram7_left := by decide +kernel

private def box29682_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_13_gram6_left 0 0 0 6 (118881381300096) true).map Grid.toRows)
private def box29682_13_gram7_right : Option (Grid 12) := box29682_13_gram7_rightRows.map Grid.ofRows
private theorem box29682_13_gram7_right_eq : splitChild? row29682Orientation.signs box29682_13_gram6_left 0 0 0 6 (118881381300096) true = box29682_13_gram7_right := by decide +kernel

private def box29682_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_13_gram7_left.bind (run row29682Orientation.signs 7 0x7192a031a19091a3a16321606130))).map Grid.toRows)
private def box29682_13_gram8_run0 : Option (Grid 12) := box29682_13_gram8_run0Rows.map Grid.ofRows
private theorem box29682_13_gram8_run0_eq : (box29682_13_gram7_left.bind (run row29682Orientation.signs 7 0x7192a031a19091a3a16321606130)) = box29682_13_gram8_run0 := by decide +kernel

private theorem box29682_13_gram8_run : box29682_13_gram7_left.bind (run row29682Orientation.signs 7 0x7192a031a19091a3a16321606130) = box29682_13_gram8_run0 :=
  box29682_13_gram8_run0_eq

private def box29682_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_13_gram8_run0 0 0 0 6 (111631335475595) false).map Grid.toRows)
private def box29682_13_gram8_left : Option (Grid 12) := box29682_13_gram8_leftRows.map Grid.ofRows
private theorem box29682_13_gram8_left_eq : splitChild? row29682Orientation.signs box29682_13_gram8_run0 0 0 0 6 (111631335475595) false = box29682_13_gram8_left := by decide +kernel

private def box29682_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_13_gram8_run0 0 0 0 6 (111631335475595) true).map Grid.toRows)
private def box29682_13_gram8_right : Option (Grid 12) := box29682_13_gram8_rightRows.map Grid.ofRows
private theorem box29682_13_gram8_right_eq : splitChild? row29682Orientation.signs box29682_13_gram8_run0 0 0 0 6 (111631335475595) true = box29682_13_gram8_right := by decide +kernel

private def box29682_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_13_gram8_left.bind (run row29682Orientation.signs 14 0xb097b78497a0b4a0a470b0a5b065a063906390615061872121606130))).map Grid.toRows)
private def box29682_13_gram9_run0 : Option (Grid 12) := box29682_13_gram9_run0Rows.map Grid.ofRows
private theorem box29682_13_gram9_run0_eq : (box29682_13_gram8_left.bind (run row29682Orientation.signs 14 0xb097b78497a0b4a0a470b0a5b065a063906390615061872121606130)) = box29682_13_gram9_run0 := by decide +kernel

private theorem box29682_13_gram9_run : box29682_13_gram8_left.bind (run row29682Orientation.signs 14 0xb097b78497a0b4a0a470b0a5b065a063906390615061872121606130) = box29682_13_gram9_run0 :=
  box29682_13_gram9_run0_eq

def box29682_13_gram9 : Tree 12 := .close 14 0xb097b78497a0b4a0a470b0a5b065a063906390615061872121606130
private theorem box29682_13_gram9_checked : box29682_13_gram9.checkToFrom row29682Orientation.signs (fun _ => false) box29682_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box29682_13_gram9_run (by decide +kernel)

private def box29682_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_13_gram8_right.bind (run row29682Orientation.signs 32 0xb1977194b784b174b19271928742b7a097a0b4a094a0ba90a47094b842a7b09792a690a6b0a5b784a263a06398728791a031b4a0b790a470326092a6b0a5b065817491a3a263a1639063506371927062a291986132615061872176a021606130))).map Grid.toRows)
private def box29682_13_gram10_run0 : Option (Grid 12) := box29682_13_gram10_run0Rows.map Grid.ofRows
private theorem box29682_13_gram10_run0_eq : (box29682_13_gram8_right.bind (run row29682Orientation.signs 32 0xb1977194b784b174b19271928742b7a097a0b4a094a0ba90a47094b842a7b09792a690a6b0a5b784a263a06398728791a031b4a0b790a470326092a6b0a5b065817491a3a263a1639063506371927062a291986132615061872176a021606130)) = box29682_13_gram10_run0 := by decide +kernel

private def box29682_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_13_gram10_run0.bind (run row29682Orientation.signs 16 0xb1977194b784b174b19271928742b7a097a0b4a094a0ba90a47094b842a7b097))).map Grid.toRows)
private def box29682_13_gram10_run32 : Option (Grid 12) := box29682_13_gram10_run32Rows.map Grid.ofRows
private theorem box29682_13_gram10_run32_eq : (box29682_13_gram10_run0.bind (run row29682Orientation.signs 16 0xb1977194b784b174b19271928742b7a097a0b4a094a0ba90a47094b842a7b097)) = box29682_13_gram10_run32 := by decide +kernel

private theorem box29682_13_gram10_run : box29682_13_gram8_right.bind (run row29682Orientation.signs 48 0xb1977194b784b174b19271928742b7a097a0b4a094a0ba90a47094b842a7b09792a690a6b0a5b784a263a06398728791a031b4a0b790a470326092a6b0a5b065817491a3a263a1639063506371927062a291986132615061872176a021606130) = box29682_13_gram10_run32 :=
  run_from_eq row29682Orientation.signs 32 16 0xb1977194b784b174b19271928742b7a097a0b4a094a0ba90a47094b842a7b09792a690a6b0a5b784a263a06398728791a031b4a0b790a470326092a6b0a5b065817491a3a263a1639063506371927062a291986132615061872176a021606130 box29682_13_gram10_run0_eq (box29682_13_gram10_run32_eq)

def box29682_13_gram10 : Tree 12 := .close 48 0xb1977194b784b174b19271928742b7a097a0b4a094a0ba90a47094b842a7b09792a690a6b0a5b784a263a06398728791a031b4a0b790a470326092a6b0a5b065817491a3a263a1639063506371927062a291986132615061872176a021606130
private theorem box29682_13_gram10_checked : box29682_13_gram10.checkToFrom row29682Orientation.signs (fun _ => false) box29682_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box29682_13_gram10_run (by decide +kernel)

def box29682_13_gram8 : Tree 12 := .split 7 0x7192a031a19091a3a16321606130 0 6 (111631335475595) box29682_13_gram9 box29682_13_gram10
private theorem box29682_13_gram8_checked : box29682_13_gram8.checkToFrom row29682Orientation.signs (fun _ => false) box29682_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box29682_13_gram8_run box29682_13_gram8_left_eq box29682_13_gram8_right_eq box29682_13_gram9_checked box29682_13_gram10_checked

private def box29682_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_13_gram7_right.bind (run row29682Orientation.signs 27 0x92b8b297b784b4a0b097b78498728791b7a097a0b4a0a4708174b092a03187217190b065a1639163906350637062982176a021606130))).map Grid.toRows)
private def box29682_13_gram11_run0 : Option (Grid 12) := box29682_13_gram11_run0Rows.map Grid.ofRows
private theorem box29682_13_gram11_run0_eq : (box29682_13_gram7_right.bind (run row29682Orientation.signs 27 0x92b8b297b784b4a0b097b78498728791b7a097a0b4a0a4708174b092a03187217190b065a1639163906350637062982176a021606130)) = box29682_13_gram11_run0 := by decide +kernel

private theorem box29682_13_gram11_run : box29682_13_gram7_right.bind (run row29682Orientation.signs 27 0x92b8b297b784b4a0b097b78498728791b7a097a0b4a0a4708174b092a03187217190b065a1639163906350637062982176a021606130) = box29682_13_gram11_run0 :=
  box29682_13_gram11_run0_eq

def box29682_13_gram11 : Tree 12 := .close 27 0x92b8b297b784b4a0b097b78498728791b7a097a0b4a0a4708174b092a03187217190b065a1639163906350637062982176a021606130
private theorem box29682_13_gram11_checked : box29682_13_gram11.checkToFrom row29682Orientation.signs (fun _ => false) box29682_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box29682_13_gram11_run (by decide +kernel)

def box29682_13_gram7 : Tree 12 := .split 0 0x0 0 6 (118881381300096) box29682_13_gram8 box29682_13_gram11
private theorem box29682_13_gram7_checked : box29682_13_gram7.checkToFrom row29682Orientation.signs (fun _ => false) box29682_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box29682_13_gram7_run box29682_13_gram7_left_eq box29682_13_gram7_right_eq box29682_13_gram8_checked box29682_13_gram11_checked

private def box29682_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_13_gram6_right.bind (run row29682Orientation.signs 1 0x6130))).map Grid.toRows)
private def box29682_13_gram12_run0 : Option (Grid 12) := box29682_13_gram12_run0Rows.map Grid.ofRows
private theorem box29682_13_gram12_run0_eq : (box29682_13_gram6_right.bind (run row29682Orientation.signs 1 0x6130)) = box29682_13_gram12_run0 := by decide +kernel

private theorem box29682_13_gram12_run : box29682_13_gram6_right.bind (run row29682Orientation.signs 1 0x6130) = box29682_13_gram12_run0 :=
  box29682_13_gram12_run0_eq

def box29682_13_gram12 : Tree 12 := .close 1 0x6130
private theorem box29682_13_gram12_checked : box29682_13_gram12.checkToFrom row29682Orientation.signs (fun _ => false) box29682_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box29682_13_gram12_run (by decide +kernel)

def box29682_13_gram6 : Tree 12 := .split 2 0xa1909063 0 6 (133381472949098) box29682_13_gram7 box29682_13_gram12
private theorem box29682_13_gram6_checked : box29682_13_gram6.checkToFrom row29682Orientation.signs (fun _ => false) box29682_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box29682_13_gram6_run box29682_13_gram6_left_eq box29682_13_gram6_right_eq box29682_13_gram7_checked box29682_13_gram12_checked

def box29682_13_gram0 : Tree 12 := .split 6 0xa59695632130b7a9329795a3 0 6 (104381289651095) box29682_13_gram1 box29682_13_gram6
private theorem box29682_13_gram0_checked : box29682_13_gram0.checkToFrom row29682Orientation.signs (fun _ => false) box29682_13_start = true :=
  Tree.checkToFrom_split_eq box29682_13_gram0_run box29682_13_gram0_left_eq box29682_13_gram0_right_eq box29682_13_gram1_checked box29682_13_gram6_checked

def box29682_13 : CoherenceTree 12 := .box box29682_13_gram0

theorem box29682_13_checked : box29682_13.withAngles row29682Pattern row29682Orientation.signs row29682Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29682Pattern) (s := row29682Orientation.signs) (cuts := row29682Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box29682_13_gram0)
    box29682_13_start_eq box29682_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
