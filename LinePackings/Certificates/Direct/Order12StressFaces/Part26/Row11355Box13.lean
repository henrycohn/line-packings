module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11355 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11355_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11355Pattern row11355Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11355_13_start : Option (Grid 12) := box11355_13_startRows.map Grid.ofRows
private theorem box11355_13_start_eq : (some (angleStart row11355Pattern row11355Cuts (208590549928640, 208959985835573))) = box11355_13_start := by decide +kernel

private def box11355_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_start.bind (run row11355Orientation.signs 3 0xb361a3b763b4))).map Grid.toRows)
private def box11355_13_gram0_run0 : Option (Grid 12) := box11355_13_gram0_run0Rows.map Grid.ofRows
private theorem box11355_13_gram0_run0_eq : (box11355_13_start.bind (run row11355Orientation.signs 3 0xb361a3b763b4)) = box11355_13_gram0_run0 := by decide +kernel

private theorem box11355_13_gram0_run : box11355_13_start.bind (run row11355Orientation.signs 3 0xb361a3b763b4) = box11355_13_gram0_run0 :=
  box11355_13_gram0_run0_eq

private def box11355_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram0_run0 0 0 3 4 (105097415515507) false).map Grid.toRows)
private def box11355_13_gram0_left : Option (Grid 12) := box11355_13_gram0_leftRows.map Grid.ofRows
private theorem box11355_13_gram0_left_eq : splitChild? row11355Orientation.signs box11355_13_gram0_run0 0 0 3 4 (105097415515507) false = box11355_13_gram0_left := by decide +kernel

private def box11355_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram0_run0 0 0 3 4 (105097415515507) true).map Grid.toRows)
private def box11355_13_gram0_right : Option (Grid 12) := box11355_13_gram0_rightRows.map Grid.ofRows
private theorem box11355_13_gram0_right_eq : splitChild? row11355Orientation.signs box11355_13_gram0_run0 0 0 3 4 (105097415515507) true = box11355_13_gram0_right := by decide +kernel

private def box11355_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram0_left.bind (run row11355Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11355_13_gram1_run0 : Option (Grid 12) := box11355_13_gram1_run0Rows.map Grid.ofRows
private theorem box11355_13_gram1_run0_eq : (box11355_13_gram0_left.bind (run row11355Orientation.signs 1 0x3210)) = box11355_13_gram1_run0 := by decide +kernel

private theorem box11355_13_gram1_run : box11355_13_gram0_left.bind (run row11355Orientation.signs 1 0x3210) = box11355_13_gram1_run0 :=
  box11355_13_gram1_run0_eq

private def box11355_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram1_run0 0 0 3 10 (-103633769243180) false).map Grid.toRows)
private def box11355_13_gram1_left : Option (Grid 12) := box11355_13_gram1_leftRows.map Grid.ofRows
private theorem box11355_13_gram1_left_eq : splitChild? row11355Orientation.signs box11355_13_gram1_run0 0 0 3 10 (-103633769243180) false = box11355_13_gram1_left := by decide +kernel

private def box11355_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram1_run0 0 0 3 10 (-103633769243180) true).map Grid.toRows)
private def box11355_13_gram1_right : Option (Grid 12) := box11355_13_gram1_rightRows.map Grid.ofRows
private theorem box11355_13_gram1_right_eq : splitChild? row11355Orientation.signs box11355_13_gram1_run0 0 0 3 10 (-103633769243180) true = box11355_13_gram1_right := by decide +kernel

private def box11355_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram1_left.bind (run row11355Orientation.signs 3 0x87b3b3a763a7))).map Grid.toRows)
private def box11355_13_gram2_run0 : Option (Grid 12) := box11355_13_gram2_run0Rows.map Grid.ofRows
private theorem box11355_13_gram2_run0_eq : (box11355_13_gram1_left.bind (run row11355Orientation.signs 3 0x87b3b3a763a7)) = box11355_13_gram2_run0 := by decide +kernel

private theorem box11355_13_gram2_run : box11355_13_gram1_left.bind (run row11355Orientation.signs 3 0x87b3b3a763a7) = box11355_13_gram2_run0 :=
  box11355_13_gram2_run0_eq

private def box11355_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram2_run0 0 0 3 4 (66389853808917) false).map Grid.toRows)
private def box11355_13_gram2_left : Option (Grid 12) := box11355_13_gram2_leftRows.map Grid.ofRows
private theorem box11355_13_gram2_left_eq : splitChild? row11355Orientation.signs box11355_13_gram2_run0 0 0 3 4 (66389853808917) false = box11355_13_gram2_left := by decide +kernel

private def box11355_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram2_run0 0 0 3 4 (66389853808917) true).map Grid.toRows)
private def box11355_13_gram2_right : Option (Grid 12) := box11355_13_gram2_rightRows.map Grid.ofRows
private theorem box11355_13_gram2_right_eq : splitChild? row11355Orientation.signs box11355_13_gram2_run0 0 0 3 4 (66389853808917) true = box11355_13_gram2_right := by decide +kernel

private def box11355_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram2_left.bind (run row11355Orientation.signs 1 0x6341))).map Grid.toRows)
private def box11355_13_gram3_run0 : Option (Grid 12) := box11355_13_gram3_run0Rows.map Grid.ofRows
private theorem box11355_13_gram3_run0_eq : (box11355_13_gram2_left.bind (run row11355Orientation.signs 1 0x6341)) = box11355_13_gram3_run0 := by decide +kernel

private theorem box11355_13_gram3_run : box11355_13_gram2_left.bind (run row11355Orientation.signs 1 0x6341) = box11355_13_gram3_run0 :=
  box11355_13_gram3_run0_eq

private def box11355_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram3_run0 0 0 3 10 (-141609507813606) false).map Grid.toRows)
private def box11355_13_gram3_left : Option (Grid 12) := box11355_13_gram3_leftRows.map Grid.ofRows
private theorem box11355_13_gram3_left_eq : splitChild? row11355Orientation.signs box11355_13_gram3_run0 0 0 3 10 (-141609507813606) false = box11355_13_gram3_left := by decide +kernel

private def box11355_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram3_run0 0 0 3 10 (-141609507813606) true).map Grid.toRows)
private def box11355_13_gram3_right : Option (Grid 12) := box11355_13_gram3_rightRows.map Grid.ofRows
private theorem box11355_13_gram3_right_eq : splitChild? row11355Orientation.signs box11355_13_gram3_run0 0 0 3 10 (-141609507813606) true = box11355_13_gram3_right := by decide +kernel

private def box11355_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram3_left.bind (run row11355Orientation.signs 19 0x805181a9a1b491b451b4b9a4b16481a3ba73a3b7b3a7b1a7a1b4b6a4ba64ba73a873b64363a1))).map Grid.toRows)
private def box11355_13_gram4_run0 : Option (Grid 12) := box11355_13_gram4_run0Rows.map Grid.ofRows
private theorem box11355_13_gram4_run0_eq : (box11355_13_gram3_left.bind (run row11355Orientation.signs 19 0x805181a9a1b491b451b4b9a4b16481a3ba73a3b7b3a7b1a7a1b4b6a4ba64ba73a873b64363a1)) = box11355_13_gram4_run0 := by decide +kernel

private theorem box11355_13_gram4_run : box11355_13_gram3_left.bind (run row11355Orientation.signs 19 0x805181a9a1b491b451b4b9a4b16481a3ba73a3b7b3a7b1a7a1b4b6a4ba64ba73a873b64363a1) = box11355_13_gram4_run0 :=
  box11355_13_gram4_run0_eq

def box11355_13_gram4 : Tree 12 := .close 19 0x805181a9a1b491b451b4b9a4b16481a3ba73a3b7b3a7b1a7a1b4b6a4ba64ba73a873b64363a1
private theorem box11355_13_gram4_checked : box11355_13_gram4.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box11355_13_gram4_run (by decide +kernel)

private theorem box11355_13_gram5_run : box11355_13_gram3_right.bind (run row11355Orientation.signs 0 0x0) = box11355_13_gram3_right :=
  run_from_zero row11355Orientation.signs 0 box11355_13_gram3_right

private def box11355_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram3_right 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11355_13_gram5_left : Option (Grid 12) := box11355_13_gram5_leftRows.map Grid.ofRows
private theorem box11355_13_gram5_left_eq : splitChild? row11355Orientation.signs box11355_13_gram3_right 0 0 3 4 (47036072955622) false = box11355_13_gram5_left := by decide +kernel

private def box11355_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram3_right 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11355_13_gram5_right : Option (Grid 12) := box11355_13_gram5_rightRows.map Grid.ofRows
private theorem box11355_13_gram5_right_eq : splitChild? row11355Orientation.signs box11355_13_gram3_right 0 0 3 4 (47036072955622) true = box11355_13_gram5_right := by decide +kernel

private def box11355_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram5_left.bind (run row11355Orientation.signs 5 0x63b4b6a463a4ba436341))).map Grid.toRows)
private def box11355_13_gram6_run0 : Option (Grid 12) := box11355_13_gram6_run0Rows.map Grid.ofRows
private theorem box11355_13_gram6_run0_eq : (box11355_13_gram5_left.bind (run row11355Orientation.signs 5 0x63b4b6a463a4ba436341)) = box11355_13_gram6_run0 := by decide +kernel

private theorem box11355_13_gram6_run : box11355_13_gram5_left.bind (run row11355Orientation.signs 5 0x63b4b6a463a4ba436341) = box11355_13_gram6_run0 :=
  box11355_13_gram6_run0_eq

def box11355_13_gram6 : Tree 12 := .close 5 0x63b4b6a463a4ba436341
private theorem box11355_13_gram6_checked : box11355_13_gram6.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box11355_13_gram6_run (by decide +kernel)

private def box11355_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram5_right.bind (run row11355Orientation.signs 27 0x81a9a873814387a1a891849091a4a8b38143804384908496a1b4a8738673b143904376a1b3a7a1b4ba64936463b4b643b14390414031))).map Grid.toRows)
private def box11355_13_gram7_run0 : Option (Grid 12) := box11355_13_gram7_run0Rows.map Grid.ofRows
private theorem box11355_13_gram7_run0_eq : (box11355_13_gram5_right.bind (run row11355Orientation.signs 27 0x81a9a873814387a1a891849091a4a8b38143804384908496a1b4a8738673b143904376a1b3a7a1b4ba64936463b4b643b14390414031)) = box11355_13_gram7_run0 := by decide +kernel

private theorem box11355_13_gram7_run : box11355_13_gram5_right.bind (run row11355Orientation.signs 27 0x81a9a873814387a1a891849091a4a8b38143804384908496a1b4a8738673b143904376a1b3a7a1b4ba64936463b4b643b14390414031) = box11355_13_gram7_run0 :=
  box11355_13_gram7_run0_eq

def box11355_13_gram7 : Tree 12 := .close 27 0x81a9a873814387a1a891849091a4a8b38143804384908496a1b4a8738673b143904376a1b3a7a1b4ba64936463b4b643b14390414031
private theorem box11355_13_gram7_checked : box11355_13_gram7.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box11355_13_gram7_run (by decide +kernel)

def box11355_13_gram5 : Tree 12 := .split 0 0x0 3 4 (47036072955622) box11355_13_gram6 box11355_13_gram7
private theorem box11355_13_gram5_checked : box11355_13_gram5.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box11355_13_gram5_run box11355_13_gram5_left_eq box11355_13_gram5_right_eq box11355_13_gram6_checked box11355_13_gram7_checked

def box11355_13_gram3 : Tree 12 := .split 1 0x6341 3 10 (-141609507813606) box11355_13_gram4 box11355_13_gram5
private theorem box11355_13_gram3_checked : box11355_13_gram3.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box11355_13_gram3_run box11355_13_gram3_left_eq box11355_13_gram3_right_eq box11355_13_gram4_checked box11355_13_gram5_checked

private def box11355_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram2_right.bind (run row11355Orientation.signs 15 0x87b3b3a797b6a36497b3978376a193b676b463b474b3ba43b041a0414031))).map Grid.toRows)
private def box11355_13_gram8_run0 : Option (Grid 12) := box11355_13_gram8_run0Rows.map Grid.ofRows
private theorem box11355_13_gram8_run0_eq : (box11355_13_gram2_right.bind (run row11355Orientation.signs 15 0x87b3b3a797b6a36497b3978376a193b676b463b474b3ba43b041a0414031)) = box11355_13_gram8_run0 := by decide +kernel

private theorem box11355_13_gram8_run : box11355_13_gram2_right.bind (run row11355Orientation.signs 15 0x87b3b3a797b6a36497b3978376a193b676b463b474b3ba43b041a0414031) = box11355_13_gram8_run0 :=
  box11355_13_gram8_run0_eq

private def box11355_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram8_run0 0 0 3 10 (-134597715973136) false).map Grid.toRows)
private def box11355_13_gram8_left : Option (Grid 12) := box11355_13_gram8_leftRows.map Grid.ofRows
private theorem box11355_13_gram8_left_eq : splitChild? row11355Orientation.signs box11355_13_gram8_run0 0 0 3 10 (-134597715973136) false = box11355_13_gram8_left := by decide +kernel

private def box11355_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram8_run0 0 0 3 10 (-134597715973136) true).map Grid.toRows)
private def box11355_13_gram8_right : Option (Grid 12) := box11355_13_gram8_rightRows.map Grid.ofRows
private theorem box11355_13_gram8_right_eq : splitChild? row11355Orientation.signs box11355_13_gram8_run0 0 0 3 10 (-134597715973136) true = box11355_13_gram8_right := by decide +kernel

private def box11355_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram8_left.bind (run row11355Orientation.signs 1 0xa043))).map Grid.toRows)
private def box11355_13_gram9_run0 : Option (Grid 12) := box11355_13_gram9_run0Rows.map Grid.ofRows
private theorem box11355_13_gram9_run0_eq : (box11355_13_gram8_left.bind (run row11355Orientation.signs 1 0xa043)) = box11355_13_gram9_run0 := by decide +kernel

private theorem box11355_13_gram9_run : box11355_13_gram8_left.bind (run row11355Orientation.signs 1 0xa043) = box11355_13_gram9_run0 :=
  box11355_13_gram9_run0_eq

def box11355_13_gram9 : Tree 12 := .close 1 0xa043
private theorem box11355_13_gram9_checked : box11355_13_gram9.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box11355_13_gram9_run (by decide +kernel)

private def box11355_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram8_right.bind (run row11355Orientation.signs 8 0x74b691a4a1b4b17676a1a1b4b176a873))).map Grid.toRows)
private def box11355_13_gram10_run0 : Option (Grid 12) := box11355_13_gram10_run0Rows.map Grid.ofRows
private theorem box11355_13_gram10_run0_eq : (box11355_13_gram8_right.bind (run row11355Orientation.signs 8 0x74b691a4a1b4b17676a1a1b4b176a873)) = box11355_13_gram10_run0 := by decide +kernel

private theorem box11355_13_gram10_run : box11355_13_gram8_right.bind (run row11355Orientation.signs 8 0x74b691a4a1b4b17676a1a1b4b176a873) = box11355_13_gram10_run0 :=
  box11355_13_gram10_run0_eq

private def box11355_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram10_run0 0 0 3 4 (85743634662212) false).map Grid.toRows)
private def box11355_13_gram10_left : Option (Grid 12) := box11355_13_gram10_leftRows.map Grid.ofRows
private theorem box11355_13_gram10_left_eq : splitChild? row11355Orientation.signs box11355_13_gram10_run0 0 0 3 4 (85743634662212) false = box11355_13_gram10_left := by decide +kernel

private def box11355_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram10_run0 0 0 3 4 (85743634662212) true).map Grid.toRows)
private def box11355_13_gram10_right : Option (Grid 12) := box11355_13_gram10_rightRows.map Grid.ofRows
private theorem box11355_13_gram10_right_eq : splitChild? row11355Orientation.signs box11355_13_gram10_run0 0 0 3 4 (85743634662212) true = box11355_13_gram10_right := by decide +kernel

private def box11355_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram10_left.bind (run row11355Orientation.signs 26 0xa183a87387a1a381a83181a991a881a3a873a84381438790849090b6a1b470a3b143b04390437043603297a19041a03140313240))).map Grid.toRows)
private def box11355_13_gram11_run0 : Option (Grid 12) := box11355_13_gram11_run0Rows.map Grid.ofRows
private theorem box11355_13_gram11_run0_eq : (box11355_13_gram10_left.bind (run row11355Orientation.signs 26 0xa183a87387a1a381a83181a991a881a3a873a84381438790849090b6a1b470a3b143b04390437043603297a19041a03140313240)) = box11355_13_gram11_run0 := by decide +kernel

private theorem box11355_13_gram11_run : box11355_13_gram10_left.bind (run row11355Orientation.signs 26 0xa183a87387a1a381a83181a991a881a3a873a84381438790849090b6a1b470a3b143b04390437043603297a19041a03140313240) = box11355_13_gram11_run0 :=
  box11355_13_gram11_run0_eq

def box11355_13_gram11 : Tree 12 := .close 26 0xa183a87387a1a381a83181a991a881a3a873a84381438790849090b6a1b470a3b143b04390437043603297a19041a03140313240
private theorem box11355_13_gram11_checked : box11355_13_gram11.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box11355_13_gram11_run (by decide +kernel)

private def box11355_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram10_right.bind (run row11355Orientation.signs 20 0x30949384908484a3a8738790849080a990a890b6a094a8b370a3ba43b0439043603297a190414031))).map Grid.toRows)
private def box11355_13_gram12_run0 : Option (Grid 12) := box11355_13_gram12_run0Rows.map Grid.ofRows
private theorem box11355_13_gram12_run0_eq : (box11355_13_gram10_right.bind (run row11355Orientation.signs 20 0x30949384908484a3a8738790849080a990a890b6a094a8b370a3ba43b0439043603297a190414031)) = box11355_13_gram12_run0 := by decide +kernel

private theorem box11355_13_gram12_run : box11355_13_gram10_right.bind (run row11355Orientation.signs 20 0x30949384908484a3a8738790849080a990a890b6a094a8b370a3ba43b0439043603297a190414031) = box11355_13_gram12_run0 :=
  box11355_13_gram12_run0_eq

def box11355_13_gram12 : Tree 12 := .close 20 0x30949384908484a3a8738790849080a990a890b6a094a8b370a3ba43b0439043603297a190414031
private theorem box11355_13_gram12_checked : box11355_13_gram12.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box11355_13_gram12_run (by decide +kernel)

def box11355_13_gram10 : Tree 12 := .split 8 0x74b691a4a1b4b17676a1a1b4b176a873 3 4 (85743634662212) box11355_13_gram11 box11355_13_gram12
private theorem box11355_13_gram10_checked : box11355_13_gram10.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box11355_13_gram10_run box11355_13_gram10_left_eq box11355_13_gram10_right_eq box11355_13_gram11_checked box11355_13_gram12_checked

def box11355_13_gram8 : Tree 12 := .split 15 0x87b3b3a797b6a36497b3978376a193b676b463b474b3ba43b041a0414031 3 10 (-134597715973136) box11355_13_gram9 box11355_13_gram10
private theorem box11355_13_gram8_checked : box11355_13_gram8.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11355_13_gram8_run box11355_13_gram8_left_eq box11355_13_gram8_right_eq box11355_13_gram9_checked box11355_13_gram10_checked

def box11355_13_gram2 : Tree 12 := .split 3 0x87b3b3a763a7 3 4 (66389853808917) box11355_13_gram3 box11355_13_gram8
private theorem box11355_13_gram2_checked : box11355_13_gram2.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11355_13_gram2_run box11355_13_gram2_left_eq box11355_13_gram2_right_eq box11355_13_gram3_checked box11355_13_gram8_checked

private def box11355_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram1_right.bind (run row11355Orientation.signs 1 0x93ba))).map Grid.toRows)
private def box11355_13_gram13_run0 : Option (Grid 12) := box11355_13_gram13_run0Rows.map Grid.ofRows
private theorem box11355_13_gram13_run0_eq : (box11355_13_gram1_right.bind (run row11355Orientation.signs 1 0x93ba)) = box11355_13_gram13_run0 := by decide +kernel

private theorem box11355_13_gram13_run : box11355_13_gram1_right.bind (run row11355Orientation.signs 1 0x93ba) = box11355_13_gram13_run0 :=
  box11355_13_gram13_run0_eq

private def box11355_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram13_run0 0 0 3 4 (66389853808917) false).map Grid.toRows)
private def box11355_13_gram13_left : Option (Grid 12) := box11355_13_gram13_leftRows.map Grid.ofRows
private theorem box11355_13_gram13_left_eq : splitChild? row11355Orientation.signs box11355_13_gram13_run0 0 0 3 4 (66389853808917) false = box11355_13_gram13_left := by decide +kernel

private def box11355_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram13_run0 0 0 3 4 (66389853808917) true).map Grid.toRows)
private def box11355_13_gram13_right : Option (Grid 12) := box11355_13_gram13_rightRows.map Grid.ofRows
private theorem box11355_13_gram13_right_eq : splitChild? row11355Orientation.signs box11355_13_gram13_run0 0 0 3 4 (66389853808917) true = box11355_13_gram13_right := by decide +kernel

private def box11355_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram13_left.bind (run row11355Orientation.signs 5 0x309693a463a4a3646341))).map Grid.toRows)
private def box11355_13_gram14_run0 : Option (Grid 12) := box11355_13_gram14_run0Rows.map Grid.ofRows
private theorem box11355_13_gram14_run0_eq : (box11355_13_gram13_left.bind (run row11355Orientation.signs 5 0x309693a463a4a3646341)) = box11355_13_gram14_run0 := by decide +kernel

private theorem box11355_13_gram14_run : box11355_13_gram13_left.bind (run row11355Orientation.signs 5 0x309693a463a4a3646341) = box11355_13_gram14_run0 :=
  box11355_13_gram14_run0_eq

def box11355_13_gram14 : Tree 12 := .close 5 0x309693a463a4a3646341
private theorem box11355_13_gram14_checked : box11355_13_gram14.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box11355_13_gram14_run (by decide +kernel)

private def box11355_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram13_right.bind (run row11355Orientation.signs 5 0x324063b46394b0414031))).map Grid.toRows)
private def box11355_13_gram15_run0 : Option (Grid 12) := box11355_13_gram15_run0Rows.map Grid.ofRows
private theorem box11355_13_gram15_run0_eq : (box11355_13_gram13_right.bind (run row11355Orientation.signs 5 0x324063b46394b0414031)) = box11355_13_gram15_run0 := by decide +kernel

private theorem box11355_13_gram15_run : box11355_13_gram13_right.bind (run row11355Orientation.signs 5 0x324063b46394b0414031) = box11355_13_gram15_run0 :=
  box11355_13_gram15_run0_eq

private def box11355_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram15_run0 0 0 3 10 (-70301072200672) false).map Grid.toRows)
private def box11355_13_gram15_left : Option (Grid 12) := box11355_13_gram15_leftRows.map Grid.ofRows
private theorem box11355_13_gram15_left_eq : splitChild? row11355Orientation.signs box11355_13_gram15_run0 0 0 3 10 (-70301072200672) false = box11355_13_gram15_left := by decide +kernel

private def box11355_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram15_run0 0 0 3 10 (-70301072200672) true).map Grid.toRows)
private def box11355_13_gram15_right : Option (Grid 12) := box11355_13_gram15_rightRows.map Grid.ofRows
private theorem box11355_13_gram15_right_eq : splitChild? row11355Orientation.signs box11355_13_gram15_run0 0 0 3 10 (-70301072200672) true = box11355_13_gram15_right := by decide +kernel

private theorem box11355_13_gram16_run : box11355_13_gram15_left.bind (run row11355Orientation.signs 0 0x0) = box11355_13_gram15_left :=
  run_from_zero row11355Orientation.signs 0 box11355_13_gram15_left

private def box11355_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram15_left 0 0 3 4 (85743634662212) false).map Grid.toRows)
private def box11355_13_gram16_left : Option (Grid 12) := box11355_13_gram16_leftRows.map Grid.ofRows
private theorem box11355_13_gram16_left_eq : splitChild? row11355Orientation.signs box11355_13_gram15_left 0 0 3 4 (85743634662212) false = box11355_13_gram16_left := by decide +kernel

private def box11355_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_13_gram15_left 0 0 3 4 (85743634662212) true).map Grid.toRows)
private def box11355_13_gram16_right : Option (Grid 12) := box11355_13_gram16_rightRows.map Grid.ofRows
private theorem box11355_13_gram16_right_eq : splitChild? row11355Orientation.signs box11355_13_gram15_left 0 0 3 4 (85743634662212) true = box11355_13_gram16_right := by decide +kernel

private def box11355_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram16_left.bind (run row11355Orientation.signs 7 0xa643634143a6439663a463949364))).map Grid.toRows)
private def box11355_13_gram17_run0 : Option (Grid 12) := box11355_13_gram17_run0Rows.map Grid.ofRows
private theorem box11355_13_gram17_run0_eq : (box11355_13_gram16_left.bind (run row11355Orientation.signs 7 0xa643634143a6439663a463949364)) = box11355_13_gram17_run0 := by decide +kernel

private theorem box11355_13_gram17_run : box11355_13_gram16_left.bind (run row11355Orientation.signs 7 0xa643634143a6439663a463949364) = box11355_13_gram17_run0 :=
  box11355_13_gram17_run0_eq

def box11355_13_gram17 : Tree 12 := .close 7 0xa643634143a6439663a463949364
private theorem box11355_13_gram17_checked : box11355_13_gram17.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box11355_13_gram17_run (by decide +kernel)

private def box11355_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram16_right.bind (run row11355Orientation.signs 31 0x908484b3b85284908240b3a982b5b285b36493649064ba63b2634263824380436032b8908490b940324090b663b46394b364b04390436032934190414031))).map Grid.toRows)
private def box11355_13_gram18_run0 : Option (Grid 12) := box11355_13_gram18_run0Rows.map Grid.ofRows
private theorem box11355_13_gram18_run0_eq : (box11355_13_gram16_right.bind (run row11355Orientation.signs 31 0x908484b3b85284908240b3a982b5b285b36493649064ba63b2634263824380436032b8908490b940324090b663b46394b364b04390436032934190414031)) = box11355_13_gram18_run0 := by decide +kernel

private theorem box11355_13_gram18_run : box11355_13_gram16_right.bind (run row11355Orientation.signs 31 0x908484b3b85284908240b3a982b5b285b36493649064ba63b2634263824380436032b8908490b940324090b663b46394b364b04390436032934190414031) = box11355_13_gram18_run0 :=
  box11355_13_gram18_run0_eq

def box11355_13_gram18 : Tree 12 := .close 31 0x908484b3b85284908240b3a982b5b285b36493649064ba63b2634263824380436032b8908490b940324090b663b46394b364b04390436032934190414031
private theorem box11355_13_gram18_checked : box11355_13_gram18.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box11355_13_gram18_run (by decide +kernel)

def box11355_13_gram16 : Tree 12 := .split 0 0x0 3 4 (85743634662212) box11355_13_gram17 box11355_13_gram18
private theorem box11355_13_gram16_checked : box11355_13_gram16.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box11355_13_gram16_run box11355_13_gram16_left_eq box11355_13_gram16_right_eq box11355_13_gram17_checked box11355_13_gram18_checked

private def box11355_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram15_right.bind (run row11355Orientation.signs 3 0x42a3a263a243))).map Grid.toRows)
private def box11355_13_gram19_run0 : Option (Grid 12) := box11355_13_gram19_run0Rows.map Grid.ofRows
private theorem box11355_13_gram19_run0_eq : (box11355_13_gram15_right.bind (run row11355Orientation.signs 3 0x42a3a263a243)) = box11355_13_gram19_run0 := by decide +kernel

private theorem box11355_13_gram19_run : box11355_13_gram15_right.bind (run row11355Orientation.signs 3 0x42a3a263a243) = box11355_13_gram19_run0 :=
  box11355_13_gram19_run0_eq

def box11355_13_gram19 : Tree 12 := .close 3 0x42a3a263a243
private theorem box11355_13_gram19_checked : box11355_13_gram19.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box11355_13_gram19_run (by decide +kernel)

def box11355_13_gram15 : Tree 12 := .split 5 0x324063b46394b0414031 3 10 (-70301072200672) box11355_13_gram16 box11355_13_gram19
private theorem box11355_13_gram15_checked : box11355_13_gram15.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box11355_13_gram15_run box11355_13_gram15_left_eq box11355_13_gram15_right_eq box11355_13_gram16_checked box11355_13_gram19_checked

def box11355_13_gram13 : Tree 12 := .split 1 0x93ba 3 4 (66389853808917) box11355_13_gram14 box11355_13_gram15
private theorem box11355_13_gram13_checked : box11355_13_gram13.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box11355_13_gram13_run box11355_13_gram13_left_eq box11355_13_gram13_right_eq box11355_13_gram14_checked box11355_13_gram15_checked

def box11355_13_gram1 : Tree 12 := .split 1 0x3210 3 10 (-103633769243180) box11355_13_gram2 box11355_13_gram13
private theorem box11355_13_gram1_checked : box11355_13_gram1.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11355_13_gram1_run box11355_13_gram1_left_eq box11355_13_gram1_right_eq box11355_13_gram2_checked box11355_13_gram13_checked

private def box11355_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_13_gram0_right.bind (run row11355Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11355_13_gram20_run0 : Option (Grid 12) := box11355_13_gram20_run0Rows.map Grid.ofRows
private theorem box11355_13_gram20_run0_eq : (box11355_13_gram0_right.bind (run row11355Orientation.signs 1 0x3041)) = box11355_13_gram20_run0 := by decide +kernel

private theorem box11355_13_gram20_run : box11355_13_gram0_right.bind (run row11355Orientation.signs 1 0x3041) = box11355_13_gram20_run0 :=
  box11355_13_gram20_run0_eq

def box11355_13_gram20 : Tree 12 := .close 1 0x3041
private theorem box11355_13_gram20_checked : box11355_13_gram20.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box11355_13_gram20_run (by decide +kernel)

def box11355_13_gram0 : Tree 12 := .split 3 0xb361a3b763b4 3 4 (105097415515507) box11355_13_gram1 box11355_13_gram20
private theorem box11355_13_gram0_checked : box11355_13_gram0.checkToFrom row11355Orientation.signs (fun _ => false) box11355_13_start = true :=
  Tree.checkToFrom_split_eq box11355_13_gram0_run box11355_13_gram0_left_eq box11355_13_gram0_right_eq box11355_13_gram1_checked box11355_13_gram20_checked

def box11355_13 : CoherenceTree 12 := .box box11355_13_gram0

theorem box11355_13_checked : box11355_13.withAngles row11355Pattern row11355Orientation.signs row11355Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11355Pattern) (s := row11355Orientation.signs) (cuts := row11355Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11355_13_gram0)
    box11355_13_start_eq box11355_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
