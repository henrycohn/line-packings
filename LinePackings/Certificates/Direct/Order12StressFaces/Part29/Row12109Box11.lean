module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12109 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12109_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12109Pattern row12109Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12109_11_start : Option (Grid 12) := box12109_11_startRows.map Grid.ofRows
private theorem box12109_11_start_eq : (some (angleStart row12109Pattern row12109Cuts (207851678114774, 208221114021707))) = box12109_11_start := by decide +kernel

private def box12109_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_start.bind (run row12109Orientation.signs 7 0x403175b8a8976497a8b591744371))).map Grid.toRows)
private def box12109_11_gram0_run0 : Option (Grid 12) := box12109_11_gram0_run0Rows.map Grid.ofRows
private theorem box12109_11_gram0_run0_eq : (box12109_11_start.bind (run row12109Orientation.signs 7 0x403175b8a8976497a8b591744371)) = box12109_11_gram0_run0 := by decide +kernel

private theorem box12109_11_gram0_run : box12109_11_start.bind (run row12109Orientation.signs 7 0x403175b8a8976497a8b591744371) = box12109_11_gram0_run0 :=
  box12109_11_gram0_run0_eq

private def box12109_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram0_run0 0 0 2 8 (-116858542213403) false).map Grid.toRows)
private def box12109_11_gram0_left : Option (Grid 12) := box12109_11_gram0_leftRows.map Grid.ofRows
private theorem box12109_11_gram0_left_eq : splitChild? row12109Orientation.signs box12109_11_gram0_run0 0 0 2 8 (-116858542213403) false = box12109_11_gram0_left := by decide +kernel

private def box12109_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram0_run0 0 0 2 8 (-116858542213403) true).map Grid.toRows)
private def box12109_11_gram0_right : Option (Grid 12) := box12109_11_gram0_rightRows.map Grid.ofRows
private theorem box12109_11_gram0_right_eq : splitChild? row12109Orientation.signs box12109_11_gram0_run0 0 0 2 8 (-116858542213403) true = box12109_11_gram0_right := by decide +kernel

private def box12109_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram0_left.bind (run row12109Orientation.signs 1 0x3280))).map Grid.toRows)
private def box12109_11_gram1_run0 : Option (Grid 12) := box12109_11_gram1_run0Rows.map Grid.ofRows
private theorem box12109_11_gram1_run0_eq : (box12109_11_gram0_left.bind (run row12109Orientation.signs 1 0x3280)) = box12109_11_gram1_run0 := by decide +kernel

private theorem box12109_11_gram1_run : box12109_11_gram0_left.bind (run row12109Orientation.signs 1 0x3280) = box12109_11_gram1_run0 :=
  box12109_11_gram1_run0_eq

private def box12109_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram1_run0 0 0 2 3 (78121313418605) false).map Grid.toRows)
private def box12109_11_gram1_left : Option (Grid 12) := box12109_11_gram1_leftRows.map Grid.ofRows
private theorem box12109_11_gram1_left_eq : splitChild? row12109Orientation.signs box12109_11_gram1_run0 0 0 2 3 (78121313418605) false = box12109_11_gram1_left := by decide +kernel

private def box12109_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram1_run0 0 0 2 3 (78121313418605) true).map Grid.toRows)
private def box12109_11_gram1_right : Option (Grid 12) := box12109_11_gram1_rightRows.map Grid.ofRows
private theorem box12109_11_gram1_right_eq : splitChild? row12109Orientation.signs box12109_11_gram1_run0 0 0 2 3 (78121313418605) true = box12109_11_gram1_right := by decide +kernel

private def box12109_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram1_left.bind (run row12109Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12109_11_gram2_run0 : Option (Grid 12) := box12109_11_gram2_run0Rows.map Grid.ofRows
private theorem box12109_11_gram2_run0_eq : (box12109_11_gram1_left.bind (run row12109Orientation.signs 1 0x7283)) = box12109_11_gram2_run0 := by decide +kernel

private theorem box12109_11_gram2_run : box12109_11_gram1_left.bind (run row12109Orientation.signs 1 0x7283) = box12109_11_gram2_run0 :=
  box12109_11_gram2_run0_eq

private def box12109_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram2_run0 0 0 2 8 (-162539828117555) false).map Grid.toRows)
private def box12109_11_gram2_left : Option (Grid 12) := box12109_11_gram2_leftRows.map Grid.ofRows
private theorem box12109_11_gram2_left_eq : splitChild? row12109Orientation.signs box12109_11_gram2_run0 0 0 2 8 (-162539828117555) false = box12109_11_gram2_left := by decide +kernel

private def box12109_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram2_run0 0 0 2 8 (-162539828117555) true).map Grid.toRows)
private def box12109_11_gram2_right : Option (Grid 12) := box12109_11_gram2_rightRows.map Grid.ofRows
private theorem box12109_11_gram2_right_eq : splitChild? row12109Orientation.signs box12109_11_gram2_run0 0 0 2 8 (-162539828117555) true = box12109_11_gram2_right := by decide +kernel

private theorem box12109_11_gram3_run : box12109_11_gram2_left.bind (run row12109Orientation.signs 0 0x0) = box12109_11_gram2_left :=
  run_from_zero row12109Orientation.signs 0 box12109_11_gram2_left

private def box12109_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram2_left 0 0 2 8 (-185380471069631) false).map Grid.toRows)
private def box12109_11_gram3_left : Option (Grid 12) := box12109_11_gram3_leftRows.map Grid.ofRows
private theorem box12109_11_gram3_left_eq : splitChild? row12109Orientation.signs box12109_11_gram2_left 0 0 2 8 (-185380471069631) false = box12109_11_gram3_left := by decide +kernel

private def box12109_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram2_left 0 0 2 8 (-185380471069631) true).map Grid.toRows)
private def box12109_11_gram3_right : Option (Grid 12) := box12109_11_gram3_rightRows.map Grid.ofRows
private theorem box12109_11_gram3_right_eq : splitChild? row12109Orientation.signs box12109_11_gram2_left 0 0 2 8 (-185380471069631) true = box12109_11_gram3_right := by decide +kernel

private def box12109_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram3_left.bind (run row12109Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12109_11_gram4_run0 : Option (Grid 12) := box12109_11_gram4_run0Rows.map Grid.ofRows
private theorem box12109_11_gram4_run0_eq : (box12109_11_gram3_left.bind (run row12109Orientation.signs 1 0x8120)) = box12109_11_gram4_run0 := by decide +kernel

private theorem box12109_11_gram4_run : box12109_11_gram3_left.bind (run row12109Orientation.signs 1 0x8120) = box12109_11_gram4_run0 :=
  box12109_11_gram4_run0_eq

def box12109_11_gram4 : Tree 12 := .close 1 0x8120
private theorem box12109_11_gram4_checked : box12109_11_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box12109_11_gram4_run (by decide +kernel)

private def box12109_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram3_right.bind (run row12109Orientation.signs 3 0x92b672b6b285))).map Grid.toRows)
private def box12109_11_gram5_run0 : Option (Grid 12) := box12109_11_gram5_run0Rows.map Grid.ofRows
private theorem box12109_11_gram5_run0_eq : (box12109_11_gram3_right.bind (run row12109Orientation.signs 3 0x92b672b6b285)) = box12109_11_gram5_run0 := by decide +kernel

private theorem box12109_11_gram5_run : box12109_11_gram3_right.bind (run row12109Orientation.signs 3 0x92b672b6b285) = box12109_11_gram5_run0 :=
  box12109_11_gram5_run0_eq

private def box12109_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram5_run0 0 0 2 3 (47917705336358) false).map Grid.toRows)
private def box12109_11_gram5_left : Option (Grid 12) := box12109_11_gram5_leftRows.map Grid.ofRows
private theorem box12109_11_gram5_left_eq : splitChild? row12109Orientation.signs box12109_11_gram5_run0 0 0 2 3 (47917705336358) false = box12109_11_gram5_left := by decide +kernel

private def box12109_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram5_run0 0 0 2 3 (47917705336358) true).map Grid.toRows)
private def box12109_11_gram5_right : Option (Grid 12) := box12109_11_gram5_rightRows.map Grid.ofRows
private theorem box12109_11_gram5_right_eq : splitChild? row12109Orientation.signs box12109_11_gram5_run0 0 0 2 3 (47917705336358) true = box12109_11_gram5_right := by decide +kernel

private def box12109_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram5_left.bind (run row12109Orientation.signs 14 0xb276a25376b2a372b2769174a25376b2917271324210b27672832130))).map Grid.toRows)
private def box12109_11_gram6_run0 : Option (Grid 12) := box12109_11_gram6_run0Rows.map Grid.ofRows
private theorem box12109_11_gram6_run0_eq : (box12109_11_gram5_left.bind (run row12109Orientation.signs 14 0xb276a25376b2a372b2769174a25376b2917271324210b27672832130)) = box12109_11_gram6_run0 := by decide +kernel

private theorem box12109_11_gram6_run : box12109_11_gram5_left.bind (run row12109Orientation.signs 14 0xb276a25376b2a372b2769174a25376b2917271324210b27672832130) = box12109_11_gram6_run0 :=
  box12109_11_gram6_run0_eq

private def box12109_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram6_run0 0 0 2 8 (-173960149593593) false).map Grid.toRows)
private def box12109_11_gram6_left : Option (Grid 12) := box12109_11_gram6_leftRows.map Grid.ofRows
private theorem box12109_11_gram6_left_eq : splitChild? row12109Orientation.signs box12109_11_gram6_run0 0 0 2 8 (-173960149593593) false = box12109_11_gram6_left := by decide +kernel

private def box12109_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram6_run0 0 0 2 8 (-173960149593593) true).map Grid.toRows)
private def box12109_11_gram6_right : Option (Grid 12) := box12109_11_gram6_rightRows.map Grid.ofRows
private theorem box12109_11_gram6_right_eq : splitChild? row12109Orientation.signs box12109_11_gram6_run0 0 0 2 8 (-173960149593593) true = box12109_11_gram6_right := by decide +kernel

private def box12109_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram6_left.bind (run row12109Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12109_11_gram7_run0 : Option (Grid 12) := box12109_11_gram7_run0Rows.map Grid.ofRows
private theorem box12109_11_gram7_run0_eq : (box12109_11_gram6_left.bind (run row12109Orientation.signs 1 0x8120)) = box12109_11_gram7_run0 := by decide +kernel

private theorem box12109_11_gram7_run : box12109_11_gram6_left.bind (run row12109Orientation.signs 1 0x8120) = box12109_11_gram7_run0 :=
  box12109_11_gram7_run0_eq

def box12109_11_gram7 : Tree 12 := .close 1 0x8120
private theorem box12109_11_gram7_checked : box12109_11_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box12109_11_gram7_run (by decide +kernel)

private def box12109_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram6_right.bind (run row12109Orientation.signs 32 0x819686b5619591a4619481b3b5a3b87361b26582b372a372a13272b1b32181b0b1206120b21051ba95b851b8b098a9b7b1972197b1a491a4a19486929582b9629062b132a13281327132927190414031431064b9a9b7b3a7219791a46082a372b962a132713292714031a9b7b1a72197b27691a4a25376b260b2b4a28692a3724372b962a132713292714271a9b742972197b2769174a25376b2b082b372a3729172b9627132927192b672b6b2858032))).map Grid.toRows)
private def box12109_11_gram8_run0 : Option (Grid 12) := box12109_11_gram8_run0Rows.map Grid.ofRows
private theorem box12109_11_gram8_run0_eq : (box12109_11_gram6_right.bind (run row12109Orientation.signs 32 0x819686b5619591a4619481b3b5a3b87361b26582b372a372a13272b1b32181b0b1206120b21051ba95b851b8b098a9b7b1972197b1a491a4a19486929582b9629062b132a13281327132927190414031431064b9a9b7b3a7219791a46082a372b962a132713292714031a9b7b1a72197b27691a4a25376b260b2b4a28692a3724372b962a132713292714271a9b742972197b2769174a25376b2b082b372a3729172b9627132927192b672b6b2858032)) = box12109_11_gram8_run0 := by decide +kernel

private def box12109_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram8_run0.bind (run row12109Orientation.signs 32 0x819686b5619591a4619481b3b5a3b87361b26582b372a372a13272b1b32181b0b1206120b21051ba95b851b8b098a9b7b1972197b1a491a4a19486929582b9629062b132a13281327132927190414031431064b9a9b7b3a7219791a46082a372b962a132713292714031a9b7b1a72197))).map Grid.toRows)
private def box12109_11_gram8_run32 : Option (Grid 12) := box12109_11_gram8_run32Rows.map Grid.ofRows
private theorem box12109_11_gram8_run32_eq : (box12109_11_gram8_run0.bind (run row12109Orientation.signs 32 0x819686b5619591a4619481b3b5a3b87361b26582b372a372a13272b1b32181b0b1206120b21051ba95b851b8b098a9b7b1972197b1a491a4a19486929582b9629062b132a13281327132927190414031431064b9a9b7b3a7219791a46082a372b962a132713292714031a9b7b1a72197)) = box12109_11_gram8_run32 := by decide +kernel

private def box12109_11_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram8_run32.bind (run row12109Orientation.signs 24 0x819686b5619591a4619481b3b5a3b87361b26582b372a372a13272b1b32181b0b1206120b21051ba95b851b8b098a9b7))).map Grid.toRows)
private def box12109_11_gram8_run64 : Option (Grid 12) := box12109_11_gram8_run64Rows.map Grid.ofRows
private theorem box12109_11_gram8_run64_eq : (box12109_11_gram8_run32.bind (run row12109Orientation.signs 24 0x819686b5619591a4619481b3b5a3b87361b26582b372a372a13272b1b32181b0b1206120b21051ba95b851b8b098a9b7)) = box12109_11_gram8_run64 := by decide +kernel

private theorem box12109_11_gram8_run : box12109_11_gram6_right.bind (run row12109Orientation.signs 88 0x819686b5619591a4619481b3b5a3b87361b26582b372a372a13272b1b32181b0b1206120b21051ba95b851b8b098a9b7b1972197b1a491a4a19486929582b9629062b132a13281327132927190414031431064b9a9b7b3a7219791a46082a372b962a132713292714031a9b7b1a72197b27691a4a25376b260b2b4a28692a3724372b962a132713292714271a9b742972197b2769174a25376b2b082b372a3729172b9627132927192b672b6b2858032) = box12109_11_gram8_run64 :=
  run_from_eq row12109Orientation.signs 32 56 0x819686b5619591a4619481b3b5a3b87361b26582b372a372a13272b1b32181b0b1206120b21051ba95b851b8b098a9b7b1972197b1a491a4a19486929582b9629062b132a13281327132927190414031431064b9a9b7b3a7219791a46082a372b962a132713292714031a9b7b1a72197b27691a4a25376b260b2b4a28692a3724372b962a132713292714271a9b742972197b2769174a25376b2b082b372a3729172b9627132927192b672b6b2858032 box12109_11_gram8_run0_eq (run_from_eq row12109Orientation.signs 32 24 0x819686b5619591a4619481b3b5a3b87361b26582b372a372a13272b1b32181b0b1206120b21051ba95b851b8b098a9b7b1972197b1a491a4a19486929582b9629062b132a13281327132927190414031431064b9a9b7b3a7219791a46082a372b962a132713292714031a9b7b1a72197 box12109_11_gram8_run32_eq (box12109_11_gram8_run64_eq))

def box12109_11_gram8 : Tree 12 := .close 88 0x819686b5619591a4619481b3b5a3b87361b26582b372a372a13272b1b32181b0b1206120b21051ba95b851b8b098a9b7b1972197b1a491a4a19486929582b9629062b132a13281327132927190414031431064b9a9b7b3a7219791a46082a372b962a132713292714031a9b7b1a72197b27691a4a25376b260b2b4a28692a3724372b962a132713292714271a9b742972197b2769174a25376b2b082b372a3729172b9627132927192b672b6b2858032
private theorem box12109_11_gram8_checked : box12109_11_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box12109_11_gram8_run (by decide +kernel)

def box12109_11_gram6 : Tree 12 := .split 14 0xb276a25376b2a372b2769174a25376b2917271324210b27672832130 2 8 (-173960149593593) box12109_11_gram7 box12109_11_gram8
private theorem box12109_11_gram6_checked : box12109_11_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box12109_11_gram6_run box12109_11_gram6_left_eq box12109_11_gram6_right_eq box12109_11_gram7_checked box12109_11_gram8_checked

private def box12109_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram5_right.bind (run row12109Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12109_11_gram9_run0 : Option (Grid 12) := box12109_11_gram9_run0Rows.map Grid.ofRows
private theorem box12109_11_gram9_run0_eq : (box12109_11_gram5_right.bind (run row12109Orientation.signs 1 0x8032)) = box12109_11_gram9_run0 := by decide +kernel

private theorem box12109_11_gram9_run : box12109_11_gram5_right.bind (run row12109Orientation.signs 1 0x8032) = box12109_11_gram9_run0 :=
  box12109_11_gram9_run0_eq

def box12109_11_gram9 : Tree 12 := .close 1 0x8032
private theorem box12109_11_gram9_checked : box12109_11_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box12109_11_gram9_run (by decide +kernel)

def box12109_11_gram5 : Tree 12 := .split 3 0x92b672b6b285 2 3 (47917705336358) box12109_11_gram6 box12109_11_gram9
private theorem box12109_11_gram5_checked : box12109_11_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box12109_11_gram5_run box12109_11_gram5_left_eq box12109_11_gram5_right_eq box12109_11_gram6_checked box12109_11_gram9_checked

def box12109_11_gram3 : Tree 12 := .split 0 0x0 2 8 (-185380471069631) box12109_11_gram4 box12109_11_gram5
private theorem box12109_11_gram3_checked : box12109_11_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box12109_11_gram3_run box12109_11_gram3_left_eq box12109_11_gram3_right_eq box12109_11_gram4_checked box12109_11_gram5_checked

private def box12109_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285))).map Grid.toRows)
private def box12109_11_gram10_run0 : Option (Grid 12) := box12109_11_gram10_run0Rows.map Grid.ofRows
private theorem box12109_11_gram10_run0_eq : (box12109_11_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285)) = box12109_11_gram10_run0 := by decide +kernel

private theorem box12109_11_gram10_run : box12109_11_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285) = box12109_11_gram10_run0 :=
  box12109_11_gram10_run0_eq

private def box12109_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram10_run0 0 0 2 3 (51808641911851) false).map Grid.toRows)
private def box12109_11_gram10_left : Option (Grid 12) := box12109_11_gram10_leftRows.map Grid.ofRows
private theorem box12109_11_gram10_left_eq : splitChild? row12109Orientation.signs box12109_11_gram10_run0 0 0 2 3 (51808641911851) false = box12109_11_gram10_left := by decide +kernel

private def box12109_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram10_run0 0 0 2 3 (51808641911851) true).map Grid.toRows)
private def box12109_11_gram10_right : Option (Grid 12) := box12109_11_gram10_rightRows.map Grid.ofRows
private theorem box12109_11_gram10_right_eq : splitChild? row12109Orientation.signs box12109_11_gram10_run0 0 0 2 3 (51808641911851) true = box12109_11_gram10_right := by decide +kernel

private def box12109_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram10_left.bind (run row12109Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box12109_11_gram11_run0 : Option (Grid 12) := box12109_11_gram11_run0Rows.map Grid.ofRows
private theorem box12109_11_gram11_run0_eq : (box12109_11_gram10_left.bind (run row12109Orientation.signs 2 0x61202130)) = box12109_11_gram11_run0 := by decide +kernel

private theorem box12109_11_gram11_run : box12109_11_gram10_left.bind (run row12109Orientation.signs 2 0x61202130) = box12109_11_gram11_run0 :=
  box12109_11_gram11_run0_eq

private def box12109_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram11_run0 0 0 2 8 (-139699185165479) false).map Grid.toRows)
private def box12109_11_gram11_left : Option (Grid 12) := box12109_11_gram11_leftRows.map Grid.ofRows
private theorem box12109_11_gram11_left_eq : splitChild? row12109Orientation.signs box12109_11_gram11_run0 0 0 2 8 (-139699185165479) false = box12109_11_gram11_left := by decide +kernel

private def box12109_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram11_run0 0 0 2 8 (-139699185165479) true).map Grid.toRows)
private def box12109_11_gram11_right : Option (Grid 12) := box12109_11_gram11_rightRows.map Grid.ofRows
private theorem box12109_11_gram11_right_eq : splitChild? row12109Orientation.signs box12109_11_gram11_run0 0 0 2 8 (-139699185165479) true = box12109_11_gram11_right := by decide +kernel

private def box12109_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram11_left.bind (run row12109Orientation.signs 6 0x4297927192b672b6b2857283))).map Grid.toRows)
private def box12109_11_gram12_run0 : Option (Grid 12) := box12109_11_gram12_run0Rows.map Grid.ofRows
private theorem box12109_11_gram12_run0_eq : (box12109_11_gram11_left.bind (run row12109Orientation.signs 6 0x4297927192b672b6b2857283)) = box12109_11_gram12_run0 := by decide +kernel

private theorem box12109_11_gram12_run : box12109_11_gram11_left.bind (run row12109Orientation.signs 6 0x4297927192b672b6b2857283) = box12109_11_gram12_run0 :=
  box12109_11_gram12_run0_eq

private def box12109_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram12_run0 0 0 2 3 (38652306158474) false).map Grid.toRows)
private def box12109_11_gram12_left : Option (Grid 12) := box12109_11_gram12_leftRows.map Grid.ofRows
private theorem box12109_11_gram12_left_eq : splitChild? row12109Orientation.signs box12109_11_gram12_run0 0 0 2 3 (38652306158474) false = box12109_11_gram12_left := by decide +kernel

private def box12109_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram12_run0 0 0 2 3 (38652306158474) true).map Grid.toRows)
private def box12109_11_gram12_right : Option (Grid 12) := box12109_11_gram12_rightRows.map Grid.ofRows
private theorem box12109_11_gram12_right_eq : splitChild? row12109Orientation.signs box12109_11_gram12_run0 0 0 2 3 (38652306158474) true = box12109_11_gram12_right := by decide +kernel

private def box12109_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram12_left.bind (run row12109Orientation.signs 10 0x40314372a0414297a13242107283a25342712130))).map Grid.toRows)
private def box12109_11_gram13_run0 : Option (Grid 12) := box12109_11_gram13_run0Rows.map Grid.ofRows
private theorem box12109_11_gram13_run0_eq : (box12109_11_gram12_left.bind (run row12109Orientation.signs 10 0x40314372a0414297a13242107283a25342712130)) = box12109_11_gram13_run0 := by decide +kernel

private theorem box12109_11_gram13_run : box12109_11_gram12_left.bind (run row12109Orientation.signs 10 0x40314372a0414297a13242107283a25342712130) = box12109_11_gram13_run0 :=
  box12109_11_gram13_run0_eq

private def box12109_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram13_run0 0 0 2 8 (-151119506641517) false).map Grid.toRows)
private def box12109_11_gram13_left : Option (Grid 12) := box12109_11_gram13_leftRows.map Grid.ofRows
private theorem box12109_11_gram13_left_eq : splitChild? row12109Orientation.signs box12109_11_gram13_run0 0 0 2 8 (-151119506641517) false = box12109_11_gram13_left := by decide +kernel

private def box12109_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram13_run0 0 0 2 8 (-151119506641517) true).map Grid.toRows)
private def box12109_11_gram13_right : Option (Grid 12) := box12109_11_gram13_rightRows.map Grid.ofRows
private theorem box12109_11_gram13_right_eq : splitChild? row12109Orientation.signs box12109_11_gram13_run0 0 0 2 8 (-151119506641517) true = box12109_11_gram13_right := by decide +kernel

private def box12109_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram13_left.bind (run row12109Orientation.signs 27 0xb296b28686b586926582b962b9719271b1a491a4a194a9b7b4a28692b962a13292714231b2769174a25376b2a3724372917271327283))).map Grid.toRows)
private def box12109_11_gram14_run0 : Option (Grid 12) := box12109_11_gram14_run0Rows.map Grid.ofRows
private theorem box12109_11_gram14_run0_eq : (box12109_11_gram13_left.bind (run row12109Orientation.signs 27 0xb296b28686b586926582b962b9719271b1a491a4a194a9b7b4a28692b962a13292714231b2769174a25376b2a3724372917271327283)) = box12109_11_gram14_run0 := by decide +kernel

private theorem box12109_11_gram14_run : box12109_11_gram13_left.bind (run row12109Orientation.signs 27 0xb296b28686b586926582b962b9719271b1a491a4a194a9b7b4a28692b962a13292714231b2769174a25376b2a3724372917271327283) = box12109_11_gram14_run0 :=
  box12109_11_gram14_run0_eq

def box12109_11_gram14 : Tree 12 := .close 27 0xb296b28686b586926582b962b9719271b1a491a4a194a9b7b4a28692b962a13292714231b2769174a25376b2a3724372917271327283
private theorem box12109_11_gram14_checked : box12109_11_gram14.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box12109_11_gram14_run (by decide +kernel)

private def box12109_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram13_right.bind (run row12109Orientation.signs 32 0x8294847342734263724363b26472b37263724372743242714310429772b66395724376b26582934140317621431095b8b8a7b296619491748692958264826372b962a852743292714231403184a043109174937243729172a8327132a03240314310429792b6b285a28572838692a83240314310))).map Grid.toRows)
private def box12109_11_gram15_run0 : Option (Grid 12) := box12109_11_gram15_run0Rows.map Grid.ofRows
private theorem box12109_11_gram15_run0_eq : (box12109_11_gram13_right.bind (run row12109Orientation.signs 32 0x8294847342734263724363b26472b37263724372743242714310429772b66395724376b26582934140317621431095b8b8a7b296619491748692958264826372b962a852743292714231403184a043109174937243729172a8327132a03240314310429792b6b285a28572838692a83240314310)) = box12109_11_gram15_run0 := by decide +kernel

private def box12109_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram15_run0.bind (run row12109Orientation.signs 26 0x8294847342734263724363b26472b37263724372743242714310429772b66395724376b26582934140317621431095b8b8a7b296))).map Grid.toRows)
private def box12109_11_gram15_run32 : Option (Grid 12) := box12109_11_gram15_run32Rows.map Grid.ofRows
private theorem box12109_11_gram15_run32_eq : (box12109_11_gram15_run0.bind (run row12109Orientation.signs 26 0x8294847342734263724363b26472b37263724372743242714310429772b66395724376b26582934140317621431095b8b8a7b296)) = box12109_11_gram15_run32 := by decide +kernel

private theorem box12109_11_gram15_run : box12109_11_gram13_right.bind (run row12109Orientation.signs 58 0x8294847342734263724363b26472b37263724372743242714310429772b66395724376b26582934140317621431095b8b8a7b296619491748692958264826372b962a852743292714231403184a043109174937243729172a8327132a03240314310429792b6b285a28572838692a83240314310) = box12109_11_gram15_run32 :=
  run_from_eq row12109Orientation.signs 32 26 0x8294847342734263724363b26472b37263724372743242714310429772b66395724376b26582934140317621431095b8b8a7b296619491748692958264826372b962a852743292714231403184a043109174937243729172a8327132a03240314310429792b6b285a28572838692a83240314310 box12109_11_gram15_run0_eq (box12109_11_gram15_run32_eq)

def box12109_11_gram15 : Tree 12 := .close 58 0x8294847342734263724363b26472b37263724372743242714310429772b66395724376b26582934140317621431095b8b8a7b296619491748692958264826372b962a852743292714231403184a043109174937243729172a8327132a03240314310429792b6b285a28572838692a83240314310
private theorem box12109_11_gram15_checked : box12109_11_gram15.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box12109_11_gram15_run (by decide +kernel)

def box12109_11_gram13 : Tree 12 := .split 10 0x40314372a0414297a13242107283a25342712130 2 8 (-151119506641517) box12109_11_gram14 box12109_11_gram15
private theorem box12109_11_gram13_checked : box12109_11_gram13.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box12109_11_gram13_run box12109_11_gram13_left_eq box12109_11_gram13_right_eq box12109_11_gram14_checked box12109_11_gram15_checked

private def box12109_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram12_right.bind (run row12109Orientation.signs 11 0x72917241972142974296917472839172713292712130))).map Grid.toRows)
private def box12109_11_gram16_run0 : Option (Grid 12) := box12109_11_gram16_run0Rows.map Grid.ofRows
private theorem box12109_11_gram16_run0_eq : (box12109_11_gram12_right.bind (run row12109Orientation.signs 11 0x72917241972142974296917472839172713292712130)) = box12109_11_gram16_run0 := by decide +kernel

private theorem box12109_11_gram16_run : box12109_11_gram12_right.bind (run row12109Orientation.signs 11 0x72917241972142974296917472839172713292712130) = box12109_11_gram16_run0 :=
  box12109_11_gram16_run0_eq

def box12109_11_gram16 : Tree 12 := .close 11 0x72917241972142974296917472839172713292712130
private theorem box12109_11_gram16_checked : box12109_11_gram16.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box12109_11_gram16_run (by decide +kernel)

def box12109_11_gram12 : Tree 12 := .split 6 0x4297927192b672b6b2857283 2 3 (38652306158474) box12109_11_gram13 box12109_11_gram16
private theorem box12109_11_gram12_checked : box12109_11_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box12109_11_gram12_run box12109_11_gram12_left_eq box12109_11_gram12_right_eq box12109_11_gram13_checked box12109_11_gram16_checked

private def box12109_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram11_right.bind (run row12109Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12109_11_gram17_run0 : Option (Grid 12) := box12109_11_gram17_run0Rows.map Grid.ofRows
private theorem box12109_11_gram17_run0_eq : (box12109_11_gram11_right.bind (run row12109Orientation.signs 1 0x7283)) = box12109_11_gram17_run0 := by decide +kernel

private theorem box12109_11_gram17_run : box12109_11_gram11_right.bind (run row12109Orientation.signs 1 0x7283) = box12109_11_gram17_run0 :=
  box12109_11_gram17_run0_eq

private def box12109_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram17_run0 0 0 2 3 (38652306158474) false).map Grid.toRows)
private def box12109_11_gram17_left : Option (Grid 12) := box12109_11_gram17_leftRows.map Grid.ofRows
private theorem box12109_11_gram17_left_eq : splitChild? row12109Orientation.signs box12109_11_gram17_run0 0 0 2 3 (38652306158474) false = box12109_11_gram17_left := by decide +kernel

private def box12109_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram17_run0 0 0 2 3 (38652306158474) true).map Grid.toRows)
private def box12109_11_gram17_right : Option (Grid 12) := box12109_11_gram17_rightRows.map Grid.ofRows
private theorem box12109_11_gram17_right_eq : splitChild? row12109Orientation.signs box12109_11_gram17_run0 0 0 2 3 (38652306158474) true = box12109_11_gram17_right := by decide +kernel

private def box12109_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram17_left.bind (run row12109Orientation.signs 32 0x72647483847376b264828672437276428432b2a742b6b29692744273724374a243104296a285427364828432403143104031431084a74031b4a76497b4a274a243a24372b962a832427142a742977283a25392712130))).map Grid.toRows)
private def box12109_11_gram18_run0 : Option (Grid 12) := box12109_11_gram18_run0Rows.map Grid.ofRows
private theorem box12109_11_gram18_run0_eq : (box12109_11_gram17_left.bind (run row12109Orientation.signs 32 0x72647483847376b264828672437276428432b2a742b6b29692744273724374a243104296a285427364828432403143104031431084a74031b4a76497b4a274a243a24372b962a832427142a742977283a25392712130)) = box12109_11_gram18_run0 := by decide +kernel

private def box12109_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram18_run0.bind (run row12109Orientation.signs 11 0x72647483847376b264828672437276428432b2a742b6))).map Grid.toRows)
private def box12109_11_gram18_run32 : Option (Grid 12) := box12109_11_gram18_run32Rows.map Grid.ofRows
private theorem box12109_11_gram18_run32_eq : (box12109_11_gram18_run0.bind (run row12109Orientation.signs 11 0x72647483847376b264828672437276428432b2a742b6)) = box12109_11_gram18_run32 := by decide +kernel

private theorem box12109_11_gram18_run : box12109_11_gram17_left.bind (run row12109Orientation.signs 43 0x72647483847376b264828672437276428432b2a742b6b29692744273724374a243104296a285427364828432403143104031431084a74031b4a76497b4a274a243a24372b962a832427142a742977283a25392712130) = box12109_11_gram18_run32 :=
  run_from_eq row12109Orientation.signs 32 11 0x72647483847376b264828672437276428432b2a742b6b29692744273724374a243104296a285427364828432403143104031431084a74031b4a76497b4a274a243a24372b962a832427142a742977283a25392712130 box12109_11_gram18_run0_eq (box12109_11_gram18_run32_eq)

def box12109_11_gram18 : Tree 12 := .close 43 0x72647483847376b264828672437276428432b2a742b6b29692744273724374a243104296a285427364828432403143104031431084a74031b4a76497b4a274a243a24372b962a832427142a742977283a25392712130
private theorem box12109_11_gram18_checked : box12109_11_gram18.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box12109_11_gram18_run (by decide +kernel)

private def box12109_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram17_right.bind (run row12109Orientation.signs 18 0x724172b642966482845271324271762142a7429761949174728386929172713292712130))).map Grid.toRows)
private def box12109_11_gram19_run0 : Option (Grid 12) := box12109_11_gram19_run0Rows.map Grid.ofRows
private theorem box12109_11_gram19_run0_eq : (box12109_11_gram17_right.bind (run row12109Orientation.signs 18 0x724172b642966482845271324271762142a7429761949174728386929172713292712130)) = box12109_11_gram19_run0 := by decide +kernel

private theorem box12109_11_gram19_run : box12109_11_gram17_right.bind (run row12109Orientation.signs 18 0x724172b642966482845271324271762142a7429761949174728386929172713292712130) = box12109_11_gram19_run0 :=
  box12109_11_gram19_run0_eq

def box12109_11_gram19 : Tree 12 := .close 18 0x724172b642966482845271324271762142a7429761949174728386929172713292712130
private theorem box12109_11_gram19_checked : box12109_11_gram19.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box12109_11_gram19_run (by decide +kernel)

def box12109_11_gram17 : Tree 12 := .split 1 0x7283 2 3 (38652306158474) box12109_11_gram18 box12109_11_gram19
private theorem box12109_11_gram17_checked : box12109_11_gram17.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box12109_11_gram17_run box12109_11_gram17_left_eq box12109_11_gram17_right_eq box12109_11_gram18_checked box12109_11_gram19_checked

def box12109_11_gram11 : Tree 12 := .split 2 0x61202130 2 8 (-139699185165479) box12109_11_gram12 box12109_11_gram17
private theorem box12109_11_gram11_checked : box12109_11_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box12109_11_gram11_run box12109_11_gram11_left_eq box12109_11_gram11_right_eq box12109_11_gram12_checked box12109_11_gram17_checked

private def box12109_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram10_right.bind (run row12109Orientation.signs 24 0xb296b9a4b4a2427172b67621a9b76194b96264b9b296b9629271b296b4a29172b9629271427161204297728392712130))).map Grid.toRows)
private def box12109_11_gram20_run0 : Option (Grid 12) := box12109_11_gram20_run0Rows.map Grid.ofRows
private theorem box12109_11_gram20_run0_eq : (box12109_11_gram10_right.bind (run row12109Orientation.signs 24 0xb296b9a4b4a2427172b67621a9b76194b96264b9b296b9629271b296b4a29172b9629271427161204297728392712130)) = box12109_11_gram20_run0 := by decide +kernel

private theorem box12109_11_gram20_run : box12109_11_gram10_right.bind (run row12109Orientation.signs 24 0xb296b9a4b4a2427172b67621a9b76194b96264b9b296b9629271b296b4a29172b9629271427161204297728392712130) = box12109_11_gram20_run0 :=
  box12109_11_gram20_run0_eq

def box12109_11_gram20 : Tree 12 := .close 24 0xb296b9a4b4a2427172b67621a9b76194b96264b9b296b9629271b296b4a29172b9629271427161204297728392712130
private theorem box12109_11_gram20_checked : box12109_11_gram20.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box12109_11_gram20_run (by decide +kernel)

def box12109_11_gram10 : Tree 12 := .split 3 0x92b672b6b285 2 3 (51808641911851) box12109_11_gram11 box12109_11_gram20
private theorem box12109_11_gram10_checked : box12109_11_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box12109_11_gram10_run box12109_11_gram10_left_eq box12109_11_gram10_right_eq box12109_11_gram11_checked box12109_11_gram20_checked

def box12109_11_gram2 : Tree 12 := .split 1 0x7283 2 8 (-162539828117555) box12109_11_gram3 box12109_11_gram10
private theorem box12109_11_gram2_checked : box12109_11_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_11_gram2_run box12109_11_gram2_left_eq box12109_11_gram2_right_eq box12109_11_gram3_checked box12109_11_gram10_checked

private def box12109_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram1_right.bind (run row12109Orientation.signs 32 0x76212130321076baa6b9a9b7a6b772b6619476b26482a9729172b962845292714271823176214297b2966194728386929172b96281329271823121306120321092b672b6b2857283425382312130))).map Grid.toRows)
private def box12109_11_gram21_run0 : Option (Grid 12) := box12109_11_gram21_run0Rows.map Grid.ofRows
private theorem box12109_11_gram21_run0_eq : (box12109_11_gram1_right.bind (run row12109Orientation.signs 32 0x76212130321076baa6b9a9b7a6b772b6619476b26482a9729172b962845292714271823176214297b2966194728386929172b96281329271823121306120321092b672b6b2857283425382312130)) = box12109_11_gram21_run0 := by decide +kernel

private def box12109_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram21_run0.bind (run row12109Orientation.signs 7 0x76212130321076baa6b9a9b7a6b7))).map Grid.toRows)
private def box12109_11_gram21_run32 : Option (Grid 12) := box12109_11_gram21_run32Rows.map Grid.ofRows
private theorem box12109_11_gram21_run32_eq : (box12109_11_gram21_run0.bind (run row12109Orientation.signs 7 0x76212130321076baa6b9a9b7a6b7)) = box12109_11_gram21_run32 := by decide +kernel

private theorem box12109_11_gram21_run : box12109_11_gram1_right.bind (run row12109Orientation.signs 39 0x76212130321076baa6b9a9b7a6b772b6619476b26482a9729172b962845292714271823176214297b2966194728386929172b96281329271823121306120321092b672b6b2857283425382312130) = box12109_11_gram21_run32 :=
  run_from_eq row12109Orientation.signs 32 7 0x76212130321076baa6b9a9b7a6b772b6619476b26482a9729172b962845292714271823176214297b2966194728386929172b96281329271823121306120321092b672b6b2857283425382312130 box12109_11_gram21_run0_eq (box12109_11_gram21_run32_eq)

def box12109_11_gram21 : Tree 12 := .close 39 0x76212130321076baa6b9a9b7a6b772b6619476b26482a9729172b962845292714271823176214297b2966194728386929172b96281329271823121306120321092b672b6b2857283425382312130
private theorem box12109_11_gram21_checked : box12109_11_gram21.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box12109_11_gram21_run (by decide +kernel)

def box12109_11_gram1 : Tree 12 := .split 1 0x3280 2 3 (78121313418605) box12109_11_gram2 box12109_11_gram21
private theorem box12109_11_gram1_checked : box12109_11_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_11_gram1_run box12109_11_gram1_left_eq box12109_11_gram1_right_eq box12109_11_gram2_checked box12109_11_gram21_checked

private def box12109_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram0_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_11_gram22_run0 : Option (Grid 12) := box12109_11_gram22_run0Rows.map Grid.ofRows
private theorem box12109_11_gram22_run0_eq : (box12109_11_gram0_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_11_gram22_run0 := by decide +kernel

private theorem box12109_11_gram22_run : box12109_11_gram0_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_11_gram22_run0 :=
  box12109_11_gram22_run0_eq

private def box12109_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram22_run0 0 0 2 3 (89969325270949) false).map Grid.toRows)
private def box12109_11_gram22_left : Option (Grid 12) := box12109_11_gram22_leftRows.map Grid.ofRows
private theorem box12109_11_gram22_left_eq : splitChild? row12109Orientation.signs box12109_11_gram22_run0 0 0 2 3 (89969325270949) false = box12109_11_gram22_left := by decide +kernel

private def box12109_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram22_run0 0 0 2 3 (89969325270949) true).map Grid.toRows)
private def box12109_11_gram22_right : Option (Grid 12) := box12109_11_gram22_rightRows.map Grid.ofRows
private theorem box12109_11_gram22_right_eq : splitChild? row12109Orientation.signs box12109_11_gram22_run0 0 0 2 3 (89969325270949) true = box12109_11_gram22_right := by decide +kernel

private theorem box12109_11_gram23_run : box12109_11_gram22_left.bind (run row12109Orientation.signs 0 0x0) = box12109_11_gram22_left :=
  run_from_zero row12109Orientation.signs 0 box12109_11_gram22_left

private def box12109_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram22_left 0 0 2 8 (-71177256309251) false).map Grid.toRows)
private def box12109_11_gram23_left : Option (Grid 12) := box12109_11_gram23_leftRows.map Grid.ofRows
private theorem box12109_11_gram23_left_eq : splitChild? row12109Orientation.signs box12109_11_gram22_left 0 0 2 8 (-71177256309251) false = box12109_11_gram23_left := by decide +kernel

private def box12109_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram22_left 0 0 2 8 (-71177256309251) true).map Grid.toRows)
private def box12109_11_gram23_right : Option (Grid 12) := box12109_11_gram23_rightRows.map Grid.ofRows
private theorem box12109_11_gram23_right_eq : splitChild? row12109Orientation.signs box12109_11_gram22_left 0 0 2 8 (-71177256309251) true = box12109_11_gram23_right := by decide +kernel

private def box12109_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram23_left.bind (run row12109Orientation.signs 2 0xa2857285))).map Grid.toRows)
private def box12109_11_gram24_run0 : Option (Grid 12) := box12109_11_gram24_run0Rows.map Grid.ofRows
private theorem box12109_11_gram24_run0_eq : (box12109_11_gram23_left.bind (run row12109Orientation.signs 2 0xa2857285)) = box12109_11_gram24_run0 := by decide +kernel

private theorem box12109_11_gram24_run : box12109_11_gram23_left.bind (run row12109Orientation.signs 2 0xa2857285) = box12109_11_gram24_run0 :=
  box12109_11_gram24_run0_eq

private def box12109_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram24_run0 0 0 2 3 (57732647838023) false).map Grid.toRows)
private def box12109_11_gram24_left : Option (Grid 12) := box12109_11_gram24_leftRows.map Grid.ofRows
private theorem box12109_11_gram24_left_eq : splitChild? row12109Orientation.signs box12109_11_gram24_run0 0 0 2 3 (57732647838023) false = box12109_11_gram24_left := by decide +kernel

private def box12109_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram24_run0 0 0 2 3 (57732647838023) true).map Grid.toRows)
private def box12109_11_gram24_right : Option (Grid 12) := box12109_11_gram24_rightRows.map Grid.ofRows
private theorem box12109_11_gram24_right_eq : splitChild? row12109Orientation.signs box12109_11_gram24_run0 0 0 2 3 (57732647838023) true = box12109_11_gram24_right := by decide +kernel

private def box12109_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram24_left.bind (run row12109Orientation.signs 3 0x72a3a2532130))).map Grid.toRows)
private def box12109_11_gram25_run0 : Option (Grid 12) := box12109_11_gram25_run0Rows.map Grid.ofRows
private theorem box12109_11_gram25_run0_eq : (box12109_11_gram24_left.bind (run row12109Orientation.signs 3 0x72a3a2532130)) = box12109_11_gram25_run0 := by decide +kernel

private theorem box12109_11_gram25_run : box12109_11_gram24_left.bind (run row12109Orientation.signs 3 0x72a3a2532130) = box12109_11_gram25_run0 :=
  box12109_11_gram25_run0_eq

private def box12109_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram25_run0 0 0 2 8 (-94017899261327) false).map Grid.toRows)
private def box12109_11_gram25_left : Option (Grid 12) := box12109_11_gram25_leftRows.map Grid.ofRows
private theorem box12109_11_gram25_left_eq : splitChild? row12109Orientation.signs box12109_11_gram25_run0 0 0 2 8 (-94017899261327) false = box12109_11_gram25_left := by decide +kernel

private def box12109_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram25_run0 0 0 2 8 (-94017899261327) true).map Grid.toRows)
private def box12109_11_gram25_right : Option (Grid 12) := box12109_11_gram25_rightRows.map Grid.ofRows
private theorem box12109_11_gram25_right_eq : splitChild? row12109Orientation.signs box12109_11_gram25_run0 0 0 2 8 (-94017899261327) true = box12109_11_gram25_right := by decide +kernel

private theorem box12109_11_gram26_run : box12109_11_gram25_left.bind (run row12109Orientation.signs 0 0x0) = box12109_11_gram25_left :=
  run_from_zero row12109Orientation.signs 0 box12109_11_gram25_left

private def box12109_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram25_left 0 0 2 3 (41614309121560) false).map Grid.toRows)
private def box12109_11_gram26_left : Option (Grid 12) := box12109_11_gram26_leftRows.map Grid.ofRows
private theorem box12109_11_gram26_left_eq : splitChild? row12109Orientation.signs box12109_11_gram25_left 0 0 2 3 (41614309121560) false = box12109_11_gram26_left := by decide +kernel

private def box12109_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram25_left 0 0 2 3 (41614309121560) true).map Grid.toRows)
private def box12109_11_gram26_right : Option (Grid 12) := box12109_11_gram26_rightRows.map Grid.ofRows
private theorem box12109_11_gram26_right_eq : splitChild? row12109Orientation.signs box12109_11_gram25_left 0 0 2 3 (41614309121560) true = box12109_11_gram26_right := by decide +kernel

private def box12109_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram26_left.bind (run row12109Orientation.signs 17 0xb296b983b2839283b3829382b372937292b6b296b2859271b9a7b8a7a9877283a832))).map Grid.toRows)
private def box12109_11_gram27_run0 : Option (Grid 12) := box12109_11_gram27_run0Rows.map Grid.ofRows
private theorem box12109_11_gram27_run0_eq : (box12109_11_gram26_left.bind (run row12109Orientation.signs 17 0xb296b983b2839283b3829382b372937292b6b296b2859271b9a7b8a7a9877283a832)) = box12109_11_gram27_run0 := by decide +kernel

private theorem box12109_11_gram27_run : box12109_11_gram26_left.bind (run row12109Orientation.signs 17 0xb296b983b2839283b3829382b372937292b6b296b2859271b9a7b8a7a9877283a832) = box12109_11_gram27_run0 :=
  box12109_11_gram27_run0_eq

def box12109_11_gram27 : Tree 12 := .close 17 0xb296b983b2839283b3829382b372937292b6b296b2859271b9a7b8a7a9877283a832
private theorem box12109_11_gram27_checked : box12109_11_gram27.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box12109_11_gram27_run (by decide +kernel)

private def box12109_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram26_right.bind (run row12109Orientation.signs 8 0x74324271432142a74297728392712130))).map Grid.toRows)
private def box12109_11_gram28_run0 : Option (Grid 12) := box12109_11_gram28_run0Rows.map Grid.ofRows
private theorem box12109_11_gram28_run0_eq : (box12109_11_gram26_right.bind (run row12109Orientation.signs 8 0x74324271432142a74297728392712130)) = box12109_11_gram28_run0 := by decide +kernel

private theorem box12109_11_gram28_run : box12109_11_gram26_right.bind (run row12109Orientation.signs 8 0x74324271432142a74297728392712130) = box12109_11_gram28_run0 :=
  box12109_11_gram28_run0_eq

def box12109_11_gram28 : Tree 12 := .close 8 0x74324271432142a74297728392712130
private theorem box12109_11_gram28_checked : box12109_11_gram28.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box12109_11_gram28_run (by decide +kernel)

def box12109_11_gram26 : Tree 12 := .split 0 0x0 2 3 (41614309121560) box12109_11_gram27 box12109_11_gram28
private theorem box12109_11_gram26_checked : box12109_11_gram26.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box12109_11_gram26_run box12109_11_gram26_left_eq box12109_11_gram26_right_eq box12109_11_gram27_checked box12109_11_gram28_checked

private def box12109_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram25_right.bind (run row12109Orientation.signs 20 0xb296b283928393a2a982b382b37292b6b29672a3b283b3729271b9a7b8a7a987a387b2857283a832))).map Grid.toRows)
private def box12109_11_gram29_run0 : Option (Grid 12) := box12109_11_gram29_run0Rows.map Grid.ofRows
private theorem box12109_11_gram29_run0_eq : (box12109_11_gram25_right.bind (run row12109Orientation.signs 20 0xb296b283928393a2a982b382b37292b6b29672a3b283b3729271b9a7b8a7a987a387b2857283a832)) = box12109_11_gram29_run0 := by decide +kernel

private theorem box12109_11_gram29_run : box12109_11_gram25_right.bind (run row12109Orientation.signs 20 0xb296b283928393a2a982b382b37292b6b29672a3b283b3729271b9a7b8a7a987a387b2857283a832) = box12109_11_gram29_run0 :=
  box12109_11_gram29_run0_eq

def box12109_11_gram29 : Tree 12 := .close 20 0xb296b283928393a2a982b382b37292b6b29672a3b283b3729271b9a7b8a7a987a387b2857283a832
private theorem box12109_11_gram29_checked : box12109_11_gram29.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box12109_11_gram29_run (by decide +kernel)

def box12109_11_gram25 : Tree 12 := .split 3 0x72a3a2532130 2 8 (-94017899261327) box12109_11_gram26 box12109_11_gram29
private theorem box12109_11_gram25_checked : box12109_11_gram25.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box12109_11_gram25_run box12109_11_gram25_left_eq box12109_11_gram25_right_eq box12109_11_gram26_checked box12109_11_gram29_checked

private def box12109_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram24_right.bind (run row12109Orientation.signs 5 0x51a4a1327283a2532130))).map Grid.toRows)
private def box12109_11_gram30_run0 : Option (Grid 12) := box12109_11_gram30_run0Rows.map Grid.ofRows
private theorem box12109_11_gram30_run0_eq : (box12109_11_gram24_right.bind (run row12109Orientation.signs 5 0x51a4a1327283a2532130)) = box12109_11_gram30_run0 := by decide +kernel

private theorem box12109_11_gram30_run : box12109_11_gram24_right.bind (run row12109Orientation.signs 5 0x51a4a1327283a2532130) = box12109_11_gram30_run0 :=
  box12109_11_gram30_run0_eq

private def box12109_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram30_run0 0 0 2 8 (-94017899261327) false).map Grid.toRows)
private def box12109_11_gram30_left : Option (Grid 12) := box12109_11_gram30_leftRows.map Grid.ofRows
private theorem box12109_11_gram30_left_eq : splitChild? row12109Orientation.signs box12109_11_gram30_run0 0 0 2 8 (-94017899261327) false = box12109_11_gram30_left := by decide +kernel

private def box12109_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram30_run0 0 0 2 8 (-94017899261327) true).map Grid.toRows)
private def box12109_11_gram30_right : Option (Grid 12) := box12109_11_gram30_rightRows.map Grid.ofRows
private theorem box12109_11_gram30_right_eq : splitChild? row12109Orientation.signs box12109_11_gram30_run0 0 0 2 8 (-94017899261327) true = box12109_11_gram30_right := by decide +kernel

private def box12109_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram30_left.bind (run row12109Orientation.signs 3 0xb28572857283))).map Grid.toRows)
private def box12109_11_gram31_run0 : Option (Grid 12) := box12109_11_gram31_run0Rows.map Grid.ofRows
private theorem box12109_11_gram31_run0_eq : (box12109_11_gram30_left.bind (run row12109Orientation.signs 3 0xb28572857283)) = box12109_11_gram31_run0 := by decide +kernel

private theorem box12109_11_gram31_run : box12109_11_gram30_left.bind (run row12109Orientation.signs 3 0xb28572857283) = box12109_11_gram31_run0 :=
  box12109_11_gram31_run0_eq

private def box12109_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram31_run0 0 0 2 3 (73850986554486) false).map Grid.toRows)
private def box12109_11_gram31_left : Option (Grid 12) := box12109_11_gram31_leftRows.map Grid.ofRows
private theorem box12109_11_gram31_left_eq : splitChild? row12109Orientation.signs box12109_11_gram31_run0 0 0 2 3 (73850986554486) false = box12109_11_gram31_left := by decide +kernel

private def box12109_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram31_run0 0 0 2 3 (73850986554486) true).map Grid.toRows)
private def box12109_11_gram31_right : Option (Grid 12) := box12109_11_gram31_rightRows.map Grid.ofRows
private theorem box12109_11_gram31_right_eq : splitChild? row12109Orientation.signs box12109_11_gram31_run0 0 0 2 3 (73850986554486) true = box12109_11_gram31_right := by decide +kernel

private def box12109_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram31_left.bind (run row12109Orientation.signs 8 0x728575a9958281525132927172832130))).map Grid.toRows)
private def box12109_11_gram32_run0 : Option (Grid 12) := box12109_11_gram32_run0Rows.map Grid.ofRows
private theorem box12109_11_gram32_run0_eq : (box12109_11_gram31_left.bind (run row12109Orientation.signs 8 0x728575a9958281525132927172832130)) = box12109_11_gram32_run0 := by decide +kernel

private theorem box12109_11_gram32_run : box12109_11_gram31_left.bind (run row12109Orientation.signs 8 0x728575a9958281525132927172832130) = box12109_11_gram32_run0 :=
  box12109_11_gram32_run0_eq

private def box12109_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram32_run0 0 0 2 8 (-105438220737365) false).map Grid.toRows)
private def box12109_11_gram32_left : Option (Grid 12) := box12109_11_gram32_leftRows.map Grid.ofRows
private theorem box12109_11_gram32_left_eq : splitChild? row12109Orientation.signs box12109_11_gram32_run0 0 0 2 8 (-105438220737365) false = box12109_11_gram32_left := by decide +kernel

private def box12109_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram32_run0 0 0 2 8 (-105438220737365) true).map Grid.toRows)
private def box12109_11_gram32_right : Option (Grid 12) := box12109_11_gram32_rightRows.map Grid.ofRows
private theorem box12109_11_gram32_right_eq : splitChild? row12109Orientation.signs box12109_11_gram32_run0 0 0 2 8 (-105438220737365) true = box12109_11_gram32_right := by decide +kernel

private def box12109_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram32_left.bind (run row12109Orientation.signs 7 0x714271324271742142a742977283))).map Grid.toRows)
private def box12109_11_gram33_run0 : Option (Grid 12) := box12109_11_gram33_run0Rows.map Grid.ofRows
private theorem box12109_11_gram33_run0_eq : (box12109_11_gram32_left.bind (run row12109Orientation.signs 7 0x714271324271742142a742977283)) = box12109_11_gram33_run0 := by decide +kernel

private theorem box12109_11_gram33_run : box12109_11_gram32_left.bind (run row12109Orientation.signs 7 0x714271324271742142a742977283) = box12109_11_gram33_run0 :=
  box12109_11_gram33_run0_eq

def box12109_11_gram33 : Tree 12 := .close 7 0x714271324271742142a742977283
private theorem box12109_11_gram33_checked : box12109_11_gram33.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box12109_11_gram33_run (by decide +kernel)

private def box12109_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram32_right.bind (run row12109Orientation.signs 7 0x219892b6b9859174718395828132))).map Grid.toRows)
private def box12109_11_gram34_run0 : Option (Grid 12) := box12109_11_gram34_run0Rows.map Grid.ofRows
private theorem box12109_11_gram34_run0_eq : (box12109_11_gram32_right.bind (run row12109Orientation.signs 7 0x219892b6b9859174718395828132)) = box12109_11_gram34_run0 := by decide +kernel

private theorem box12109_11_gram34_run : box12109_11_gram32_right.bind (run row12109Orientation.signs 7 0x219892b6b9859174718395828132) = box12109_11_gram34_run0 :=
  box12109_11_gram34_run0_eq

def box12109_11_gram34 : Tree 12 := .close 7 0x219892b6b9859174718395828132
private theorem box12109_11_gram34_checked : box12109_11_gram34.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box12109_11_gram34_run (by decide +kernel)

def box12109_11_gram32 : Tree 12 := .split 8 0x728575a9958281525132927172832130 2 8 (-105438220737365) box12109_11_gram33 box12109_11_gram34
private theorem box12109_11_gram32_checked : box12109_11_gram32.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box12109_11_gram32_run box12109_11_gram32_left_eq box12109_11_gram32_right_eq box12109_11_gram33_checked box12109_11_gram34_checked

private def box12109_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram31_right.bind (run row12109Orientation.signs 18 0x4296928686b2869264828452427192b6b296b98586929582b96292714297728392712130))).map Grid.toRows)
private def box12109_11_gram35_run0 : Option (Grid 12) := box12109_11_gram35_run0Rows.map Grid.ofRows
private theorem box12109_11_gram35_run0_eq : (box12109_11_gram31_right.bind (run row12109Orientation.signs 18 0x4296928686b2869264828452427192b6b296b98586929582b96292714297728392712130)) = box12109_11_gram35_run0 := by decide +kernel

private theorem box12109_11_gram35_run : box12109_11_gram31_right.bind (run row12109Orientation.signs 18 0x4296928686b2869264828452427192b6b296b98586929582b96292714297728392712130) = box12109_11_gram35_run0 :=
  box12109_11_gram35_run0_eq

def box12109_11_gram35 : Tree 12 := .close 18 0x4296928686b2869264828452427192b6b296b98586929582b96292714297728392712130
private theorem box12109_11_gram35_checked : box12109_11_gram35.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box12109_11_gram35_run (by decide +kernel)

def box12109_11_gram31 : Tree 12 := .split 3 0xb28572857283 2 3 (73850986554486) box12109_11_gram32 box12109_11_gram35
private theorem box12109_11_gram31_checked : box12109_11_gram31.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box12109_11_gram31_run box12109_11_gram31_left_eq box12109_11_gram31_right_eq box12109_11_gram32_checked box12109_11_gram35_checked

private def box12109_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram30_right.bind (run row12109Orientation.signs 2 0xb2856582))).map Grid.toRows)
private def box12109_11_gram36_run0 : Option (Grid 12) := box12109_11_gram36_run0Rows.map Grid.ofRows
private theorem box12109_11_gram36_run0_eq : (box12109_11_gram30_right.bind (run row12109Orientation.signs 2 0xb2856582)) = box12109_11_gram36_run0 := by decide +kernel

private theorem box12109_11_gram36_run : box12109_11_gram30_right.bind (run row12109Orientation.signs 2 0xb2856582) = box12109_11_gram36_run0 :=
  box12109_11_gram36_run0_eq

private def box12109_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram36_run0 0 0 2 3 (73850986554486) false).map Grid.toRows)
private def box12109_11_gram36_left : Option (Grid 12) := box12109_11_gram36_leftRows.map Grid.ofRows
private theorem box12109_11_gram36_left_eq : splitChild? row12109Orientation.signs box12109_11_gram36_run0 0 0 2 3 (73850986554486) false = box12109_11_gram36_left := by decide +kernel

private def box12109_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram36_run0 0 0 2 3 (73850986554486) true).map Grid.toRows)
private def box12109_11_gram36_right : Option (Grid 12) := box12109_11_gram36_rightRows.map Grid.ofRows
private theorem box12109_11_gram36_right_eq : splitChild? row12109Orientation.signs box12109_11_gram36_run0 0 0 2 3 (73850986554486) true = box12109_11_gram36_right := by decide +kernel

private def box12109_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram36_left.bind (run row12109Orientation.signs 8 0x842184a742a742977283a83281329271))).map Grid.toRows)
private def box12109_11_gram37_run0 : Option (Grid 12) := box12109_11_gram37_run0Rows.map Grid.ofRows
private theorem box12109_11_gram37_run0_eq : (box12109_11_gram36_left.bind (run row12109Orientation.signs 8 0x842184a742a742977283a83281329271)) = box12109_11_gram37_run0 := by decide +kernel

private theorem box12109_11_gram37_run : box12109_11_gram36_left.bind (run row12109Orientation.signs 8 0x842184a742a742977283a83281329271) = box12109_11_gram37_run0 :=
  box12109_11_gram37_run0_eq

def box12109_11_gram37 : Tree 12 := .close 8 0x842184a742a742977283a83281329271
private theorem box12109_11_gram37_checked : box12109_11_gram37.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box12109_11_gram37_run (by decide +kernel)

private def box12109_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram36_right.bind (run row12109Orientation.signs 17 0x3210219892b6b9859582916292616194917471839182618261528132513292712130))).map Grid.toRows)
private def box12109_11_gram38_run0 : Option (Grid 12) := box12109_11_gram38_run0Rows.map Grid.ofRows
private theorem box12109_11_gram38_run0_eq : (box12109_11_gram36_right.bind (run row12109Orientation.signs 17 0x3210219892b6b9859582916292616194917471839182618261528132513292712130)) = box12109_11_gram38_run0 := by decide +kernel

private theorem box12109_11_gram38_run : box12109_11_gram36_right.bind (run row12109Orientation.signs 17 0x3210219892b6b9859582916292616194917471839182618261528132513292712130) = box12109_11_gram38_run0 :=
  box12109_11_gram38_run0_eq

def box12109_11_gram38 : Tree 12 := .close 17 0x3210219892b6b9859582916292616194917471839182618261528132513292712130
private theorem box12109_11_gram38_checked : box12109_11_gram38.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box12109_11_gram38_run (by decide +kernel)

def box12109_11_gram36 : Tree 12 := .split 2 0xb2856582 2 3 (73850986554486) box12109_11_gram37 box12109_11_gram38
private theorem box12109_11_gram36_checked : box12109_11_gram36.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box12109_11_gram36_run box12109_11_gram36_left_eq box12109_11_gram36_right_eq box12109_11_gram37_checked box12109_11_gram38_checked

def box12109_11_gram30 : Tree 12 := .split 5 0x51a4a1327283a2532130 2 8 (-94017899261327) box12109_11_gram31 box12109_11_gram36
private theorem box12109_11_gram30_checked : box12109_11_gram30.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box12109_11_gram30_run box12109_11_gram30_left_eq box12109_11_gram30_right_eq box12109_11_gram31_checked box12109_11_gram36_checked

def box12109_11_gram24 : Tree 12 := .split 2 0xa2857285 2 3 (57732647838023) box12109_11_gram25 box12109_11_gram30
private theorem box12109_11_gram24_checked : box12109_11_gram24.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box12109_11_gram24_run box12109_11_gram24_left_eq box12109_11_gram24_right_eq box12109_11_gram25_checked box12109_11_gram30_checked

private def box12109_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram23_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_11_gram39_run0 : Option (Grid 12) := box12109_11_gram39_run0Rows.map Grid.ofRows
private theorem box12109_11_gram39_run0_eq : (box12109_11_gram23_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_11_gram39_run0 := by decide +kernel

private theorem box12109_11_gram39_run : box12109_11_gram23_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_11_gram39_run0 :=
  box12109_11_gram39_run0_eq

private def box12109_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram39_run0 0 0 2 3 (57732647838023) false).map Grid.toRows)
private def box12109_11_gram39_left : Option (Grid 12) := box12109_11_gram39_leftRows.map Grid.ofRows
private theorem box12109_11_gram39_left_eq : splitChild? row12109Orientation.signs box12109_11_gram39_run0 0 0 2 3 (57732647838023) false = box12109_11_gram39_left := by decide +kernel

private def box12109_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram39_run0 0 0 2 3 (57732647838023) true).map Grid.toRows)
private def box12109_11_gram39_right : Option (Grid 12) := box12109_11_gram39_rightRows.map Grid.ofRows
private theorem box12109_11_gram39_right_eq : splitChild? row12109Orientation.signs box12109_11_gram39_run0 0 0 2 3 (57732647838023) true = box12109_11_gram39_right := by decide +kernel

private def box12109_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram39_left.bind (run row12109Orientation.signs 11 0x329892b6b283b3a893a8b9a7b8a7a987a387a832a253))).map Grid.toRows)
private def box12109_11_gram40_run0 : Option (Grid 12) := box12109_11_gram40_run0Rows.map Grid.ofRows
private theorem box12109_11_gram40_run0_eq : (box12109_11_gram39_left.bind (run row12109Orientation.signs 11 0x329892b6b283b3a893a8b9a7b8a7a987a387a832a253)) = box12109_11_gram40_run0 := by decide +kernel

private theorem box12109_11_gram40_run : box12109_11_gram39_left.bind (run row12109Orientation.signs 11 0x329892b6b283b3a893a8b9a7b8a7a987a387a832a253) = box12109_11_gram40_run0 :=
  box12109_11_gram40_run0_eq

def box12109_11_gram40 : Tree 12 := .close 11 0x329892b6b283b3a893a8b9a7b8a7a987a387a832a253
private theorem box12109_11_gram40_checked : box12109_11_gram40.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box12109_11_gram40_run (by decide +kernel)

private def box12109_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram39_right.bind (run row12109Orientation.signs 13 0x43214297428572834381728192718421421072a3813272302130))).map Grid.toRows)
private def box12109_11_gram41_run0 : Option (Grid 12) := box12109_11_gram41_run0Rows.map Grid.ofRows
private theorem box12109_11_gram41_run0_eq : (box12109_11_gram39_right.bind (run row12109Orientation.signs 13 0x43214297428572834381728192718421421072a3813272302130)) = box12109_11_gram41_run0 := by decide +kernel

private theorem box12109_11_gram41_run : box12109_11_gram39_right.bind (run row12109Orientation.signs 13 0x43214297428572834381728192718421421072a3813272302130) = box12109_11_gram41_run0 :=
  box12109_11_gram41_run0_eq

def box12109_11_gram41 : Tree 12 := .close 13 0x43214297428572834381728192718421421072a3813272302130
private theorem box12109_11_gram41_checked : box12109_11_gram41.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box12109_11_gram41_run (by decide +kernel)

def box12109_11_gram39 : Tree 12 := .split 1 0x4285 2 3 (57732647838023) box12109_11_gram40 box12109_11_gram41
private theorem box12109_11_gram39_checked : box12109_11_gram39.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box12109_11_gram39_run box12109_11_gram39_left_eq box12109_11_gram39_right_eq box12109_11_gram40_checked box12109_11_gram41_checked

def box12109_11_gram23 : Tree 12 := .split 0 0x0 2 8 (-71177256309251) box12109_11_gram24 box12109_11_gram39
private theorem box12109_11_gram23_checked : box12109_11_gram23.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box12109_11_gram23_run box12109_11_gram23_left_eq box12109_11_gram23_right_eq box12109_11_gram24_checked box12109_11_gram39_checked

private def box12109_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram22_right.bind (run row12109Orientation.signs 10 0x3210213042103210213032102130321072302130))).map Grid.toRows)
private def box12109_11_gram42_run0 : Option (Grid 12) := box12109_11_gram42_run0Rows.map Grid.ofRows
private theorem box12109_11_gram42_run0_eq : (box12109_11_gram22_right.bind (run row12109Orientation.signs 10 0x3210213042103210213032102130321072302130)) = box12109_11_gram42_run0 := by decide +kernel

private theorem box12109_11_gram42_run : box12109_11_gram22_right.bind (run row12109Orientation.signs 10 0x3210213042103210213032102130321072302130) = box12109_11_gram42_run0 :=
  box12109_11_gram42_run0_eq

private def box12109_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram42_run0 0 0 2 8 (-71177256309251) false).map Grid.toRows)
private def box12109_11_gram42_left : Option (Grid 12) := box12109_11_gram42_leftRows.map Grid.ofRows
private theorem box12109_11_gram42_left_eq : splitChild? row12109Orientation.signs box12109_11_gram42_run0 0 0 2 8 (-71177256309251) false = box12109_11_gram42_left := by decide +kernel

private def box12109_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram42_run0 0 0 2 8 (-71177256309251) true).map Grid.toRows)
private def box12109_11_gram42_right : Option (Grid 12) := box12109_11_gram42_rightRows.map Grid.ofRows
private theorem box12109_11_gram42_right_eq : splitChild? row12109Orientation.signs box12109_11_gram42_run0 0 0 2 8 (-71177256309251) true = box12109_11_gram42_right := by decide +kernel

private def box12109_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram42_left.bind (run row12109Orientation.signs 7 0xb962b296b962b2969271b2857283))).map Grid.toRows)
private def box12109_11_gram43_run0 : Option (Grid 12) := box12109_11_gram43_run0Rows.map Grid.ofRows
private theorem box12109_11_gram43_run0_eq : (box12109_11_gram42_left.bind (run row12109Orientation.signs 7 0xb962b296b962b2969271b2857283)) = box12109_11_gram43_run0 := by decide +kernel

private theorem box12109_11_gram43_run : box12109_11_gram42_left.bind (run row12109Orientation.signs 7 0xb962b296b962b2969271b2857283) = box12109_11_gram43_run0 :=
  box12109_11_gram43_run0_eq

private def box12109_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram43_run0 0 0 2 8 (-94017899261327) false).map Grid.toRows)
private def box12109_11_gram43_left : Option (Grid 12) := box12109_11_gram43_leftRows.map Grid.ofRows
private theorem box12109_11_gram43_left_eq : splitChild? row12109Orientation.signs box12109_11_gram43_run0 0 0 2 8 (-94017899261327) false = box12109_11_gram43_left := by decide +kernel

private def box12109_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_11_gram43_run0 0 0 2 8 (-94017899261327) true).map Grid.toRows)
private def box12109_11_gram43_right : Option (Grid 12) := box12109_11_gram43_rightRows.map Grid.ofRows
private theorem box12109_11_gram43_right_eq : splitChild? row12109Orientation.signs box12109_11_gram43_run0 0 0 2 8 (-94017899261327) true = box12109_11_gram43_right := by decide +kernel

private def box12109_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram43_left.bind (run row12109Orientation.signs 6 0x92b6b98595829271b2857283))).map Grid.toRows)
private def box12109_11_gram44_run0 : Option (Grid 12) := box12109_11_gram44_run0Rows.map Grid.ofRows
private theorem box12109_11_gram44_run0_eq : (box12109_11_gram43_left.bind (run row12109Orientation.signs 6 0x92b6b98595829271b2857283)) = box12109_11_gram44_run0 := by decide +kernel

private theorem box12109_11_gram44_run : box12109_11_gram43_left.bind (run row12109Orientation.signs 6 0x92b6b98595829271b2857283) = box12109_11_gram44_run0 :=
  box12109_11_gram44_run0_eq

def box12109_11_gram44 : Tree 12 := .close 6 0x92b6b98595829271b2857283
private theorem box12109_11_gram44_checked : box12109_11_gram44.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box12109_11_gram44_run (by decide +kernel)

private def box12109_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram43_right.bind (run row12109Orientation.signs 16 0x21b7b296b194b9829182b4729172b9627132729192b6b296b985428595828132))).map Grid.toRows)
private def box12109_11_gram45_run0 : Option (Grid 12) := box12109_11_gram45_run0Rows.map Grid.ofRows
private theorem box12109_11_gram45_run0_eq : (box12109_11_gram43_right.bind (run row12109Orientation.signs 16 0x21b7b296b194b9829182b4729172b9627132729192b6b296b985428595828132)) = box12109_11_gram45_run0 := by decide +kernel

private theorem box12109_11_gram45_run : box12109_11_gram43_right.bind (run row12109Orientation.signs 16 0x21b7b296b194b9829182b4729172b9627132729192b6b296b985428595828132) = box12109_11_gram45_run0 :=
  box12109_11_gram45_run0_eq

def box12109_11_gram45 : Tree 12 := .close 16 0x21b7b296b194b9829182b4729172b9627132729192b6b296b985428595828132
private theorem box12109_11_gram45_checked : box12109_11_gram45.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box12109_11_gram45_run (by decide +kernel)

def box12109_11_gram43 : Tree 12 := .split 7 0xb962b296b962b2969271b2857283 2 8 (-94017899261327) box12109_11_gram44 box12109_11_gram45
private theorem box12109_11_gram43_checked : box12109_11_gram43.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box12109_11_gram43_run box12109_11_gram43_left_eq box12109_11_gram43_right_eq box12109_11_gram44_checked box12109_11_gram45_checked

private def box12109_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_11_gram42_right.bind (run row12109Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12109_11_gram46_run0 : Option (Grid 12) := box12109_11_gram46_run0Rows.map Grid.ofRows
private theorem box12109_11_gram46_run0_eq : (box12109_11_gram42_right.bind (run row12109Orientation.signs 8 0x80418431403184214321402142858132)) = box12109_11_gram46_run0 := by decide +kernel

private theorem box12109_11_gram46_run : box12109_11_gram42_right.bind (run row12109Orientation.signs 8 0x80418431403184214321402142858132) = box12109_11_gram46_run0 :=
  box12109_11_gram46_run0_eq

def box12109_11_gram46 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12109_11_gram46_checked : box12109_11_gram46.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box12109_11_gram46_run (by decide +kernel)

def box12109_11_gram42 : Tree 12 := .split 10 0x3210213042103210213032102130321072302130 2 8 (-71177256309251) box12109_11_gram43 box12109_11_gram46
private theorem box12109_11_gram42_checked : box12109_11_gram42.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box12109_11_gram42_run box12109_11_gram42_left_eq box12109_11_gram42_right_eq box12109_11_gram43_checked box12109_11_gram46_checked

def box12109_11_gram22 : Tree 12 := .split 1 0x4285 2 3 (89969325270949) box12109_11_gram23 box12109_11_gram42
private theorem box12109_11_gram22_checked : box12109_11_gram22.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_11_gram22_run box12109_11_gram22_left_eq box12109_11_gram22_right_eq box12109_11_gram23_checked box12109_11_gram42_checked

def box12109_11_gram0 : Tree 12 := .split 7 0x403175b8a8976497a8b591744371 2 8 (-116858542213403) box12109_11_gram1 box12109_11_gram22
private theorem box12109_11_gram0_checked : box12109_11_gram0.checkToFrom row12109Orientation.signs (fun _ => false) box12109_11_start = true :=
  Tree.checkToFrom_split_eq box12109_11_gram0_run box12109_11_gram0_left_eq box12109_11_gram0_right_eq box12109_11_gram1_checked box12109_11_gram22_checked

def box12109_11 : CoherenceTree 12 := .box box12109_11_gram0

theorem box12109_11_checked : box12109_11.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12109Pattern) (s := row12109Orientation.signs) (cuts := row12109Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12109_11_gram0)
    box12109_11_start_eq box12109_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
