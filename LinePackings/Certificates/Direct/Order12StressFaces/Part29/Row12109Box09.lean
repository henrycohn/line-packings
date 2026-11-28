module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12109 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12109_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12109Pattern row12109Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12109_9_start : Option (Grid 12) := box12109_9_startRows.map Grid.ofRows
private theorem box12109_9_start_eq : (some (angleStart row12109Pattern row12109Cuts (207112806300908, 207482242207841))) = box12109_9_start := by decide +kernel

private def box12109_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_start.bind (run row12109Orientation.signs 5 0x321075b86497a8b59174))).map Grid.toRows)
private def box12109_9_gram0_run0 : Option (Grid 12) := box12109_9_gram0_run0Rows.map Grid.ofRows
private theorem box12109_9_gram0_run0_eq : (box12109_9_start.bind (run row12109Orientation.signs 5 0x321075b86497a8b59174)) = box12109_9_gram0_run0 := by decide +kernel

private theorem box12109_9_gram0_run : box12109_9_start.bind (run row12109Orientation.signs 5 0x321075b86497a8b59174) = box12109_9_gram0_run0 :=
  box12109_9_gram0_run0_eq

private def box12109_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram0_run0 0 0 2 8 (-115399824534878) false).map Grid.toRows)
private def box12109_9_gram0_left : Option (Grid 12) := box12109_9_gram0_leftRows.map Grid.ofRows
private theorem box12109_9_gram0_left_eq : splitChild? row12109Orientation.signs box12109_9_gram0_run0 0 0 2 8 (-115399824534878) false = box12109_9_gram0_left := by decide +kernel

private def box12109_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram0_run0 0 0 2 8 (-115399824534878) true).map Grid.toRows)
private def box12109_9_gram0_right : Option (Grid 12) := box12109_9_gram0_rightRows.map Grid.ofRows
private theorem box12109_9_gram0_right_eq : splitChild? row12109Orientation.signs box12109_9_gram0_run0 0 0 2 8 (-115399824534878) true = box12109_9_gram0_right := by decide +kernel

private def box12109_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram0_left.bind (run row12109Orientation.signs 2 0xa2853280))).map Grid.toRows)
private def box12109_9_gram1_run0 : Option (Grid 12) := box12109_9_gram1_run0Rows.map Grid.ofRows
private theorem box12109_9_gram1_run0_eq : (box12109_9_gram0_left.bind (run row12109Orientation.signs 2 0xa2853280)) = box12109_9_gram1_run0 := by decide +kernel

private theorem box12109_9_gram1_run : box12109_9_gram0_left.bind (run row12109Orientation.signs 2 0xa2853280) = box12109_9_gram1_run0 :=
  box12109_9_gram1_run0_eq

private def box12109_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram1_run0 0 0 2 3 (78100499458383) false).map Grid.toRows)
private def box12109_9_gram1_left : Option (Grid 12) := box12109_9_gram1_leftRows.map Grid.ofRows
private theorem box12109_9_gram1_left_eq : splitChild? row12109Orientation.signs box12109_9_gram1_run0 0 0 2 3 (78100499458383) false = box12109_9_gram1_left := by decide +kernel

private def box12109_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram1_run0 0 0 2 3 (78100499458383) true).map Grid.toRows)
private def box12109_9_gram1_right : Option (Grid 12) := box12109_9_gram1_rightRows.map Grid.ofRows
private theorem box12109_9_gram1_right_eq : splitChild? row12109Orientation.signs box12109_9_gram1_run0 0 0 2 3 (78100499458383) true = box12109_9_gram1_right := by decide +kernel

private def box12109_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram1_left.bind (run row12109Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12109_9_gram2_run0 : Option (Grid 12) := box12109_9_gram2_run0Rows.map Grid.ofRows
private theorem box12109_9_gram2_run0_eq : (box12109_9_gram1_left.bind (run row12109Orientation.signs 1 0x7283)) = box12109_9_gram2_run0 := by decide +kernel

private theorem box12109_9_gram2_run : box12109_9_gram1_left.bind (run row12109Orientation.signs 1 0x7283) = box12109_9_gram2_run0 :=
  box12109_9_gram2_run0_eq

private def box12109_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram2_run0 0 0 2 8 (-161441033371360) false).map Grid.toRows)
private def box12109_9_gram2_left : Option (Grid 12) := box12109_9_gram2_leftRows.map Grid.ofRows
private theorem box12109_9_gram2_left_eq : splitChild? row12109Orientation.signs box12109_9_gram2_run0 0 0 2 8 (-161441033371360) false = box12109_9_gram2_left := by decide +kernel

private def box12109_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram2_run0 0 0 2 8 (-161441033371360) true).map Grid.toRows)
private def box12109_9_gram2_right : Option (Grid 12) := box12109_9_gram2_rightRows.map Grid.ofRows
private theorem box12109_9_gram2_right_eq : splitChild? row12109Orientation.signs box12109_9_gram2_run0 0 0 2 8 (-161441033371360) true = box12109_9_gram2_right := by decide +kernel

private theorem box12109_9_gram3_run : box12109_9_gram2_left.bind (run row12109Orientation.signs 0 0x0) = box12109_9_gram2_left :=
  run_from_zero row12109Orientation.signs 0 box12109_9_gram2_left

private def box12109_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram2_left 0 0 2 3 (48022274474584) false).map Grid.toRows)
private def box12109_9_gram3_left : Option (Grid 12) := box12109_9_gram3_leftRows.map Grid.ofRows
private theorem box12109_9_gram3_left_eq : splitChild? row12109Orientation.signs box12109_9_gram2_left 0 0 2 3 (48022274474584) false = box12109_9_gram3_left := by decide +kernel

private def box12109_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram2_left 0 0 2 3 (48022274474584) true).map Grid.toRows)
private def box12109_9_gram3_right : Option (Grid 12) := box12109_9_gram3_rightRows.map Grid.ofRows
private theorem box12109_9_gram3_right_eq : splitChild? row12109Orientation.signs box12109_9_gram2_left 0 0 2 3 (48022274474584) true = box12109_9_gram3_right := by decide +kernel

private def box12109_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram3_left.bind (run row12109Orientation.signs 5 0x51a2a1327283a2532130))).map Grid.toRows)
private def box12109_9_gram4_run0 : Option (Grid 12) := box12109_9_gram4_run0Rows.map Grid.ofRows
private theorem box12109_9_gram4_run0_eq : (box12109_9_gram3_left.bind (run row12109Orientation.signs 5 0x51a2a1327283a2532130)) = box12109_9_gram4_run0 := by decide +kernel

private theorem box12109_9_gram4_run : box12109_9_gram3_left.bind (run row12109Orientation.signs 5 0x51a2a1327283a2532130) = box12109_9_gram4_run0 :=
  box12109_9_gram4_run0_eq

private def box12109_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram4_run0 0 0 2 8 (-184461637789601) false).map Grid.toRows)
private def box12109_9_gram4_left : Option (Grid 12) := box12109_9_gram4_leftRows.map Grid.ofRows
private theorem box12109_9_gram4_left_eq : splitChild? row12109Orientation.signs box12109_9_gram4_run0 0 0 2 8 (-184461637789601) false = box12109_9_gram4_left := by decide +kernel

private def box12109_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram4_run0 0 0 2 8 (-184461637789601) true).map Grid.toRows)
private def box12109_9_gram4_right : Option (Grid 12) := box12109_9_gram4_rightRows.map Grid.ofRows
private theorem box12109_9_gram4_right_eq : splitChild? row12109Orientation.signs box12109_9_gram4_run0 0 0 2 8 (-184461637789601) true = box12109_9_gram4_right := by decide +kernel

private def box12109_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram4_left.bind (run row12109Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12109_9_gram5_run0 : Option (Grid 12) := box12109_9_gram5_run0Rows.map Grid.ofRows
private theorem box12109_9_gram5_run0_eq : (box12109_9_gram4_left.bind (run row12109Orientation.signs 1 0x8120)) = box12109_9_gram5_run0 := by decide +kernel

private theorem box12109_9_gram5_run : box12109_9_gram4_left.bind (run row12109Orientation.signs 1 0x8120) = box12109_9_gram5_run0 :=
  box12109_9_gram5_run0_eq

def box12109_9_gram5 : Tree 12 := .close 1 0x8120
private theorem box12109_9_gram5_checked : box12109_9_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box12109_9_gram5_run (by decide +kernel)

private def box12109_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram4_right.bind (run row12109Orientation.signs 11 0xb276a25376b2b2769582a3729172927192b672b6b285))).map Grid.toRows)
private def box12109_9_gram6_run0 : Option (Grid 12) := box12109_9_gram6_run0Rows.map Grid.ofRows
private theorem box12109_9_gram6_run0_eq : (box12109_9_gram4_right.bind (run row12109Orientation.signs 11 0xb276a25376b2b2769582a3729172927192b672b6b285)) = box12109_9_gram6_run0 := by decide +kernel

private theorem box12109_9_gram6_run : box12109_9_gram4_right.bind (run row12109Orientation.signs 11 0xb276a25376b2b2769582a3729172927192b672b6b285) = box12109_9_gram6_run0 :=
  box12109_9_gram6_run0_eq

private def box12109_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram6_run0 0 0 2 3 (35669840668249) false).map Grid.toRows)
private def box12109_9_gram6_left : Option (Grid 12) := box12109_9_gram6_leftRows.map Grid.ofRows
private theorem box12109_9_gram6_left_eq : splitChild? row12109Orientation.signs box12109_9_gram6_run0 0 0 2 3 (35669840668249) false = box12109_9_gram6_left := by decide +kernel

private def box12109_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram6_run0 0 0 2 3 (35669840668249) true).map Grid.toRows)
private def box12109_9_gram6_right : Option (Grid 12) := box12109_9_gram6_rightRows.map Grid.ofRows
private theorem box12109_9_gram6_right_eq : splitChild? row12109Orientation.signs box12109_9_gram6_run0 0 0 2 3 (35669840668249) true = box12109_9_gram6_right := by decide +kernel

private def box12109_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram6_left.bind (run row12109Orientation.signs 32 0xb196619591a4619461b2659295626152b132a132b971927151ba64b995b8a9b7b3a7b1a7b197b195b1a491a4a194b4a26582a3729172b962a13271329271427195b8a9b74297b27691747283a253a372b9627132513292712130))).map Grid.toRows)
private def box12109_9_gram7_run0 : Option (Grid 12) := box12109_9_gram7_run0Rows.map Grid.ofRows
private theorem box12109_9_gram7_run0_eq : (box12109_9_gram6_left.bind (run row12109Orientation.signs 32 0xb196619591a4619461b2659295626152b132a132b971927151ba64b995b8a9b7b3a7b1a7b197b195b1a491a4a194b4a26582a3729172b962a13271329271427195b8a9b74297b27691747283a253a372b9627132513292712130)) = box12109_9_gram7_run0 := by decide +kernel

private def box12109_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram7_run0.bind (run row12109Orientation.signs 13 0xb196619591a4619461b2659295626152b132a132b971927151ba))).map Grid.toRows)
private def box12109_9_gram7_run32 : Option (Grid 12) := box12109_9_gram7_run32Rows.map Grid.ofRows
private theorem box12109_9_gram7_run32_eq : (box12109_9_gram7_run0.bind (run row12109Orientation.signs 13 0xb196619591a4619461b2659295626152b132a132b971927151ba)) = box12109_9_gram7_run32 := by decide +kernel

private theorem box12109_9_gram7_run : box12109_9_gram6_left.bind (run row12109Orientation.signs 45 0xb196619591a4619461b2659295626152b132a132b971927151ba64b995b8a9b7b3a7b1a7b197b195b1a491a4a194b4a26582a3729172b962a13271329271427195b8a9b74297b27691747283a253a372b9627132513292712130) = box12109_9_gram7_run32 :=
  run_from_eq row12109Orientation.signs 32 13 0xb196619591a4619461b2659295626152b132a132b971927151ba64b995b8a9b7b3a7b1a7b197b195b1a491a4a194b4a26582a3729172b962a13271329271427195b8a9b74297b27691747283a253a372b9627132513292712130 box12109_9_gram7_run0_eq (box12109_9_gram7_run32_eq)

def box12109_9_gram7 : Tree 12 := .close 45 0xb196619591a4619461b2659295626152b132a132b971927151ba64b995b8a9b7b3a7b1a7b197b195b1a491a4a194b4a26582a3729172b962a13271329271427195b8a9b74297b27691747283a253a372b9627132513292712130
private theorem box12109_9_gram7_checked : box12109_9_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box12109_9_gram7_run (by decide +kernel)

private def box12109_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram6_right.bind (run row12109Orientation.signs 5 0x72b67283769292712130))).map Grid.toRows)
private def box12109_9_gram8_run0 : Option (Grid 12) := box12109_9_gram8_run0Rows.map Grid.ofRows
private theorem box12109_9_gram8_run0_eq : (box12109_9_gram6_right.bind (run row12109Orientation.signs 5 0x72b67283769292712130)) = box12109_9_gram8_run0 := by decide +kernel

private theorem box12109_9_gram8_run : box12109_9_gram6_right.bind (run row12109Orientation.signs 5 0x72b67283769292712130) = box12109_9_gram8_run0 :=
  box12109_9_gram8_run0_eq

def box12109_9_gram8 : Tree 12 := .close 5 0x72b67283769292712130
private theorem box12109_9_gram8_checked : box12109_9_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box12109_9_gram8_run (by decide +kernel)

def box12109_9_gram6 : Tree 12 := .split 11 0xb276a25376b2b2769582a3729172927192b672b6b285 2 3 (35669840668249) box12109_9_gram7 box12109_9_gram8
private theorem box12109_9_gram6_checked : box12109_9_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box12109_9_gram6_run box12109_9_gram6_left_eq box12109_9_gram6_right_eq box12109_9_gram7_checked box12109_9_gram8_checked

def box12109_9_gram4 : Tree 12 := .split 5 0x51a2a1327283a2532130 2 8 (-184461637789601) box12109_9_gram5 box12109_9_gram6
private theorem box12109_9_gram4_checked : box12109_9_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box12109_9_gram4_run box12109_9_gram4_left_eq box12109_9_gram4_right_eq box12109_9_gram5_checked box12109_9_gram6_checked

private def box12109_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram3_right.bind (run row12109Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12109_9_gram9_run0 : Option (Grid 12) := box12109_9_gram9_run0Rows.map Grid.ofRows
private theorem box12109_9_gram9_run0_eq : (box12109_9_gram3_right.bind (run row12109Orientation.signs 1 0x8032)) = box12109_9_gram9_run0 := by decide +kernel

private theorem box12109_9_gram9_run : box12109_9_gram3_right.bind (run row12109Orientation.signs 1 0x8032) = box12109_9_gram9_run0 :=
  box12109_9_gram9_run0_eq

def box12109_9_gram9 : Tree 12 := .close 1 0x8032
private theorem box12109_9_gram9_checked : box12109_9_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box12109_9_gram9_run (by decide +kernel)

def box12109_9_gram3 : Tree 12 := .split 0 0x0 2 3 (48022274474584) box12109_9_gram4 box12109_9_gram9
private theorem box12109_9_gram3_checked : box12109_9_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box12109_9_gram3_run box12109_9_gram3_left_eq box12109_9_gram3_right_eq box12109_9_gram4_checked box12109_9_gram9_checked

private def box12109_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285))).map Grid.toRows)
private def box12109_9_gram10_run0 : Option (Grid 12) := box12109_9_gram10_run0Rows.map Grid.ofRows
private theorem box12109_9_gram10_run0_eq : (box12109_9_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285)) = box12109_9_gram10_run0 := by decide +kernel

private theorem box12109_9_gram10_run : box12109_9_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285) = box12109_9_gram10_run0 :=
  box12109_9_gram10_run0_eq

private def box12109_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram10_run0 0 0 2 3 (50708953160148) false).map Grid.toRows)
private def box12109_9_gram10_left : Option (Grid 12) := box12109_9_gram10_leftRows.map Grid.ofRows
private theorem box12109_9_gram10_left_eq : splitChild? row12109Orientation.signs box12109_9_gram10_run0 0 0 2 3 (50708953160148) false = box12109_9_gram10_left := by decide +kernel

private def box12109_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram10_run0 0 0 2 3 (50708953160148) true).map Grid.toRows)
private def box12109_9_gram10_right : Option (Grid 12) := box12109_9_gram10_rightRows.map Grid.ofRows
private theorem box12109_9_gram10_right_eq : splitChild? row12109Orientation.signs box12109_9_gram10_run0 0 0 2 3 (50708953160148) true = box12109_9_gram10_right := by decide +kernel

private def box12109_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram10_left.bind (run row12109Orientation.signs 4 0x92717283a2532130))).map Grid.toRows)
private def box12109_9_gram11_run0 : Option (Grid 12) := box12109_9_gram11_run0Rows.map Grid.ofRows
private theorem box12109_9_gram11_run0_eq : (box12109_9_gram10_left.bind (run row12109Orientation.signs 4 0x92717283a2532130)) = box12109_9_gram11_run0 := by decide +kernel

private theorem box12109_9_gram11_run : box12109_9_gram10_left.bind (run row12109Orientation.signs 4 0x92717283a2532130) = box12109_9_gram11_run0 :=
  box12109_9_gram11_run0_eq

private def box12109_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram11_run0 0 0 2 8 (-138420428953119) false).map Grid.toRows)
private def box12109_9_gram11_left : Option (Grid 12) := box12109_9_gram11_leftRows.map Grid.ofRows
private theorem box12109_9_gram11_left_eq : splitChild? row12109Orientation.signs box12109_9_gram11_run0 0 0 2 8 (-138420428953119) false = box12109_9_gram11_left := by decide +kernel

private def box12109_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram11_run0 0 0 2 8 (-138420428953119) true).map Grid.toRows)
private def box12109_9_gram11_right : Option (Grid 12) := box12109_9_gram11_rightRows.map Grid.ofRows
private theorem box12109_9_gram11_right_eq : splitChild? row12109Orientation.signs box12109_9_gram11_run0 0 0 2 8 (-138420428953119) true = box12109_9_gram11_right := by decide +kernel

private def box12109_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram11_left.bind (run row12109Orientation.signs 12 0x4372a9b74297429643a2b9629271429792b672b6b2857283))).map Grid.toRows)
private def box12109_9_gram12_run0 : Option (Grid 12) := box12109_9_gram12_run0Rows.map Grid.ofRows
private theorem box12109_9_gram12_run0_eq : (box12109_9_gram11_left.bind (run row12109Orientation.signs 12 0x4372a9b74297429643a2b9629271429792b672b6b2857283)) = box12109_9_gram12_run0 := by decide +kernel

private theorem box12109_9_gram12_run : box12109_9_gram11_left.bind (run row12109Orientation.signs 12 0x4372a9b74297429643a2b9629271429792b672b6b2857283) = box12109_9_gram12_run0 :=
  box12109_9_gram12_run0_eq

private def box12109_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram12_run0 0 0 2 3 (37013180011031) false).map Grid.toRows)
private def box12109_9_gram12_left : Option (Grid 12) := box12109_9_gram12_leftRows.map Grid.ofRows
private theorem box12109_9_gram12_left_eq : splitChild? row12109Orientation.signs box12109_9_gram12_run0 0 0 2 3 (37013180011031) false = box12109_9_gram12_left := by decide +kernel

private def box12109_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram12_run0 0 0 2 3 (37013180011031) true).map Grid.toRows)
private def box12109_9_gram12_right : Option (Grid 12) := box12109_9_gram12_rightRows.map Grid.ofRows
private theorem box12109_9_gram12_right_eq : splitChild? row12109Orientation.signs box12109_9_gram12_run0 0 0 2 3 (37013180011031) true = box12109_9_gram12_right := by decide +kernel

private def box12109_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram12_left.bind (run row12109Orientation.signs 21 0xb296b9a4b4a292714231a9b791a44372b96292714271a9b74297b29691a472839172b962a13292712130))).map Grid.toRows)
private def box12109_9_gram13_run0 : Option (Grid 12) := box12109_9_gram13_run0Rows.map Grid.ofRows
private theorem box12109_9_gram13_run0_eq : (box12109_9_gram12_left.bind (run row12109Orientation.signs 21 0xb296b9a4b4a292714231a9b791a44372b96292714271a9b74297b29691a472839172b962a13292712130)) = box12109_9_gram13_run0 := by decide +kernel

private theorem box12109_9_gram13_run : box12109_9_gram12_left.bind (run row12109Orientation.signs 21 0xb296b9a4b4a292714231a9b791a44372b96292714271a9b74297b29691a472839172b962a13292712130) = box12109_9_gram13_run0 :=
  box12109_9_gram13_run0_eq

def box12109_9_gram13 : Tree 12 := .close 21 0xb296b9a4b4a292714231a9b791a44372b96292714271a9b74297b29691a472839172b962a13292712130
private theorem box12109_9_gram13_checked : box12109_9_gram13.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box12109_9_gram13_run (by decide +kernel)

private def box12109_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram12_right.bind (run row12109Orientation.signs 5 0x74327291423143212130))).map Grid.toRows)
private def box12109_9_gram14_run0 : Option (Grid 12) := box12109_9_gram14_run0Rows.map Grid.ofRows
private theorem box12109_9_gram14_run0_eq : (box12109_9_gram12_right.bind (run row12109Orientation.signs 5 0x74327291423143212130)) = box12109_9_gram14_run0 := by decide +kernel

private theorem box12109_9_gram14_run : box12109_9_gram12_right.bind (run row12109Orientation.signs 5 0x74327291423143212130) = box12109_9_gram14_run0 :=
  box12109_9_gram14_run0_eq

def box12109_9_gram14 : Tree 12 := .close 5 0x74327291423143212130
private theorem box12109_9_gram14_checked : box12109_9_gram14.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box12109_9_gram14_run (by decide +kernel)

def box12109_9_gram12 : Tree 12 := .split 12 0x4372a9b74297429643a2b9629271429792b672b6b2857283 2 3 (37013180011031) box12109_9_gram13 box12109_9_gram14
private theorem box12109_9_gram12_checked : box12109_9_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box12109_9_gram12_run box12109_9_gram12_left_eq box12109_9_gram12_right_eq box12109_9_gram13_checked box12109_9_gram14_checked

private def box12109_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram11_right.bind (run row12109Orientation.signs 5 0x51a4a13242a742977283))).map Grid.toRows)
private def box12109_9_gram15_run0 : Option (Grid 12) := box12109_9_gram15_run0Rows.map Grid.ofRows
private theorem box12109_9_gram15_run0_eq : (box12109_9_gram11_right.bind (run row12109Orientation.signs 5 0x51a4a13242a742977283)) = box12109_9_gram15_run0 := by decide +kernel

private theorem box12109_9_gram15_run : box12109_9_gram11_right.bind (run row12109Orientation.signs 5 0x51a4a13242a742977283) = box12109_9_gram15_run0 :=
  box12109_9_gram15_run0_eq

private def box12109_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram15_run0 0 0 2 3 (37013180011031) false).map Grid.toRows)
private def box12109_9_gram15_left : Option (Grid 12) := box12109_9_gram15_leftRows.map Grid.ofRows
private theorem box12109_9_gram15_left_eq : splitChild? row12109Orientation.signs box12109_9_gram15_run0 0 0 2 3 (37013180011031) false = box12109_9_gram15_left := by decide +kernel

private def box12109_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram15_run0 0 0 2 3 (37013180011031) true).map Grid.toRows)
private def box12109_9_gram15_right : Option (Grid 12) := box12109_9_gram15_rightRows.map Grid.ofRows
private theorem box12109_9_gram15_right_eq : splitChild? row12109Orientation.signs box12109_9_gram15_run0 0 0 2 3 (37013180011031) true = box12109_9_gram15_right := by decide +kernel

private def box12109_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram15_left.bind (run row12109Orientation.signs 32 0x72bab2a7b296a28572a49284a8748473427343728432b97143104296b1a491746482a13240314310b4a784a7a285b4a274a286924372b962a83292714271403142a77283a25343a2437242712130))).map Grid.toRows)
private def box12109_9_gram16_run0 : Option (Grid 12) := box12109_9_gram16_run0Rows.map Grid.ofRows
private theorem box12109_9_gram16_run0_eq : (box12109_9_gram15_left.bind (run row12109Orientation.signs 32 0x72bab2a7b296a28572a49284a8748473427343728432b97143104296b1a491746482a13240314310b4a784a7a285b4a274a286924372b962a83292714271403142a77283a25343a2437242712130)) = box12109_9_gram16_run0 := by decide +kernel

private def box12109_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram16_run0.bind (run row12109Orientation.signs 7 0x72bab2a7b296a28572a49284a874))).map Grid.toRows)
private def box12109_9_gram16_run32 : Option (Grid 12) := box12109_9_gram16_run32Rows.map Grid.ofRows
private theorem box12109_9_gram16_run32_eq : (box12109_9_gram16_run0.bind (run row12109Orientation.signs 7 0x72bab2a7b296a28572a49284a874)) = box12109_9_gram16_run32 := by decide +kernel

private theorem box12109_9_gram16_run : box12109_9_gram15_left.bind (run row12109Orientation.signs 39 0x72bab2a7b296a28572a49284a8748473427343728432b97143104296b1a491746482a13240314310b4a784a7a285b4a274a286924372b962a83292714271403142a77283a25343a2437242712130) = box12109_9_gram16_run32 :=
  run_from_eq row12109Orientation.signs 32 7 0x72bab2a7b296a28572a49284a8748473427343728432b97143104296b1a491746482a13240314310b4a784a7a285b4a274a286924372b962a83292714271403142a77283a25343a2437242712130 box12109_9_gram16_run0_eq (box12109_9_gram16_run32_eq)

def box12109_9_gram16 : Tree 12 := .close 39 0x72bab2a7b296a28572a49284a8748473427343728432b97143104296b1a491746482a13240314310b4a784a7a285b4a274a286924372b962a83292714271403142a77283a25343a2437242712130
private theorem box12109_9_gram16_checked : box12109_9_gram16.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box12109_9_gram16_run (by decide +kernel)

private def box12109_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram15_right.bind (run row12109Orientation.signs 25 0xb286b2767694726476b274a286926492648284527291927142717621b29661949174728386929172b9626152713292712130))).map Grid.toRows)
private def box12109_9_gram17_run0 : Option (Grid 12) := box12109_9_gram17_run0Rows.map Grid.ofRows
private theorem box12109_9_gram17_run0_eq : (box12109_9_gram15_right.bind (run row12109Orientation.signs 25 0xb286b2767694726476b274a286926492648284527291927142717621b29661949174728386929172b9626152713292712130)) = box12109_9_gram17_run0 := by decide +kernel

private theorem box12109_9_gram17_run : box12109_9_gram15_right.bind (run row12109Orientation.signs 25 0xb286b2767694726476b274a286926492648284527291927142717621b29661949174728386929172b9626152713292712130) = box12109_9_gram17_run0 :=
  box12109_9_gram17_run0_eq

def box12109_9_gram17 : Tree 12 := .close 25 0xb286b2767694726476b274a286926492648284527291927142717621b29661949174728386929172b9626152713292712130
private theorem box12109_9_gram17_checked : box12109_9_gram17.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box12109_9_gram17_run (by decide +kernel)

def box12109_9_gram15 : Tree 12 := .split 5 0x51a4a13242a742977283 2 3 (37013180011031) box12109_9_gram16 box12109_9_gram17
private theorem box12109_9_gram15_checked : box12109_9_gram15.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box12109_9_gram15_run box12109_9_gram15_left_eq box12109_9_gram15_right_eq box12109_9_gram16_checked box12109_9_gram17_checked

def box12109_9_gram11 : Tree 12 := .split 4 0x92717283a2532130 2 8 (-138420428953119) box12109_9_gram12 box12109_9_gram15
private theorem box12109_9_gram11_checked : box12109_9_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box12109_9_gram11_run box12109_9_gram11_left_eq box12109_9_gram11_right_eq box12109_9_gram12_checked box12109_9_gram15_checked

private def box12109_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram10_right.bind (run row12109Orientation.signs 22 0xb1a4a194a174b4a274a2b172713272914271a9b74297b296b1a29172b962a1329271b2967283a25392712130))).map Grid.toRows)
private def box12109_9_gram18_run0 : Option (Grid 12) := box12109_9_gram18_run0Rows.map Grid.ofRows
private theorem box12109_9_gram18_run0_eq : (box12109_9_gram10_right.bind (run row12109Orientation.signs 22 0xb1a4a194a174b4a274a2b172713272914271a9b74297b296b1a29172b962a1329271b2967283a25392712130)) = box12109_9_gram18_run0 := by decide +kernel

private theorem box12109_9_gram18_run : box12109_9_gram10_right.bind (run row12109Orientation.signs 22 0xb1a4a194a174b4a274a2b172713272914271a9b74297b296b1a29172b962a1329271b2967283a25392712130) = box12109_9_gram18_run0 :=
  box12109_9_gram18_run0_eq

def box12109_9_gram18 : Tree 12 := .close 22 0xb1a4a194a174b4a274a2b172713272914271a9b74297b296b1a29172b962a1329271b2967283a25392712130
private theorem box12109_9_gram18_checked : box12109_9_gram18.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box12109_9_gram18_run (by decide +kernel)

def box12109_9_gram10 : Tree 12 := .split 3 0x92b672b6b285 2 3 (50708953160148) box12109_9_gram11 box12109_9_gram18
private theorem box12109_9_gram10_checked : box12109_9_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box12109_9_gram10_run box12109_9_gram10_left_eq box12109_9_gram10_right_eq box12109_9_gram11_checked box12109_9_gram18_checked

def box12109_9_gram2 : Tree 12 := .split 1 0x7283 2 8 (-161441033371360) box12109_9_gram3 box12109_9_gram10
private theorem box12109_9_gram2_checked : box12109_9_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_9_gram2_run box12109_9_gram2_left_eq box12109_9_gram2_right_eq box12109_9_gram3_checked box12109_9_gram10_checked

private def box12109_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram1_right.bind (run row12109Orientation.signs 16 0x72b6b2867283827386927692729192712130321092b672b6b285728382312130))).map Grid.toRows)
private def box12109_9_gram19_run0 : Option (Grid 12) := box12109_9_gram19_run0Rows.map Grid.ofRows
private theorem box12109_9_gram19_run0_eq : (box12109_9_gram1_right.bind (run row12109Orientation.signs 16 0x72b6b2867283827386927692729192712130321092b672b6b285728382312130)) = box12109_9_gram19_run0 := by decide +kernel

private theorem box12109_9_gram19_run : box12109_9_gram1_right.bind (run row12109Orientation.signs 16 0x72b6b2867283827386927692729192712130321092b672b6b285728382312130) = box12109_9_gram19_run0 :=
  box12109_9_gram19_run0_eq

def box12109_9_gram19 : Tree 12 := .close 16 0x72b6b2867283827386927692729192712130321092b672b6b285728382312130
private theorem box12109_9_gram19_checked : box12109_9_gram19.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box12109_9_gram19_run (by decide +kernel)

def box12109_9_gram1 : Tree 12 := .split 2 0xa2853280 2 3 (78100499458383) box12109_9_gram2 box12109_9_gram19
private theorem box12109_9_gram1_checked : box12109_9_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_9_gram1_run box12109_9_gram1_left_eq box12109_9_gram1_right_eq box12109_9_gram2_checked box12109_9_gram19_checked

private theorem box12109_9_gram20_run : box12109_9_gram0_right.bind (run row12109Orientation.signs 0 0x0) = box12109_9_gram0_right :=
  run_from_zero row12109Orientation.signs 0 box12109_9_gram0_right

private def box12109_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram0_right 0 0 2 3 (88332934911542) false).map Grid.toRows)
private def box12109_9_gram20_left : Option (Grid 12) := box12109_9_gram20_leftRows.map Grid.ofRows
private theorem box12109_9_gram20_left_eq : splitChild? row12109Orientation.signs box12109_9_gram0_right 0 0 2 3 (88332934911542) false = box12109_9_gram20_left := by decide +kernel

private def box12109_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram0_right 0 0 2 3 (88332934911542) true).map Grid.toRows)
private def box12109_9_gram20_right : Option (Grid 12) := box12109_9_gram20_rightRows.map Grid.ofRows
private theorem box12109_9_gram20_right_eq : splitChild? row12109Orientation.signs box12109_9_gram0_right 0 0 2 3 (88332934911542) true = box12109_9_gram20_right := by decide +kernel

private def box12109_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram20_left.bind (run row12109Orientation.signs 1 0x72a3))).map Grid.toRows)
private def box12109_9_gram21_run0 : Option (Grid 12) := box12109_9_gram21_run0Rows.map Grid.ofRows
private theorem box12109_9_gram21_run0_eq : (box12109_9_gram20_left.bind (run row12109Orientation.signs 1 0x72a3)) = box12109_9_gram21_run0 := by decide +kernel

private theorem box12109_9_gram21_run : box12109_9_gram20_left.bind (run row12109Orientation.signs 1 0x72a3) = box12109_9_gram21_run0 :=
  box12109_9_gram21_run0_eq

private def box12109_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram21_run0 0 0 2 8 (-69358615698396) false).map Grid.toRows)
private def box12109_9_gram21_left : Option (Grid 12) := box12109_9_gram21_leftRows.map Grid.ofRows
private theorem box12109_9_gram21_left_eq : splitChild? row12109Orientation.signs box12109_9_gram21_run0 0 0 2 8 (-69358615698396) false = box12109_9_gram21_left := by decide +kernel

private def box12109_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram21_run0 0 0 2 8 (-69358615698396) true).map Grid.toRows)
private def box12109_9_gram21_right : Option (Grid 12) := box12109_9_gram21_rightRows.map Grid.ofRows
private theorem box12109_9_gram21_right_eq : splitChild? row12109Orientation.signs box12109_9_gram21_run0 0 0 2 8 (-69358615698396) true = box12109_9_gram21_right := by decide +kernel

private def box12109_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram21_left.bind (run row12109Orientation.signs 2 0xa2857285))).map Grid.toRows)
private def box12109_9_gram22_run0 : Option (Grid 12) := box12109_9_gram22_run0Rows.map Grid.ofRows
private theorem box12109_9_gram22_run0_eq : (box12109_9_gram21_left.bind (run row12109Orientation.signs 2 0xa2857285)) = box12109_9_gram22_run0 := by decide +kernel

private theorem box12109_9_gram22_run : box12109_9_gram21_left.bind (run row12109Orientation.signs 2 0xa2857285) = box12109_9_gram22_run0 :=
  box12109_9_gram22_run0_eq

private def box12109_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram22_run0 0 0 2 3 (55825170886728) false).map Grid.toRows)
private def box12109_9_gram22_left : Option (Grid 12) := box12109_9_gram22_leftRows.map Grid.ofRows
private theorem box12109_9_gram22_left_eq : splitChild? row12109Orientation.signs box12109_9_gram22_run0 0 0 2 3 (55825170886728) false = box12109_9_gram22_left := by decide +kernel

private def box12109_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram22_run0 0 0 2 3 (55825170886728) true).map Grid.toRows)
private def box12109_9_gram22_right : Option (Grid 12) := box12109_9_gram22_rightRows.map Grid.ofRows
private theorem box12109_9_gram22_right_eq : splitChild? row12109Orientation.signs box12109_9_gram22_run0 0 0 2 3 (55825170886728) true = box12109_9_gram22_right := by decide +kernel

private def box12109_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram22_left.bind (run row12109Orientation.signs 3 0x72a3a2532130))).map Grid.toRows)
private def box12109_9_gram23_run0 : Option (Grid 12) := box12109_9_gram23_run0Rows.map Grid.ofRows
private theorem box12109_9_gram23_run0_eq : (box12109_9_gram22_left.bind (run row12109Orientation.signs 3 0x72a3a2532130)) = box12109_9_gram23_run0 := by decide +kernel

private theorem box12109_9_gram23_run : box12109_9_gram22_left.bind (run row12109Orientation.signs 3 0x72a3a2532130) = box12109_9_gram23_run0 :=
  box12109_9_gram23_run0_eq

private def box12109_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram23_run0 0 0 2 8 (-92379220116637) false).map Grid.toRows)
private def box12109_9_gram23_left : Option (Grid 12) := box12109_9_gram23_leftRows.map Grid.ofRows
private theorem box12109_9_gram23_left_eq : splitChild? row12109Orientation.signs box12109_9_gram23_run0 0 0 2 8 (-92379220116637) false = box12109_9_gram23_left := by decide +kernel

private def box12109_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram23_run0 0 0 2 8 (-92379220116637) true).map Grid.toRows)
private def box12109_9_gram23_right : Option (Grid 12) := box12109_9_gram23_rightRows.map Grid.ofRows
private theorem box12109_9_gram23_right_eq : splitChild? row12109Orientation.signs box12109_9_gram23_run0 0 0 2 8 (-92379220116637) true = box12109_9_gram23_right := by decide +kernel

private theorem box12109_9_gram24_run : box12109_9_gram23_left.bind (run row12109Orientation.signs 0 0x0) = box12109_9_gram23_left :=
  run_from_zero row12109Orientation.signs 0 box12109_9_gram23_left

private def box12109_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram23_left 0 0 2 3 (39571288874321) false).map Grid.toRows)
private def box12109_9_gram24_left : Option (Grid 12) := box12109_9_gram24_leftRows.map Grid.ofRows
private theorem box12109_9_gram24_left_eq : splitChild? row12109Orientation.signs box12109_9_gram23_left 0 0 2 3 (39571288874321) false = box12109_9_gram24_left := by decide +kernel

private def box12109_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram23_left 0 0 2 3 (39571288874321) true).map Grid.toRows)
private def box12109_9_gram24_right : Option (Grid 12) := box12109_9_gram24_rightRows.map Grid.ofRows
private theorem box12109_9_gram24_right_eq : splitChild? row12109Orientation.signs box12109_9_gram23_left 0 0 2 3 (39571288874321) true = box12109_9_gram24_right := by decide +kernel

private def box12109_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram24_left.bind (run row12109Orientation.signs 16 0x32bab3a7a387b296b375b372a83275329271b9a7a987a3877283a253a8322130))).map Grid.toRows)
private def box12109_9_gram25_run0 : Option (Grid 12) := box12109_9_gram25_run0Rows.map Grid.ofRows
private theorem box12109_9_gram25_run0_eq : (box12109_9_gram24_left.bind (run row12109Orientation.signs 16 0x32bab3a7a387b296b375b372a83275329271b9a7a987a3877283a253a8322130)) = box12109_9_gram25_run0 := by decide +kernel

private theorem box12109_9_gram25_run : box12109_9_gram24_left.bind (run row12109Orientation.signs 16 0x32bab3a7a387b296b375b372a83275329271b9a7a987a3877283a253a8322130) = box12109_9_gram25_run0 :=
  box12109_9_gram25_run0_eq

def box12109_9_gram25 : Tree 12 := .close 16 0x32bab3a7a387b296b375b372a83275329271b9a7a987a3877283a253a8322130
private theorem box12109_9_gram25_checked : box12109_9_gram25.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box12109_9_gram25_run (by decide +kernel)

private def box12109_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram24_right.bind (run row12109Orientation.signs 8 0x74324271432142a74297728392712130))).map Grid.toRows)
private def box12109_9_gram26_run0 : Option (Grid 12) := box12109_9_gram26_run0Rows.map Grid.ofRows
private theorem box12109_9_gram26_run0_eq : (box12109_9_gram24_right.bind (run row12109Orientation.signs 8 0x74324271432142a74297728392712130)) = box12109_9_gram26_run0 := by decide +kernel

private theorem box12109_9_gram26_run : box12109_9_gram24_right.bind (run row12109Orientation.signs 8 0x74324271432142a74297728392712130) = box12109_9_gram26_run0 :=
  box12109_9_gram26_run0_eq

def box12109_9_gram26 : Tree 12 := .close 8 0x74324271432142a74297728392712130
private theorem box12109_9_gram26_checked : box12109_9_gram26.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box12109_9_gram26_run (by decide +kernel)

def box12109_9_gram24 : Tree 12 := .split 0 0x0 2 3 (39571288874321) box12109_9_gram25 box12109_9_gram26
private theorem box12109_9_gram24_checked : box12109_9_gram24.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box12109_9_gram24_run box12109_9_gram24_left_eq box12109_9_gram24_right_eq box12109_9_gram25_checked box12109_9_gram26_checked

private def box12109_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram23_right.bind (run row12109Orientation.signs 20 0x321032b8b3a72197a38792b6b296b375b283b372a83275329271b9a7b8a7a987a387b2857283a832))).map Grid.toRows)
private def box12109_9_gram27_run0 : Option (Grid 12) := box12109_9_gram27_run0Rows.map Grid.ofRows
private theorem box12109_9_gram27_run0_eq : (box12109_9_gram23_right.bind (run row12109Orientation.signs 20 0x321032b8b3a72197a38792b6b296b375b283b372a83275329271b9a7b8a7a987a387b2857283a832)) = box12109_9_gram27_run0 := by decide +kernel

private theorem box12109_9_gram27_run : box12109_9_gram23_right.bind (run row12109Orientation.signs 20 0x321032b8b3a72197a38792b6b296b375b283b372a83275329271b9a7b8a7a987a387b2857283a832) = box12109_9_gram27_run0 :=
  box12109_9_gram27_run0_eq

def box12109_9_gram27 : Tree 12 := .close 20 0x321032b8b3a72197a38792b6b296b375b283b372a83275329271b9a7b8a7a987a387b2857283a832
private theorem box12109_9_gram27_checked : box12109_9_gram27.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box12109_9_gram27_run (by decide +kernel)

def box12109_9_gram23 : Tree 12 := .split 3 0x72a3a2532130 2 8 (-92379220116637) box12109_9_gram24 box12109_9_gram27
private theorem box12109_9_gram23_checked : box12109_9_gram23.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box12109_9_gram23_run box12109_9_gram23_left_eq box12109_9_gram23_right_eq box12109_9_gram24_checked box12109_9_gram27_checked

private def box12109_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram22_right.bind (run row12109Orientation.signs 4 0x92717283a2532130))).map Grid.toRows)
private def box12109_9_gram28_run0 : Option (Grid 12) := box12109_9_gram28_run0Rows.map Grid.ofRows
private theorem box12109_9_gram28_run0_eq : (box12109_9_gram22_right.bind (run row12109Orientation.signs 4 0x92717283a2532130)) = box12109_9_gram28_run0 := by decide +kernel

private theorem box12109_9_gram28_run : box12109_9_gram22_right.bind (run row12109Orientation.signs 4 0x92717283a2532130) = box12109_9_gram28_run0 :=
  box12109_9_gram28_run0_eq

private def box12109_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram28_run0 0 0 2 8 (-92379220116637) false).map Grid.toRows)
private def box12109_9_gram28_left : Option (Grid 12) := box12109_9_gram28_leftRows.map Grid.ofRows
private theorem box12109_9_gram28_left_eq : splitChild? row12109Orientation.signs box12109_9_gram28_run0 0 0 2 8 (-92379220116637) false = box12109_9_gram28_left := by decide +kernel

private def box12109_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram28_run0 0 0 2 8 (-92379220116637) true).map Grid.toRows)
private def box12109_9_gram28_right : Option (Grid 12) := box12109_9_gram28_rightRows.map Grid.ofRows
private theorem box12109_9_gram28_right_eq : splitChild? row12109Orientation.signs box12109_9_gram28_run0 0 0 2 8 (-92379220116637) true = box12109_9_gram28_right := by decide +kernel

private def box12109_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram28_left.bind (run row12109Orientation.signs 2 0xb2857285))).map Grid.toRows)
private def box12109_9_gram29_run0 : Option (Grid 12) := box12109_9_gram29_run0Rows.map Grid.ofRows
private theorem box12109_9_gram29_run0_eq : (box12109_9_gram28_left.bind (run row12109Orientation.signs 2 0xb2857285)) = box12109_9_gram29_run0 := by decide +kernel

private theorem box12109_9_gram29_run : box12109_9_gram28_left.bind (run row12109Orientation.signs 2 0xb2857285) = box12109_9_gram29_run0 :=
  box12109_9_gram29_run0_eq

private def box12109_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram29_run0 0 0 2 3 (72079052899135) false).map Grid.toRows)
private def box12109_9_gram29_left : Option (Grid 12) := box12109_9_gram29_leftRows.map Grid.ofRows
private theorem box12109_9_gram29_left_eq : splitChild? row12109Orientation.signs box12109_9_gram29_run0 0 0 2 3 (72079052899135) false = box12109_9_gram29_left := by decide +kernel

private def box12109_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram29_run0 0 0 2 3 (72079052899135) true).map Grid.toRows)
private def box12109_9_gram29_right : Option (Grid 12) := box12109_9_gram29_rightRows.map Grid.ofRows
private theorem box12109_9_gram29_right_eq : splitChild? row12109Orientation.signs box12109_9_gram29_run0 0 0 2 3 (72079052899135) true = box12109_9_gram29_right := by decide +kernel

private def box12109_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram29_left.bind (run row12109Orientation.signs 7 0x714271324271724142a742977283))).map Grid.toRows)
private def box12109_9_gram30_run0 : Option (Grid 12) := box12109_9_gram30_run0Rows.map Grid.ofRows
private theorem box12109_9_gram30_run0_eq : (box12109_9_gram29_left.bind (run row12109Orientation.signs 7 0x714271324271724142a742977283)) = box12109_9_gram30_run0 := by decide +kernel

private theorem box12109_9_gram30_run : box12109_9_gram29_left.bind (run row12109Orientation.signs 7 0x714271324271724142a742977283) = box12109_9_gram30_run0 :=
  box12109_9_gram30_run0_eq

def box12109_9_gram30 : Tree 12 := .close 7 0x714271324271724142a742977283
private theorem box12109_9_gram30_checked : box12109_9_gram30.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box12109_9_gram30_run (by decide +kernel)

private def box12109_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram29_right.bind (run row12109Orientation.signs 6 0x92b6b9859582927172832130))).map Grid.toRows)
private def box12109_9_gram31_run0 : Option (Grid 12) := box12109_9_gram31_run0Rows.map Grid.ofRows
private theorem box12109_9_gram31_run0_eq : (box12109_9_gram29_right.bind (run row12109Orientation.signs 6 0x92b6b9859582927172832130)) = box12109_9_gram31_run0 := by decide +kernel

private theorem box12109_9_gram31_run : box12109_9_gram29_right.bind (run row12109Orientation.signs 6 0x92b6b9859582927172832130) = box12109_9_gram31_run0 :=
  box12109_9_gram31_run0_eq

def box12109_9_gram31 : Tree 12 := .close 6 0x92b6b9859582927172832130
private theorem box12109_9_gram31_checked : box12109_9_gram31.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box12109_9_gram31_run (by decide +kernel)

def box12109_9_gram29 : Tree 12 := .split 2 0xb2857285 2 3 (72079052899135) box12109_9_gram30 box12109_9_gram31
private theorem box12109_9_gram29_checked : box12109_9_gram29.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box12109_9_gram29_run box12109_9_gram29_left_eq box12109_9_gram29_right_eq box12109_9_gram30_checked box12109_9_gram31_checked

private def box12109_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram28_right.bind (run row12109Orientation.signs 3 0x728575a99582))).map Grid.toRows)
private def box12109_9_gram32_run0 : Option (Grid 12) := box12109_9_gram32_run0Rows.map Grid.ofRows
private theorem box12109_9_gram32_run0_eq : (box12109_9_gram28_right.bind (run row12109Orientation.signs 3 0x728575a99582)) = box12109_9_gram32_run0 := by decide +kernel

private theorem box12109_9_gram32_run : box12109_9_gram28_right.bind (run row12109Orientation.signs 3 0x728575a99582) = box12109_9_gram32_run0 :=
  box12109_9_gram32_run0_eq

private def box12109_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram32_run0 0 0 2 3 (72079052899135) false).map Grid.toRows)
private def box12109_9_gram32_left : Option (Grid 12) := box12109_9_gram32_leftRows.map Grid.ofRows
private theorem box12109_9_gram32_left_eq : splitChild? row12109Orientation.signs box12109_9_gram32_run0 0 0 2 3 (72079052899135) false = box12109_9_gram32_left := by decide +kernel

private def box12109_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram32_run0 0 0 2 3 (72079052899135) true).map Grid.toRows)
private def box12109_9_gram32_right : Option (Grid 12) := box12109_9_gram32_rightRows.map Grid.ofRows
private theorem box12109_9_gram32_right_eq : splitChild? row12109Orientation.signs box12109_9_gram32_run0 0 0 2 3 (72079052899135) true = box12109_9_gram32_right := by decide +kernel

private def box12109_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram32_left.bind (run row12109Orientation.signs 7 0x842184a742a742977283a8328132))).map Grid.toRows)
private def box12109_9_gram33_run0 : Option (Grid 12) := box12109_9_gram33_run0Rows.map Grid.ofRows
private theorem box12109_9_gram33_run0_eq : (box12109_9_gram32_left.bind (run row12109Orientation.signs 7 0x842184a742a742977283a8328132)) = box12109_9_gram33_run0 := by decide +kernel

private theorem box12109_9_gram33_run : box12109_9_gram32_left.bind (run row12109Orientation.signs 7 0x842184a742a742977283a8328132) = box12109_9_gram33_run0 :=
  box12109_9_gram33_run0_eq

def box12109_9_gram33 : Tree 12 := .close 7 0x842184a742a742977283a8328132
private theorem box12109_9_gram33_checked : box12109_9_gram33.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box12109_9_gram33_run (by decide +kernel)

private def box12109_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram32_right.bind (run row12109Orientation.signs 9 0x842184a742a742977283a832813292712130))).map Grid.toRows)
private def box12109_9_gram34_run0 : Option (Grid 12) := box12109_9_gram34_run0Rows.map Grid.ofRows
private theorem box12109_9_gram34_run0_eq : (box12109_9_gram32_right.bind (run row12109Orientation.signs 9 0x842184a742a742977283a832813292712130)) = box12109_9_gram34_run0 := by decide +kernel

private theorem box12109_9_gram34_run : box12109_9_gram32_right.bind (run row12109Orientation.signs 9 0x842184a742a742977283a832813292712130) = box12109_9_gram34_run0 :=
  box12109_9_gram34_run0_eq

def box12109_9_gram34 : Tree 12 := .close 9 0x842184a742a742977283a832813292712130
private theorem box12109_9_gram34_checked : box12109_9_gram34.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box12109_9_gram34_run (by decide +kernel)

def box12109_9_gram32 : Tree 12 := .split 3 0x728575a99582 2 3 (72079052899135) box12109_9_gram33 box12109_9_gram34
private theorem box12109_9_gram32_checked : box12109_9_gram32.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box12109_9_gram32_run box12109_9_gram32_left_eq box12109_9_gram32_right_eq box12109_9_gram33_checked box12109_9_gram34_checked

def box12109_9_gram28 : Tree 12 := .split 4 0x92717283a2532130 2 8 (-92379220116637) box12109_9_gram29 box12109_9_gram32
private theorem box12109_9_gram28_checked : box12109_9_gram28.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box12109_9_gram28_run box12109_9_gram28_left_eq box12109_9_gram28_right_eq box12109_9_gram29_checked box12109_9_gram32_checked

def box12109_9_gram22 : Tree 12 := .split 2 0xa2857285 2 3 (55825170886728) box12109_9_gram23 box12109_9_gram28
private theorem box12109_9_gram22_checked : box12109_9_gram22.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box12109_9_gram22_run box12109_9_gram22_left_eq box12109_9_gram22_right_eq box12109_9_gram23_checked box12109_9_gram28_checked

private def box12109_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram21_right.bind (run row12109Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12109_9_gram35_run0 : Option (Grid 12) := box12109_9_gram35_run0Rows.map Grid.ofRows
private theorem box12109_9_gram35_run0_eq : (box12109_9_gram21_right.bind (run row12109Orientation.signs 1 0x6582)) = box12109_9_gram35_run0 := by decide +kernel

private theorem box12109_9_gram35_run : box12109_9_gram21_right.bind (run row12109Orientation.signs 1 0x6582) = box12109_9_gram35_run0 :=
  box12109_9_gram35_run0_eq

private def box12109_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram35_run0 0 0 2 3 (55825170886728) false).map Grid.toRows)
private def box12109_9_gram35_left : Option (Grid 12) := box12109_9_gram35_leftRows.map Grid.ofRows
private theorem box12109_9_gram35_left_eq : splitChild? row12109Orientation.signs box12109_9_gram35_run0 0 0 2 3 (55825170886728) false = box12109_9_gram35_left := by decide +kernel

private def box12109_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram35_run0 0 0 2 3 (55825170886728) true).map Grid.toRows)
private def box12109_9_gram35_right : Option (Grid 12) := box12109_9_gram35_rightRows.map Grid.ofRows
private theorem box12109_9_gram35_right_eq : splitChild? row12109Orientation.signs box12109_9_gram35_run0 0 0 2 3 (55825170886728) true = box12109_9_gram35_right := by decide +kernel

private def box12109_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram35_left.bind (run row12109Orientation.signs 10 0xb296b2839283b3a893a8b9a7b8a7a982a832a253))).map Grid.toRows)
private def box12109_9_gram36_run0 : Option (Grid 12) := box12109_9_gram36_run0Rows.map Grid.ofRows
private theorem box12109_9_gram36_run0_eq : (box12109_9_gram35_left.bind (run row12109Orientation.signs 10 0xb296b2839283b3a893a8b9a7b8a7a982a832a253)) = box12109_9_gram36_run0 := by decide +kernel

private theorem box12109_9_gram36_run : box12109_9_gram35_left.bind (run row12109Orientation.signs 10 0xb296b2839283b3a893a8b9a7b8a7a982a832a253) = box12109_9_gram36_run0 :=
  box12109_9_gram36_run0_eq

def box12109_9_gram36 : Tree 12 := .close 10 0xb296b2839283b3a893a8b9a7b8a7a982a832a253
private theorem box12109_9_gram36_checked : box12109_9_gram36.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box12109_9_gram36_run (by decide +kernel)

private def box12109_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram35_right.bind (run row12109Orientation.signs 16 0xb153b382b182b1626152b2815198b296b985b183958281325132927172302130))).map Grid.toRows)
private def box12109_9_gram37_run0 : Option (Grid 12) := box12109_9_gram37_run0Rows.map Grid.ofRows
private theorem box12109_9_gram37_run0_eq : (box12109_9_gram35_right.bind (run row12109Orientation.signs 16 0xb153b382b182b1626152b2815198b296b985b183958281325132927172302130)) = box12109_9_gram37_run0 := by decide +kernel

private theorem box12109_9_gram37_run : box12109_9_gram35_right.bind (run row12109Orientation.signs 16 0xb153b382b182b1626152b2815198b296b985b183958281325132927172302130) = box12109_9_gram37_run0 :=
  box12109_9_gram37_run0_eq

def box12109_9_gram37 : Tree 12 := .close 16 0xb153b382b182b1626152b2815198b296b985b183958281325132927172302130
private theorem box12109_9_gram37_checked : box12109_9_gram37.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box12109_9_gram37_run (by decide +kernel)

def box12109_9_gram35 : Tree 12 := .split 1 0x6582 2 3 (55825170886728) box12109_9_gram36 box12109_9_gram37
private theorem box12109_9_gram35_checked : box12109_9_gram35.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box12109_9_gram35_run box12109_9_gram35_left_eq box12109_9_gram35_right_eq box12109_9_gram36_checked box12109_9_gram37_checked

def box12109_9_gram21 : Tree 12 := .split 1 0x72a3 2 8 (-69358615698396) box12109_9_gram22 box12109_9_gram35
private theorem box12109_9_gram21_checked : box12109_9_gram21.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box12109_9_gram21_run box12109_9_gram21_left_eq box12109_9_gram21_right_eq box12109_9_gram22_checked box12109_9_gram35_checked

private def box12109_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram20_right.bind (run row12109Orientation.signs 32 0x75a9b296b1a5b985b1a4b253b372a132957192717251752175a9b296b985b253a253b37251327291957192717251752121303210b296b98551327291927172512130321075a995717521213032105132729151a4a13221303210a25321303210a297729192712130321072302130))).map Grid.toRows)
private def box12109_9_gram38_run0 : Option (Grid 12) := box12109_9_gram38_run0Rows.map Grid.ofRows
private theorem box12109_9_gram38_run0_eq : (box12109_9_gram20_right.bind (run row12109Orientation.signs 32 0x75a9b296b1a5b985b1a4b253b372a132957192717251752175a9b296b985b253a253b37251327291957192717251752121303210b296b98551327291927172512130321075a995717521213032105132729151a4a13221303210a25321303210a297729192712130321072302130)) = box12109_9_gram38_run0 := by decide +kernel

private def box12109_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram38_run0.bind (run row12109Orientation.signs 23 0x75a9b296b1a5b985b1a4b253b372a132957192717251752175a9b296b985b253a253b37251327291957192717251))).map Grid.toRows)
private def box12109_9_gram38_run32 : Option (Grid 12) := box12109_9_gram38_run32Rows.map Grid.ofRows
private theorem box12109_9_gram38_run32_eq : (box12109_9_gram38_run0.bind (run row12109Orientation.signs 23 0x75a9b296b1a5b985b1a4b253b372a132957192717251752175a9b296b985b253a253b37251327291957192717251)) = box12109_9_gram38_run32 := by decide +kernel

private theorem box12109_9_gram38_run : box12109_9_gram20_right.bind (run row12109Orientation.signs 55 0x75a9b296b1a5b985b1a4b253b372a132957192717251752175a9b296b985b253a253b37251327291957192717251752121303210b296b98551327291927172512130321075a995717521213032105132729151a4a13221303210a25321303210a297729192712130321072302130) = box12109_9_gram38_run32 :=
  run_from_eq row12109Orientation.signs 32 23 0x75a9b296b1a5b985b1a4b253b372a132957192717251752175a9b296b985b253a253b37251327291957192717251752121303210b296b98551327291927172512130321075a995717521213032105132729151a4a13221303210a25321303210a297729192712130321072302130 box12109_9_gram38_run0_eq (box12109_9_gram38_run32_eq)

private def box12109_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram38_run32 0 0 2 8 (-69358615698396) false).map Grid.toRows)
private def box12109_9_gram38_left : Option (Grid 12) := box12109_9_gram38_leftRows.map Grid.ofRows
private theorem box12109_9_gram38_left_eq : splitChild? row12109Orientation.signs box12109_9_gram38_run32 0 0 2 8 (-69358615698396) false = box12109_9_gram38_left := by decide +kernel

private def box12109_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_9_gram38_run32 0 0 2 8 (-69358615698396) true).map Grid.toRows)
private def box12109_9_gram38_right : Option (Grid 12) := box12109_9_gram38_rightRows.map Grid.ofRows
private theorem box12109_9_gram38_right_eq : splitChild? row12109Orientation.signs box12109_9_gram38_run32 0 0 2 8 (-69358615698396) true = box12109_9_gram38_right := by decide +kernel

private def box12109_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram38_left.bind (run row12109Orientation.signs 9 0x714271327291427142a7429792b6b2857283))).map Grid.toRows)
private def box12109_9_gram39_run0 : Option (Grid 12) := box12109_9_gram39_run0Rows.map Grid.ofRows
private theorem box12109_9_gram39_run0_eq : (box12109_9_gram38_left.bind (run row12109Orientation.signs 9 0x714271327291427142a7429792b6b2857283)) = box12109_9_gram39_run0 := by decide +kernel

private theorem box12109_9_gram39_run : box12109_9_gram38_left.bind (run row12109Orientation.signs 9 0x714271327291427142a7429792b6b2857283) = box12109_9_gram39_run0 :=
  box12109_9_gram39_run0_eq

def box12109_9_gram39 : Tree 12 := .close 9 0x714271327291427142a7429792b6b2857283
private theorem box12109_9_gram39_checked : box12109_9_gram39.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box12109_9_gram39_run (by decide +kernel)

private def box12109_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_9_gram38_right.bind (run row12109Orientation.signs 17 0x312021a9a1b792a7a297a197a98591747283718381b29582b182a832813292717251))).map Grid.toRows)
private def box12109_9_gram40_run0 : Option (Grid 12) := box12109_9_gram40_run0Rows.map Grid.ofRows
private theorem box12109_9_gram40_run0_eq : (box12109_9_gram38_right.bind (run row12109Orientation.signs 17 0x312021a9a1b792a7a297a197a98591747283718381b29582b182a832813292717251)) = box12109_9_gram40_run0 := by decide +kernel

private theorem box12109_9_gram40_run : box12109_9_gram38_right.bind (run row12109Orientation.signs 17 0x312021a9a1b792a7a297a197a98591747283718381b29582b182a832813292717251) = box12109_9_gram40_run0 :=
  box12109_9_gram40_run0_eq

def box12109_9_gram40 : Tree 12 := .close 17 0x312021a9a1b792a7a297a197a98591747283718381b29582b182a832813292717251
private theorem box12109_9_gram40_checked : box12109_9_gram40.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box12109_9_gram40_run (by decide +kernel)

def box12109_9_gram38 : Tree 12 := .split 55 0x75a9b296b1a5b985b1a4b253b372a132957192717251752175a9b296b985b253a253b37251327291957192717251752121303210b296b98551327291927172512130321075a995717521213032105132729151a4a13221303210a25321303210a297729192712130321072302130 2 8 (-69358615698396) box12109_9_gram39 box12109_9_gram40
private theorem box12109_9_gram38_checked : box12109_9_gram38.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box12109_9_gram38_run box12109_9_gram38_left_eq box12109_9_gram38_right_eq box12109_9_gram39_checked box12109_9_gram40_checked

def box12109_9_gram20 : Tree 12 := .split 0 0x0 2 3 (88332934911542) box12109_9_gram21 box12109_9_gram38
private theorem box12109_9_gram20_checked : box12109_9_gram20.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_9_gram20_run box12109_9_gram20_left_eq box12109_9_gram20_right_eq box12109_9_gram21_checked box12109_9_gram38_checked

def box12109_9_gram0 : Tree 12 := .split 5 0x321075b86497a8b59174 2 8 (-115399824534878) box12109_9_gram1 box12109_9_gram20
private theorem box12109_9_gram0_checked : box12109_9_gram0.checkToFrom row12109Orientation.signs (fun _ => false) box12109_9_start = true :=
  Tree.checkToFrom_split_eq box12109_9_gram0_run box12109_9_gram0_left_eq box12109_9_gram0_right_eq box12109_9_gram1_checked box12109_9_gram20_checked

def box12109_9 : CoherenceTree 12 := .box box12109_9_gram0

theorem box12109_9_checked : box12109_9.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12109Pattern) (s := row12109Orientation.signs) (cuts := row12109Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12109_9_gram0)
    box12109_9_start_eq box12109_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
