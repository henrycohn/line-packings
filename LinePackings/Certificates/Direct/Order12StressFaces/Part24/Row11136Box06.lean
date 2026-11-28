module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11136 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11136_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11136Pattern row11136Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11136_6_start : Option (Grid 12) := box11136_6_startRows.map Grid.ofRows
private theorem box11136_6_start_eq : (some (angleStart row11136Pattern row11136Cuts (207112806300908, 207482242207841))) = box11136_6_start := by decide +kernel

private def box11136_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_6_start.bind (run row11136Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box11136_6_gram0_run0 : Option (Grid 12) := box11136_6_gram0_run0Rows.map Grid.ofRows
private theorem box11136_6_gram0_run0_eq : (box11136_6_start.bind (run row11136Orientation.signs 1 0x86b9)) = box11136_6_gram0_run0 := by decide +kernel

private theorem box11136_6_gram0_run : box11136_6_start.bind (run row11136Orientation.signs 1 0x86b9) = box11136_6_gram0_run0 :=
  box11136_6_gram0_run0_eq

private def box11136_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_6_gram0_run0 0 0 4 7 (-131106989750052) false).map Grid.toRows)
private def box11136_6_gram0_left : Option (Grid 12) := box11136_6_gram0_leftRows.map Grid.ofRows
private theorem box11136_6_gram0_left_eq : splitChild? row11136Orientation.signs box11136_6_gram0_run0 0 0 4 7 (-131106989750052) false = box11136_6_gram0_left := by decide +kernel

private def box11136_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_6_gram0_run0 0 0 4 7 (-131106989750052) true).map Grid.toRows)
private def box11136_6_gram0_right : Option (Grid 12) := box11136_6_gram0_rightRows.map Grid.ofRows
private theorem box11136_6_gram0_right_eq : splitChild? row11136Orientation.signs box11136_6_gram0_run0 0 0 4 7 (-131106989750052) true = box11136_6_gram0_right := by decide +kernel

private theorem box11136_6_gram1_run : box11136_6_gram0_left.bind (run row11136Orientation.signs 0 0x0) = box11136_6_gram0_left :=
  run_from_zero row11136Orientation.signs 0 box11136_6_gram0_left

private def box11136_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_6_gram0_left 0 0 4 7 (-169294615978947) false).map Grid.toRows)
private def box11136_6_gram1_left : Option (Grid 12) := box11136_6_gram1_leftRows.map Grid.ofRows
private theorem box11136_6_gram1_left_eq : splitChild? row11136Orientation.signs box11136_6_gram0_left 0 0 4 7 (-169294615978947) false = box11136_6_gram1_left := by decide +kernel

private def box11136_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_6_gram0_left 0 0 4 7 (-169294615978947) true).map Grid.toRows)
private def box11136_6_gram1_right : Option (Grid 12) := box11136_6_gram1_rightRows.map Grid.ofRows
private theorem box11136_6_gram1_right_eq : splitChild? row11136Orientation.signs box11136_6_gram0_left 0 0 4 7 (-169294615978947) true = box11136_6_gram1_right := by decide +kernel

private def box11136_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_6_gram1_left.bind (run row11136Orientation.signs 5 0xb398b9a7b37493744371))).map Grid.toRows)
private def box11136_6_gram2_run0 : Option (Grid 12) := box11136_6_gram2_run0Rows.map Grid.ofRows
private theorem box11136_6_gram2_run0_eq : (box11136_6_gram1_left.bind (run row11136Orientation.signs 5 0xb398b9a7b37493744371)) = box11136_6_gram2_run0 := by decide +kernel

private theorem box11136_6_gram2_run : box11136_6_gram1_left.bind (run row11136Orientation.signs 5 0xb398b9a7b37493744371) = box11136_6_gram2_run0 :=
  box11136_6_gram2_run0_eq

def box11136_6_gram2 : Tree 12 := .close 5 0xb398b9a7b37493744371
private theorem box11136_6_gram2_checked : box11136_6_gram2.checkToFrom row11136Orientation.signs (fun _ => false) box11136_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box11136_6_gram2_run (by decide +kernel)

private def box11136_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_6_gram1_right.bind (run row11136Orientation.signs 32 0x32a882b621b6b186a2b561b4869484b281b2b142b26182612130321032a8b69882b621b68496b1868694b96482a3b183b3423210b69884b681b684968694b964b1422130321032a8b69884b682b684968694b964b183b342213032a8b698b39884b682b684968694b964b698439784b6b96482a3b69882b6b9643210b698b9642140b698b964b6988496b964819386a993a8b698a2b5b174b964a964b254b698b9a7b4a754a7a697a67491749764))).map Grid.toRows)
private def box11136_6_gram3_run0 : Option (Grid 12) := box11136_6_gram3_run0Rows.map Grid.ofRows
private theorem box11136_6_gram3_run0_eq : (box11136_6_gram1_right.bind (run row11136Orientation.signs 32 0x32a882b621b6b186a2b561b4869484b281b2b142b26182612130321032a8b69882b621b68496b1868694b96482a3b183b3423210b69884b681b684968694b964b1422130321032a8b69884b682b684968694b964b183b342213032a8b698b39884b682b684968694b964b698439784b6b96482a3b69882b6b9643210b698b9642140b698b964b6988496b964819386a993a8b698a2b5b174b964a964b254b698b9a7b4a754a7a697a67491749764)) = box11136_6_gram3_run0 := by decide +kernel

private def box11136_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_6_gram3_run0.bind (run row11136Orientation.signs 32 0x32a882b621b6b186a2b561b4869484b281b2b142b26182612130321032a8b69882b621b68496b1868694b96482a3b183b3423210b69884b681b684968694b964b1422130321032a8b69884b682b684968694b964b183b342213032a8b698b39884b682b684968694b964b6984397))).map Grid.toRows)
private def box11136_6_gram3_run32 : Option (Grid 12) := box11136_6_gram3_run32Rows.map Grid.ofRows
private theorem box11136_6_gram3_run32_eq : (box11136_6_gram3_run0.bind (run row11136Orientation.signs 32 0x32a882b621b6b186a2b561b4869484b281b2b142b26182612130321032a8b69882b621b68496b1868694b96482a3b183b3423210b69884b681b684968694b964b1422130321032a8b69884b682b684968694b964b183b342213032a8b698b39884b682b684968694b964b6984397)) = box11136_6_gram3_run32 := by decide +kernel

private def box11136_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_6_gram3_run32.bind (run row11136Orientation.signs 23 0x32a882b621b6b186a2b561b4869484b281b2b142b26182612130321032a8b69882b621b68496b1868694b96482a3))).map Grid.toRows)
private def box11136_6_gram3_run64 : Option (Grid 12) := box11136_6_gram3_run64Rows.map Grid.ofRows
private theorem box11136_6_gram3_run64_eq : (box11136_6_gram3_run32.bind (run row11136Orientation.signs 23 0x32a882b621b6b186a2b561b4869484b281b2b142b26182612130321032a8b69882b621b68496b1868694b96482a3)) = box11136_6_gram3_run64 := by decide +kernel

private theorem box11136_6_gram3_run : box11136_6_gram1_right.bind (run row11136Orientation.signs 87 0x32a882b621b6b186a2b561b4869484b281b2b142b26182612130321032a8b69882b621b68496b1868694b96482a3b183b3423210b69884b681b684968694b964b1422130321032a8b69884b682b684968694b964b183b342213032a8b698b39884b682b684968694b964b698439784b6b96482a3b69882b6b9643210b698b9642140b698b964b6988496b964819386a993a8b698a2b5b174b964a964b254b698b9a7b4a754a7a697a67491749764) = box11136_6_gram3_run64 :=
  run_from_eq row11136Orientation.signs 32 55 0x32a882b621b6b186a2b561b4869484b281b2b142b26182612130321032a8b69882b621b68496b1868694b96482a3b183b3423210b69884b681b684968694b964b1422130321032a8b69884b682b684968694b964b183b342213032a8b698b39884b682b684968694b964b698439784b6b96482a3b69882b6b9643210b698b9642140b698b964b6988496b964819386a993a8b698a2b5b174b964a964b254b698b9a7b4a754a7a697a67491749764 box11136_6_gram3_run0_eq (run_from_eq row11136Orientation.signs 32 23 0x32a882b621b6b186a2b561b4869484b281b2b142b26182612130321032a8b69882b621b68496b1868694b96482a3b183b3423210b69884b681b684968694b964b1422130321032a8b69884b682b684968694b964b183b342213032a8b698b39884b682b684968694b964b6984397 box11136_6_gram3_run32_eq (box11136_6_gram3_run64_eq))

private def box11136_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_6_gram3_run64 0 0 4 7 (-150200802864500) false).map Grid.toRows)
private def box11136_6_gram3_left : Option (Grid 12) := box11136_6_gram3_leftRows.map Grid.ofRows
private theorem box11136_6_gram3_left_eq : splitChild? row11136Orientation.signs box11136_6_gram3_run64 0 0 4 7 (-150200802864500) false = box11136_6_gram3_left := by decide +kernel

private def box11136_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_6_gram3_run64 0 0 4 7 (-150200802864500) true).map Grid.toRows)
private def box11136_6_gram3_right : Option (Grid 12) := box11136_6_gram3_rightRows.map Grid.ofRows
private theorem box11136_6_gram3_right_eq : splitChild? row11136Orientation.signs box11136_6_gram3_run64 0 0 4 7 (-150200802864500) true = box11136_6_gram3_right := by decide +kernel

private def box11136_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_6_gram3_left.bind (run row11136Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11136_6_gram4_run0 : Option (Grid 12) := box11136_6_gram4_run0Rows.map Grid.ofRows
private theorem box11136_6_gram4_run0_eq : (box11136_6_gram3_left.bind (run row11136Orientation.signs 1 0x3210)) = box11136_6_gram4_run0 := by decide +kernel

private theorem box11136_6_gram4_run : box11136_6_gram3_left.bind (run row11136Orientation.signs 1 0x3210) = box11136_6_gram4_run0 :=
  box11136_6_gram4_run0_eq

def box11136_6_gram4 : Tree 12 := .close 1 0x3210
private theorem box11136_6_gram4_checked : box11136_6_gram4.checkToFrom row11136Orientation.signs (fun _ => false) box11136_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box11136_6_gram4_run (by decide +kernel)

private def box11136_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_6_gram3_right.bind (run row11136Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11136_6_gram5_run0 : Option (Grid 12) := box11136_6_gram5_run0Rows.map Grid.ofRows
private theorem box11136_6_gram5_run0_eq : (box11136_6_gram3_right.bind (run row11136Orientation.signs 1 0x3210)) = box11136_6_gram5_run0 := by decide +kernel

private theorem box11136_6_gram5_run : box11136_6_gram3_right.bind (run row11136Orientation.signs 1 0x3210) = box11136_6_gram5_run0 :=
  box11136_6_gram5_run0_eq

def box11136_6_gram5 : Tree 12 := .close 1 0x3210
private theorem box11136_6_gram5_checked : box11136_6_gram5.checkToFrom row11136Orientation.signs (fun _ => false) box11136_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box11136_6_gram5_run (by decide +kernel)

def box11136_6_gram3 : Tree 12 := .split 87 0x32a882b621b6b186a2b561b4869484b281b2b142b26182612130321032a8b69882b621b68496b1868694b96482a3b183b3423210b69884b681b684968694b964b1422130321032a8b69884b682b684968694b964b183b342213032a8b698b39884b682b684968694b964b698439784b6b96482a3b69882b6b9643210b698b9642140b698b964b6988496b964819386a993a8b698a2b5b174b964a964b254b698b9a7b4a754a7a697a67491749764 4 7 (-150200802864500) box11136_6_gram4 box11136_6_gram5
private theorem box11136_6_gram3_checked : box11136_6_gram3.checkToFrom row11136Orientation.signs (fun _ => false) box11136_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11136_6_gram3_run box11136_6_gram3_left_eq box11136_6_gram3_right_eq box11136_6_gram4_checked box11136_6_gram5_checked

def box11136_6_gram1 : Tree 12 := .split 0 0x0 4 7 (-169294615978947) box11136_6_gram2 box11136_6_gram3
private theorem box11136_6_gram1_checked : box11136_6_gram1.checkToFrom row11136Orientation.signs (fun _ => false) box11136_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11136_6_gram1_run box11136_6_gram1_left_eq box11136_6_gram1_right_eq box11136_6_gram2_checked box11136_6_gram3_checked

private def box11136_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_6_gram0_right.bind (run row11136Orientation.signs 18 0xa67474b6a675b6a765a7a67474b6a67586b9b6a765a7a674b964b6a7a675746565a7a674))).map Grid.toRows)
private def box11136_6_gram6_run0 : Option (Grid 12) := box11136_6_gram6_run0Rows.map Grid.ofRows
private theorem box11136_6_gram6_run0_eq : (box11136_6_gram0_right.bind (run row11136Orientation.signs 18 0xa67474b6a675b6a765a7a67474b6a67586b9b6a765a7a674b964b6a7a675746565a7a674)) = box11136_6_gram6_run0 := by decide +kernel

private theorem box11136_6_gram6_run : box11136_6_gram0_right.bind (run row11136Orientation.signs 18 0xa67474b6a675b6a765a7a67474b6a67586b9b6a765a7a674b964b6a7a675746565a7a674) = box11136_6_gram6_run0 :=
  box11136_6_gram6_run0_eq

private def box11136_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_6_gram6_run0 0 0 4 7 (-101027675324610) false).map Grid.toRows)
private def box11136_6_gram6_left : Option (Grid 12) := box11136_6_gram6_leftRows.map Grid.ofRows
private theorem box11136_6_gram6_left_eq : splitChild? row11136Orientation.signs box11136_6_gram6_run0 0 0 4 7 (-101027675324610) false = box11136_6_gram6_left := by decide +kernel

private def box11136_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_6_gram6_run0 0 0 4 7 (-101027675324610) true).map Grid.toRows)
private def box11136_6_gram6_right : Option (Grid 12) := box11136_6_gram6_rightRows.map Grid.ofRows
private theorem box11136_6_gram6_right_eq : splitChild? row11136Orientation.signs box11136_6_gram6_run0 0 0 4 7 (-101027675324610) true = box11136_6_gram6_right := by decide +kernel

private def box11136_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_6_gram6_left.bind (run row11136Orientation.signs 14 0xb496b986b47686b9b698b986b96486a9b698b9a7b4a7a674a9649764))).map Grid.toRows)
private def box11136_6_gram7_run0 : Option (Grid 12) := box11136_6_gram7_run0Rows.map Grid.ofRows
private theorem box11136_6_gram7_run0_eq : (box11136_6_gram6_left.bind (run row11136Orientation.signs 14 0xb496b986b47686b9b698b986b96486a9b698b9a7b4a7a674a9649764)) = box11136_6_gram7_run0 := by decide +kernel

private theorem box11136_6_gram7_run : box11136_6_gram6_left.bind (run row11136Orientation.signs 14 0xb496b986b47686b9b698b986b96486a9b698b9a7b4a7a674a9649764) = box11136_6_gram7_run0 :=
  box11136_6_gram7_run0_eq

def box11136_6_gram7 : Tree 12 := .close 14 0xb496b986b47686b9b698b986b96486a9b698b9a7b4a7a674a9649764
private theorem box11136_6_gram7_checked : box11136_6_gram7.checkToFrom row11136Orientation.signs (fun _ => false) box11136_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box11136_6_gram7_run (by decide +kernel)

private def box11136_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_6_gram6_right.bind (run row11136Orientation.signs 12 0x312032a993a82196a27661a4a194a67492749174a9647264))).map Grid.toRows)
private def box11136_6_gram8_run0 : Option (Grid 12) := box11136_6_gram8_run0Rows.map Grid.ofRows
private theorem box11136_6_gram8_run0_eq : (box11136_6_gram6_right.bind (run row11136Orientation.signs 12 0x312032a993a82196a27661a4a194a67492749174a9647264)) = box11136_6_gram8_run0 := by decide +kernel

private theorem box11136_6_gram8_run : box11136_6_gram6_right.bind (run row11136Orientation.signs 12 0x312032a993a82196a27661a4a194a67492749174a9647264) = box11136_6_gram8_run0 :=
  box11136_6_gram8_run0_eq

def box11136_6_gram8 : Tree 12 := .close 12 0x312032a993a82196a27661a4a194a67492749174a9647264
private theorem box11136_6_gram8_checked : box11136_6_gram8.checkToFrom row11136Orientation.signs (fun _ => false) box11136_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box11136_6_gram8_run (by decide +kernel)

def box11136_6_gram6 : Tree 12 := .split 18 0xa67474b6a675b6a765a7a67474b6a67586b9b6a765a7a674b964b6a7a675746565a7a674 4 7 (-101027675324610) box11136_6_gram7 box11136_6_gram8
private theorem box11136_6_gram6_checked : box11136_6_gram6.checkToFrom row11136Orientation.signs (fun _ => false) box11136_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11136_6_gram6_run box11136_6_gram6_left_eq box11136_6_gram6_right_eq box11136_6_gram7_checked box11136_6_gram8_checked

def box11136_6_gram0 : Tree 12 := .split 1 0x86b9 4 7 (-131106989750052) box11136_6_gram1 box11136_6_gram6
private theorem box11136_6_gram0_checked : box11136_6_gram0.checkToFrom row11136Orientation.signs (fun _ => false) box11136_6_start = true :=
  Tree.checkToFrom_split_eq box11136_6_gram0_run box11136_6_gram0_left_eq box11136_6_gram0_right_eq box11136_6_gram1_checked box11136_6_gram6_checked

def box11136_6 : CoherenceTree 12 := .box box11136_6_gram0

theorem box11136_6_checked : box11136_6.withAngles row11136Pattern row11136Orientation.signs row11136Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11136Pattern) (s := row11136Orientation.signs) (cuts := row11136Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11136_6_gram0)
    box11136_6_start_eq box11136_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
