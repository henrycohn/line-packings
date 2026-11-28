module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box15.Bounds

/-! # Gram checks for row 10569 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box10569_15_gram14_run : box10569_15_gram0_right.bind (run row10569Orientation.signs 0 0x0) = box10569_15_gram0_right :=
  run_from_zero row10569Orientation.signs 0 box10569_15_gram0_right

private def box10569_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram0_right 0 0 7 8 (84795730577841) false).map Grid.toRows)
private def box10569_15_gram14_left : Option (Grid 12) := box10569_15_gram14_leftRows.map Grid.ofRows
private theorem box10569_15_gram14_left_eq : splitChild? row10569Orientation.signs box10569_15_gram0_right 0 0 7 8 (84795730577841) false = box10569_15_gram14_left := by decide +kernel

private def box10569_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram0_right 0 0 7 8 (84795730577841) true).map Grid.toRows)
private def box10569_15_gram14_right : Option (Grid 12) := box10569_15_gram14_rightRows.map Grid.ofRows
private theorem box10569_15_gram14_right_eq : splitChild? row10569Orientation.signs box10569_15_gram0_right 0 0 7 8 (84795730577841) true = box10569_15_gram14_right := by decide +kernel

private def box10569_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram14_left.bind (run row10569Orientation.signs 14 0x4031431040314310403198744381803198a790a4a874817481734031))).map Grid.toRows)
private def box10569_15_gram15_run0 : Option (Grid 12) := box10569_15_gram15_run0Rows.map Grid.ofRows
private theorem box10569_15_gram15_run0_eq : (box10569_15_gram14_left.bind (run row10569Orientation.signs 14 0x4031431040314310403198744381803198a790a4a874817481734031)) = box10569_15_gram15_run0 := by decide +kernel

private theorem box10569_15_gram15_run : box10569_15_gram14_left.bind (run row10569Orientation.signs 14 0x4031431040314310403198744381803198a790a4a874817481734031) = box10569_15_gram15_run0 :=
  box10569_15_gram15_run0_eq

private def box10569_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram15_run0 0 0 4 11 (-72610256770087) false).map Grid.toRows)
private def box10569_15_gram15_left : Option (Grid 12) := box10569_15_gram15_leftRows.map Grid.ofRows
private theorem box10569_15_gram15_left_eq : splitChild? row10569Orientation.signs box10569_15_gram15_run0 0 0 4 11 (-72610256770087) false = box10569_15_gram15_left := by decide +kernel

private def box10569_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram15_run0 0 0 4 11 (-72610256770087) true).map Grid.toRows)
private def box10569_15_gram15_right : Option (Grid 12) := box10569_15_gram15_rightRows.map Grid.ofRows
private theorem box10569_15_gram15_right_eq : splitChild? row10569Orientation.signs box10569_15_gram15_run0 0 0 4 11 (-72610256770087) true = box10569_15_gram15_right := by decide +kernel

private def box10569_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram15_left.bind (run row10569Orientation.signs 13 0x4031431040314310b7914031431092b6b295b984b18440314310))).map Grid.toRows)
private def box10569_15_gram16_run0 : Option (Grid 12) := box10569_15_gram16_run0Rows.map Grid.ofRows
private theorem box10569_15_gram16_run0_eq : (box10569_15_gram15_left.bind (run row10569Orientation.signs 13 0x4031431040314310b7914031431092b6b295b984b18440314310)) = box10569_15_gram16_run0 := by decide +kernel

private theorem box10569_15_gram16_run : box10569_15_gram15_left.bind (run row10569Orientation.signs 13 0x4031431040314310b7914031431092b6b295b984b18440314310) = box10569_15_gram16_run0 :=
  box10569_15_gram16_run0_eq

private def box10569_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram16_run0 0 0 7 8 (59274807077366) false).map Grid.toRows)
private def box10569_15_gram16_left : Option (Grid 12) := box10569_15_gram16_leftRows.map Grid.ofRows
private theorem box10569_15_gram16_left_eq : splitChild? row10569Orientation.signs box10569_15_gram16_run0 0 0 7 8 (59274807077366) false = box10569_15_gram16_left := by decide +kernel

private def box10569_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram16_run0 0 0 7 8 (59274807077366) true).map Grid.toRows)
private def box10569_15_gram16_right : Option (Grid 12) := box10569_15_gram16_rightRows.map Grid.ofRows
private theorem box10569_15_gram16_right_eq : splitChild? row10569Orientation.signs box10569_15_gram16_run0 0 0 7 8 (59274807077366) true = box10569_15_gram16_right := by decide +kernel

private def box10569_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram16_left.bind (run row10569Orientation.signs 2 0x81748173))).map Grid.toRows)
private def box10569_15_gram17_run0 : Option (Grid 12) := box10569_15_gram17_run0Rows.map Grid.ofRows
private theorem box10569_15_gram17_run0_eq : (box10569_15_gram16_left.bind (run row10569Orientation.signs 2 0x81748173)) = box10569_15_gram17_run0 := by decide +kernel

private theorem box10569_15_gram17_run : box10569_15_gram16_left.bind (run row10569Orientation.signs 2 0x81748173) = box10569_15_gram17_run0 :=
  box10569_15_gram17_run0_eq

def box10569_15_gram17 : Tree 12 := .close 2 0x81748173
private theorem box10569_15_gram17_checked : box10569_15_gram17.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box10569_15_gram17_run (by decide +kernel)

private def box10569_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram16_right.bind (run row10569Orientation.signs 32 0x72b172919231723021303210b2962193708332909230932093a8a39792b6b291903172902130932092b6b29190313290932092b6b2919031932092b6b29192b6b291b174b9a8b7a893a8a38791a4a894b78490849874a1747183))).map Grid.toRows)
private def box10569_15_gram18_run0 : Option (Grid 12) := box10569_15_gram18_run0Rows.map Grid.ofRows
private theorem box10569_15_gram18_run0_eq : (box10569_15_gram16_right.bind (run row10569Orientation.signs 32 0x72b172919231723021303210b2962193708332909230932093a8a39792b6b291903172902130932092b6b29190313290932092b6b2919031932092b6b29192b6b291b174b9a8b7a893a8a38791a4a894b78490849874a1747183)) = box10569_15_gram18_run0 := by decide +kernel

private def box10569_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram18_run0.bind (run row10569Orientation.signs 13 0x72b172919231723021303210b2962193708332909230932093a8))).map Grid.toRows)
private def box10569_15_gram18_run32 : Option (Grid 12) := box10569_15_gram18_run32Rows.map Grid.ofRows
private theorem box10569_15_gram18_run32_eq : (box10569_15_gram18_run0.bind (run row10569Orientation.signs 13 0x72b172919231723021303210b2962193708332909230932093a8)) = box10569_15_gram18_run32 := by decide +kernel

private theorem box10569_15_gram18_run : box10569_15_gram16_right.bind (run row10569Orientation.signs 45 0x72b172919231723021303210b2962193708332909230932093a8a39792b6b291903172902130932092b6b29190313290932092b6b2919031932092b6b29192b6b291b174b9a8b7a893a8a38791a4a894b78490849874a1747183) = box10569_15_gram18_run32 :=
  run_from_eq row10569Orientation.signs 32 13 0x72b172919231723021303210b2962193708332909230932093a8a39792b6b291903172902130932092b6b29190313290932092b6b2919031932092b6b29192b6b291b174b9a8b7a893a8a38791a4a894b78490849874a1747183 box10569_15_gram18_run0_eq (box10569_15_gram18_run32_eq)

def box10569_15_gram18 : Tree 12 := .close 45 0x72b172919231723021303210b2962193708332909230932093a8a39792b6b291903172902130932092b6b29190313290932092b6b2919031932092b6b29192b6b291b174b9a8b7a893a8a38791a4a894b78490849874a1747183
private theorem box10569_15_gram18_checked : box10569_15_gram18.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box10569_15_gram18_run (by decide +kernel)

def box10569_15_gram16 : Tree 12 := .split 13 0x4031431040314310b7914031431092b6b295b984b18440314310 7 8 (59274807077366) box10569_15_gram17 box10569_15_gram18
private theorem box10569_15_gram16_checked : box10569_15_gram16.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box10569_15_gram16_run box10569_15_gram16_left_eq box10569_15_gram16_right_eq box10569_15_gram17_checked box10569_15_gram18_checked

private theorem box10569_15_gram19_run : box10569_15_gram15_right.bind (run row10569Orientation.signs 0 0x0) = box10569_15_gram15_right :=
  run_from_zero row10569Orientation.signs 0 box10569_15_gram15_right

private def box10569_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram15_right 0 0 7 8 (59274807077366) false).map Grid.toRows)
private def box10569_15_gram19_left : Option (Grid 12) := box10569_15_gram19_leftRows.map Grid.ofRows
private theorem box10569_15_gram19_left_eq : splitChild? row10569Orientation.signs box10569_15_gram15_right 0 0 7 8 (59274807077366) false = box10569_15_gram19_left := by decide +kernel

private def box10569_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram15_right 0 0 7 8 (59274807077366) true).map Grid.toRows)
private def box10569_15_gram19_right : Option (Grid 12) := box10569_15_gram19_rightRows.map Grid.ofRows
private theorem box10569_15_gram19_right_eq : splitChild? row10569Orientation.signs box10569_15_gram15_right 0 0 7 8 (59274807077366) true = box10569_15_gram19_right := by decide +kernel

private def box10569_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram19_left.bind (run row10569Orientation.signs 2 0x81748173))).map Grid.toRows)
private def box10569_15_gram20_run0 : Option (Grid 12) := box10569_15_gram20_run0Rows.map Grid.ofRows
private theorem box10569_15_gram20_run0_eq : (box10569_15_gram19_left.bind (run row10569Orientation.signs 2 0x81748173)) = box10569_15_gram20_run0 := by decide +kernel

private theorem box10569_15_gram20_run : box10569_15_gram19_left.bind (run row10569Orientation.signs 2 0x81748173) = box10569_15_gram20_run0 :=
  box10569_15_gram20_run0_eq

def box10569_15_gram20 : Tree 12 := .close 2 0x81748173
private theorem box10569_15_gram20_checked : box10569_15_gram20.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box10569_15_gram20_run (by decide +kernel)

private def box10569_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram19_right.bind (run row10569Orientation.signs 6 0xba85a89485949874a1747183))).map Grid.toRows)
private def box10569_15_gram21_run0 : Option (Grid 12) := box10569_15_gram21_run0Rows.map Grid.ofRows
private theorem box10569_15_gram21_run0_eq : (box10569_15_gram19_right.bind (run row10569Orientation.signs 6 0xba85a89485949874a1747183)) = box10569_15_gram21_run0 := by decide +kernel

private theorem box10569_15_gram21_run : box10569_15_gram19_right.bind (run row10569Orientation.signs 6 0xba85a89485949874a1747183) = box10569_15_gram21_run0 :=
  box10569_15_gram21_run0_eq

private def box10569_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram21_run0 0 0 4 11 (-51243314361845) false).map Grid.toRows)
private def box10569_15_gram21_left : Option (Grid 12) := box10569_15_gram21_leftRows.map Grid.ofRows
private theorem box10569_15_gram21_left_eq : splitChild? row10569Orientation.signs box10569_15_gram21_run0 0 0 4 11 (-51243314361845) false = box10569_15_gram21_left := by decide +kernel

private def box10569_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram21_run0 0 0 4 11 (-51243314361845) true).map Grid.toRows)
private def box10569_15_gram21_right : Option (Grid 12) := box10569_15_gram21_rightRows.map Grid.ofRows
private theorem box10569_15_gram21_right_eq : splitChild? row10569Orientation.signs box10569_15_gram21_run0 0 0 4 11 (-51243314361845) true = box10569_15_gram21_right := by decide +kernel

private theorem box10569_15_gram22_run : box10569_15_gram21_left.bind (run row10569Orientation.signs 0 0x0) = box10569_15_gram21_left :=
  run_from_zero row10569Orientation.signs 0 box10569_15_gram21_left

private def box10569_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram21_left 0 0 7 8 (72035268827603) false).map Grid.toRows)
private def box10569_15_gram22_left : Option (Grid 12) := box10569_15_gram22_leftRows.map Grid.ofRows
private theorem box10569_15_gram22_left_eq : splitChild? row10569Orientation.signs box10569_15_gram21_left 0 0 7 8 (72035268827603) false = box10569_15_gram22_left := by decide +kernel

private def box10569_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram21_left 0 0 7 8 (72035268827603) true).map Grid.toRows)
private def box10569_15_gram22_right : Option (Grid 12) := box10569_15_gram22_rightRows.map Grid.ofRows
private theorem box10569_15_gram22_right_eq : splitChild? row10569Orientation.signs box10569_15_gram21_left 0 0 7 8 (72035268827603) true = box10569_15_gram22_right := by decide +kernel

private def box10569_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram22_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_15_gram23_run0 : Option (Grid 12) := box10569_15_gram23_run0Rows.map Grid.ofRows
private theorem box10569_15_gram23_run0_eq : (box10569_15_gram22_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_15_gram23_run0 := by decide +kernel

private theorem box10569_15_gram23_run : box10569_15_gram22_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_15_gram23_run0 :=
  box10569_15_gram23_run0_eq

def box10569_15_gram23 : Tree 12 := .close 2 0x30414387
private theorem box10569_15_gram23_checked : box10569_15_gram23.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box10569_15_gram23_run (by decide +kernel)

private def box10569_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram22_right.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_15_gram24_run0 : Option (Grid 12) := box10569_15_gram24_run0Rows.map Grid.ofRows
private theorem box10569_15_gram24_run0_eq : (box10569_15_gram22_right.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_15_gram24_run0 := by decide +kernel

private theorem box10569_15_gram24_run : box10569_15_gram22_right.bind (run row10569Orientation.signs 2 0x30414387) = box10569_15_gram24_run0 :=
  box10569_15_gram24_run0_eq

def box10569_15_gram24 : Tree 12 := .close 2 0x30414387
private theorem box10569_15_gram24_checked : box10569_15_gram24.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box10569_15_gram24_run (by decide +kernel)

def box10569_15_gram22 : Tree 12 := .split 0 0x0 7 8 (72035268827603) box10569_15_gram23 box10569_15_gram24
private theorem box10569_15_gram22_checked : box10569_15_gram22.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box10569_15_gram22_run box10569_15_gram22_left_eq box10569_15_gram22_right_eq box10569_15_gram23_checked box10569_15_gram24_checked

private def box10569_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram21_right.bind (run row10569Orientation.signs 32 0xa821a2802130321021a88296a2b586a292b1b2a182a12130321021a882b6a2b5b1a4b2a12130321021baba85b1a485baa2b5b1a5ba8551a486ba85bab2a6ba94b984b184))).map Grid.toRows)
private def box10569_15_gram25_run0 : Option (Grid 12) := box10569_15_gram25_run0Rows.map Grid.ofRows
private theorem box10569_15_gram25_run0_eq : (box10569_15_gram21_right.bind (run row10569Orientation.signs 32 0xa821a2802130321021a88296a2b586a292b1b2a182a12130321021a882b6a2b5b1a4b2a12130321021baba85b1a485baa2b5b1a5ba8551a486ba85bab2a6ba94b984b184)) = box10569_15_gram25_run0 := by decide +kernel

private def box10569_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram25_run0.bind (run row10569Orientation.signs 2 0xa821a280))).map Grid.toRows)
private def box10569_15_gram25_run32 : Option (Grid 12) := box10569_15_gram25_run32Rows.map Grid.ofRows
private theorem box10569_15_gram25_run32_eq : (box10569_15_gram25_run0.bind (run row10569Orientation.signs 2 0xa821a280)) = box10569_15_gram25_run32 := by decide +kernel

private theorem box10569_15_gram25_run : box10569_15_gram21_right.bind (run row10569Orientation.signs 34 0xa821a2802130321021a88296a2b586a292b1b2a182a12130321021a882b6a2b5b1a4b2a12130321021baba85b1a485baa2b5b1a5ba8551a486ba85bab2a6ba94b984b184) = box10569_15_gram25_run32 :=
  run_from_eq row10569Orientation.signs 32 2 0xa821a2802130321021a88296a2b586a292b1b2a182a12130321021a882b6a2b5b1a4b2a12130321021baba85b1a485baa2b5b1a5ba8551a486ba85bab2a6ba94b984b184 box10569_15_gram25_run0_eq (box10569_15_gram25_run32_eq)

def box10569_15_gram25 : Tree 12 := .close 34 0xa821a2802130321021a88296a2b586a292b1b2a182a12130321021a882b6a2b5b1a4b2a12130321021baba85b1a485baa2b5b1a5ba8551a486ba85bab2a6ba94b984b184
private theorem box10569_15_gram25_checked : box10569_15_gram25.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box10569_15_gram25_run (by decide +kernel)

def box10569_15_gram21 : Tree 12 := .split 6 0xba85a89485949874a1747183 4 11 (-51243314361845) box10569_15_gram22 box10569_15_gram25
private theorem box10569_15_gram21_checked : box10569_15_gram21.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box10569_15_gram21_run box10569_15_gram21_left_eq box10569_15_gram21_right_eq box10569_15_gram22_checked box10569_15_gram25_checked

def box10569_15_gram19 : Tree 12 := .split 0 0x0 7 8 (59274807077366) box10569_15_gram20 box10569_15_gram21
private theorem box10569_15_gram19_checked : box10569_15_gram19.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box10569_15_gram19_run box10569_15_gram19_left_eq box10569_15_gram19_right_eq box10569_15_gram20_checked box10569_15_gram21_checked

def box10569_15_gram15 : Tree 12 := .split 14 0x4031431040314310403198744381803198a790a4a874817481734031 4 11 (-72610256770087) box10569_15_gram16 box10569_15_gram19
private theorem box10569_15_gram15_checked : box10569_15_gram15.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box10569_15_gram15_run box10569_15_gram15_left_eq box10569_15_gram15_right_eq box10569_15_gram16_checked box10569_15_gram19_checked

private def box10569_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram14_right.bind (run row10569Orientation.signs 2 0x87a39874))).map Grid.toRows)
private def box10569_15_gram26_run0 : Option (Grid 12) := box10569_15_gram26_run0Rows.map Grid.ofRows
private theorem box10569_15_gram26_run0_eq : (box10569_15_gram14_right.bind (run row10569Orientation.signs 2 0x87a39874)) = box10569_15_gram26_run0 := by decide +kernel

private theorem box10569_15_gram26_run : box10569_15_gram14_right.bind (run row10569Orientation.signs 2 0x87a39874) = box10569_15_gram26_run0 :=
  box10569_15_gram26_run0_eq

private def box10569_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram26_run0 0 0 4 11 (-72610256770087) false).map Grid.toRows)
private def box10569_15_gram26_left : Option (Grid 12) := box10569_15_gram26_leftRows.map Grid.ofRows
private theorem box10569_15_gram26_left_eq : splitChild? row10569Orientation.signs box10569_15_gram26_run0 0 0 4 11 (-72610256770087) false = box10569_15_gram26_left := by decide +kernel

private def box10569_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram26_run0 0 0 4 11 (-72610256770087) true).map Grid.toRows)
private def box10569_15_gram26_right : Option (Grid 12) := box10569_15_gram26_rightRows.map Grid.ofRows
private theorem box10569_15_gram26_right_eq : splitChild? row10569Orientation.signs box10569_15_gram26_run0 0 0 4 11 (-72610256770087) true = box10569_15_gram26_right := by decide +kernel

private theorem box10569_15_gram27_run : box10569_15_gram26_left.bind (run row10569Orientation.signs 0 0x0) = box10569_15_gram26_left :=
  run_from_zero row10569Orientation.signs 0 box10569_15_gram26_left

private def box10569_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram26_left 0 0 7 8 (109025297269214) false).map Grid.toRows)
private def box10569_15_gram27_left : Option (Grid 12) := box10569_15_gram27_leftRows.map Grid.ofRows
private theorem box10569_15_gram27_left_eq : splitChild? row10569Orientation.signs box10569_15_gram26_left 0 0 7 8 (109025297269214) false = box10569_15_gram27_left := by decide +kernel

private def box10569_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram26_left 0 0 7 8 (109025297269214) true).map Grid.toRows)
private def box10569_15_gram27_right : Option (Grid 12) := box10569_15_gram27_rightRows.map Grid.ofRows
private theorem box10569_15_gram27_right_eq : splitChild? row10569Orientation.signs box10569_15_gram26_left 0 0 7 8 (109025297269214) true = box10569_15_gram27_right := by decide +kernel

private def box10569_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram27_left.bind (run row10569Orientation.signs 14 0x438040314380b794b984987440317230b7a898a74387a87481747083))).map Grid.toRows)
private def box10569_15_gram28_run0 : Option (Grid 12) := box10569_15_gram28_run0Rows.map Grid.ofRows
private theorem box10569_15_gram28_run0_eq : (box10569_15_gram27_left.bind (run row10569Orientation.signs 14 0x438040314380b794b984987440317230b7a898a74387a87481747083)) = box10569_15_gram28_run0 := by decide +kernel

private theorem box10569_15_gram28_run : box10569_15_gram27_left.bind (run row10569Orientation.signs 14 0x438040314380b794b984987440317230b7a898a74387a87481747083) = box10569_15_gram28_run0 :=
  box10569_15_gram28_run0_eq

private def box10569_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram28_run0 0 0 4 11 (-93977199178330) false).map Grid.toRows)
private def box10569_15_gram28_left : Option (Grid 12) := box10569_15_gram28_leftRows.map Grid.ofRows
private theorem box10569_15_gram28_left_eq : splitChild? row10569Orientation.signs box10569_15_gram28_run0 0 0 4 11 (-93977199178330) false = box10569_15_gram28_left := by decide +kernel

private def box10569_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram28_run0 0 0 4 11 (-93977199178330) true).map Grid.toRows)
private def box10569_15_gram28_right : Option (Grid 12) := box10569_15_gram28_rightRows.map Grid.ofRows
private theorem box10569_15_gram28_right_eq : splitChild? row10569Orientation.signs box10569_15_gram28_run0 0 0 4 11 (-93977199178330) true = box10569_15_gram28_right := by decide +kernel

private def box10569_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram28_left.bind (run row10569Orientation.signs 32 0xb721b7402130321040b821b7b084b172b062703272912130321021b972a892b6b2918291823182302130321021b960a892b6b784b29186ba92b6b295ba94b794b984b184b174))).map Grid.toRows)
private def box10569_15_gram29_run0 : Option (Grid 12) := box10569_15_gram29_run0Rows.map Grid.ofRows
private theorem box10569_15_gram29_run0_eq : (box10569_15_gram28_left.bind (run row10569Orientation.signs 32 0xb721b7402130321040b821b7b084b172b062703272912130321021b972a892b6b2918291823182302130321021b960a892b6b784b29186ba92b6b295ba94b794b984b184b174)) = box10569_15_gram29_run0 := by decide +kernel

private def box10569_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram29_run0.bind (run row10569Orientation.signs 3 0xb721b7402130))).map Grid.toRows)
private def box10569_15_gram29_run32 : Option (Grid 12) := box10569_15_gram29_run32Rows.map Grid.ofRows
private theorem box10569_15_gram29_run32_eq : (box10569_15_gram29_run0.bind (run row10569Orientation.signs 3 0xb721b7402130)) = box10569_15_gram29_run32 := by decide +kernel

private theorem box10569_15_gram29_run : box10569_15_gram28_left.bind (run row10569Orientation.signs 35 0xb721b7402130321040b821b7b084b172b062703272912130321021b972a892b6b2918291823182302130321021b960a892b6b784b29186ba92b6b295ba94b794b984b184b174) = box10569_15_gram29_run32 :=
  run_from_eq row10569Orientation.signs 32 3 0xb721b7402130321040b821b7b084b172b062703272912130321021b972a892b6b2918291823182302130321021b960a892b6b784b29186ba92b6b295ba94b794b984b184b174 box10569_15_gram29_run0_eq (box10569_15_gram29_run32_eq)

def box10569_15_gram29 : Tree 12 := .close 35 0xb721b7402130321040b821b7b084b172b062703272912130321021b972a892b6b2918291823182302130321021b960a892b6b784b29186ba92b6b295ba94b794b984b184b174
private theorem box10569_15_gram29_checked : box10569_15_gram29.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box10569_15_gram29_run (by decide +kernel)

private def box10569_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram28_right.bind (run row10569Orientation.signs 3 0xb073b387b784))).map Grid.toRows)
private def box10569_15_gram30_run0 : Option (Grid 12) := box10569_15_gram30_run0Rows.map Grid.ofRows
private theorem box10569_15_gram30_run0_eq : (box10569_15_gram28_right.bind (run row10569Orientation.signs 3 0xb073b387b784)) = box10569_15_gram30_run0 := by decide +kernel

private theorem box10569_15_gram30_run : box10569_15_gram28_right.bind (run row10569Orientation.signs 3 0xb073b387b784) = box10569_15_gram30_run0 :=
  box10569_15_gram30_run0_eq

private def box10569_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram30_run0 0 0 7 8 (96910513923527) false).map Grid.toRows)
private def box10569_15_gram30_left : Option (Grid 12) := box10569_15_gram30_leftRows.map Grid.ofRows
private theorem box10569_15_gram30_left_eq : splitChild? row10569Orientation.signs box10569_15_gram30_run0 0 0 7 8 (96910513923527) false = box10569_15_gram30_left := by decide +kernel

private def box10569_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram30_run0 0 0 7 8 (96910513923527) true).map Grid.toRows)
private def box10569_15_gram30_right : Option (Grid 12) := box10569_15_gram30_rightRows.map Grid.ofRows
private theorem box10569_15_gram30_right_eq : splitChild? row10569Orientation.signs box10569_15_gram30_run0 0 0 7 8 (96910513923527) true = box10569_15_gram30_right := by decide +kernel

private def box10569_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram30_left.bind (run row10569Orientation.signs 22 0xb0747043b04242314031b24032404310421042b6b09660b490a4b084a043403164b94387b295b984b7849874))).map Grid.toRows)
private def box10569_15_gram31_run0 : Option (Grid 12) := box10569_15_gram31_run0Rows.map Grid.ofRows
private theorem box10569_15_gram31_run0_eq : (box10569_15_gram30_left.bind (run row10569Orientation.signs 22 0xb0747043b04242314031b24032404310421042b6b09660b490a4b084a043403164b94387b295b984b7849874)) = box10569_15_gram31_run0 := by decide +kernel

private theorem box10569_15_gram31_run : box10569_15_gram30_left.bind (run row10569Orientation.signs 22 0xb0747043b04242314031b24032404310421042b6b09660b490a4b084a043403164b94387b295b984b7849874) = box10569_15_gram31_run0 :=
  box10569_15_gram31_run0_eq

def box10569_15_gram31 : Tree 12 := .close 22 0xb0747043b04242314031b24032404310421042b6b09660b490a4b084a043403164b94387b295b984b7849874
private theorem box10569_15_gram31_checked : box10569_15_gram31.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box10569_15_gram31_run (by decide +kernel)

private def box10569_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram30_right.bind (run row10569Orientation.signs 32 0xb09690a4b0849084a07480737043609292b1b27180314031724021304310321021b960a8b19892b642b672b491a490a4a1748174a07472a37183b243814370434231403121a0329092302130431090a4b38490849374a174817480a371838143a043a0418031403132404310421090a4a174817442a37183403143878174718393a843a8a387b984a874987481747183))).map Grid.toRows)
private def box10569_15_gram32_run0 : Option (Grid 12) := box10569_15_gram32_run0Rows.map Grid.ofRows
private theorem box10569_15_gram32_run0_eq : (box10569_15_gram30_right.bind (run row10569Orientation.signs 32 0xb09690a4b0849084a07480737043609292b1b27180314031724021304310321021b960a8b19892b642b672b491a490a4a1748174a07472a37183b243814370434231403121a0329092302130431090a4b38490849374a174817480a371838143a043a0418031403132404310421090a4a174817442a37183403143878174718393a843a8a387b984a874987481747183)) = box10569_15_gram32_run0 := by decide +kernel

private def box10569_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram32_run0.bind (run row10569Orientation.signs 32 0xb09690a4b0849084a07480737043609292b1b27180314031724021304310321021b960a8b19892b642b672b491a490a4a1748174a07472a37183b243814370434231403121a0329092302130431090a4))).map Grid.toRows)
private def box10569_15_gram32_run32 : Option (Grid 12) := box10569_15_gram32_run32Rows.map Grid.ofRows
private theorem box10569_15_gram32_run32_eq : (box10569_15_gram32_run0.bind (run row10569Orientation.signs 32 0xb09690a4b0849084a07480737043609292b1b27180314031724021304310321021b960a8b19892b642b672b491a490a4a1748174a07472a37183b243814370434231403121a0329092302130431090a4)) = box10569_15_gram32_run32 := by decide +kernel

private def box10569_15_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram32_run32.bind (run row10569Orientation.signs 8 0xb09690a4b0849084a074807370436092))).map Grid.toRows)
private def box10569_15_gram32_run64 : Option (Grid 12) := box10569_15_gram32_run64Rows.map Grid.ofRows
private theorem box10569_15_gram32_run64_eq : (box10569_15_gram32_run32.bind (run row10569Orientation.signs 8 0xb09690a4b0849084a074807370436092)) = box10569_15_gram32_run64 := by decide +kernel

private theorem box10569_15_gram32_run : box10569_15_gram30_right.bind (run row10569Orientation.signs 72 0xb09690a4b0849084a07480737043609292b1b27180314031724021304310321021b960a8b19892b642b672b491a490a4a1748174a07472a37183b243814370434231403121a0329092302130431090a4b38490849374a174817480a371838143a043a0418031403132404310421090a4a174817442a37183403143878174718393a843a8a387b984a874987481747183) = box10569_15_gram32_run64 :=
  run_from_eq row10569Orientation.signs 32 40 0xb09690a4b0849084a07480737043609292b1b27180314031724021304310321021b960a8b19892b642b672b491a490a4a1748174a07472a37183b243814370434231403121a0329092302130431090a4b38490849374a174817480a371838143a043a0418031403132404310421090a4a174817442a37183403143878174718393a843a8a387b984a874987481747183 box10569_15_gram32_run0_eq (run_from_eq row10569Orientation.signs 32 8 0xb09690a4b0849084a07480737043609292b1b27180314031724021304310321021b960a8b19892b642b672b491a490a4a1748174a07472a37183b243814370434231403121a0329092302130431090a4 box10569_15_gram32_run32_eq (box10569_15_gram32_run64_eq))

def box10569_15_gram32 : Tree 12 := .close 72 0xb09690a4b0849084a07480737043609292b1b27180314031724021304310321021b960a8b19892b642b672b491a490a4a1748174a07472a37183b243814370434231403121a0329092302130431090a4b38490849374a174817480a371838143a043a0418031403132404310421090a4a174817442a37183403143878174718393a843a8a387b984a874987481747183
private theorem box10569_15_gram32_checked : box10569_15_gram32.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box10569_15_gram32_run (by decide +kernel)

def box10569_15_gram30 : Tree 12 := .split 3 0xb073b387b784 7 8 (96910513923527) box10569_15_gram31 box10569_15_gram32
private theorem box10569_15_gram30_checked : box10569_15_gram30.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box10569_15_gram30_run box10569_15_gram30_left_eq box10569_15_gram30_right_eq box10569_15_gram31_checked box10569_15_gram32_checked

def box10569_15_gram28 : Tree 12 := .split 14 0x438040314380b794b984987440317230b7a898a74387a87481747083 4 11 (-93977199178330) box10569_15_gram29 box10569_15_gram30
private theorem box10569_15_gram28_checked : box10569_15_gram28.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box10569_15_gram28_run box10569_15_gram28_left_eq box10569_15_gram28_right_eq box10569_15_gram29_checked box10569_15_gram30_checked

private def box10569_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram27_right.bind (run row10569Orientation.signs 14 0xa387b0a6a041a17487a37183632075a860a8a387b98498748174a873))).map Grid.toRows)
private def box10569_15_gram33_run0 : Option (Grid 12) := box10569_15_gram33_run0Rows.map Grid.ofRows
private theorem box10569_15_gram33_run0_eq : (box10569_15_gram27_right.bind (run row10569Orientation.signs 14 0xa387b0a6a041a17487a37183632075a860a8a387b98498748174a873)) = box10569_15_gram33_run0 := by decide +kernel

private theorem box10569_15_gram33_run : box10569_15_gram27_right.bind (run row10569Orientation.signs 14 0xa387b0a6a041a17487a37183632075a860a8a387b98498748174a873) = box10569_15_gram33_run0 :=
  box10569_15_gram33_run0_eq

private def box10569_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram33_run0 0 0 4 11 (-93977199178330) false).map Grid.toRows)
private def box10569_15_gram33_left : Option (Grid 12) := box10569_15_gram33_leftRows.map Grid.ofRows
private theorem box10569_15_gram33_left_eq : splitChild? row10569Orientation.signs box10569_15_gram33_run0 0 0 4 11 (-93977199178330) false = box10569_15_gram33_left := by decide +kernel

private def box10569_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram33_run0 0 0 4 11 (-93977199178330) true).map Grid.toRows)
private def box10569_15_gram33_right : Option (Grid 12) := box10569_15_gram33_rightRows.map Grid.ofRows
private theorem box10569_15_gram33_right_eq : splitChild? row10569Orientation.signs box10569_15_gram33_run0 0 0 4 11 (-93977199178330) true = box10569_15_gram33_right := by decide +kernel

private def box10569_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram33_left.bind (run row10569Orientation.signs 32 0x213090a4329092309031403193a893a7a3974397438790a487a3a041403193a893a7a3974397438791a4a174718393a893a7a39787a393a893a7a39793a893a7a39793a893a7))).map Grid.toRows)
private def box10569_15_gram34_run0 : Option (Grid 12) := box10569_15_gram34_run0Rows.map Grid.ofRows
private theorem box10569_15_gram34_run0_eq : (box10569_15_gram33_left.bind (run row10569Orientation.signs 32 0x213090a4329092309031403193a893a7a3974397438790a487a3a041403193a893a7a3974397438791a4a174718393a893a7a39787a393a893a7a39793a893a7a39793a893a7)) = box10569_15_gram34_run0 := by decide +kernel

private def box10569_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram34_run0.bind (run row10569Orientation.signs 3 0x213090a43290))).map Grid.toRows)
private def box10569_15_gram34_run32 : Option (Grid 12) := box10569_15_gram34_run32Rows.map Grid.ofRows
private theorem box10569_15_gram34_run32_eq : (box10569_15_gram34_run0.bind (run row10569Orientation.signs 3 0x213090a43290)) = box10569_15_gram34_run32 := by decide +kernel

private theorem box10569_15_gram34_run : box10569_15_gram33_left.bind (run row10569Orientation.signs 35 0x213090a4329092309031403193a893a7a3974397438790a487a3a041403193a893a7a3974397438791a4a174718393a893a7a39787a393a893a7a39793a893a7a39793a893a7) = box10569_15_gram34_run32 :=
  run_from_eq row10569Orientation.signs 32 3 0x213090a4329092309031403193a893a7a3974397438790a487a3a041403193a893a7a3974397438791a4a174718393a893a7a39787a393a893a7a39793a893a7a39793a893a7 box10569_15_gram34_run0_eq (box10569_15_gram34_run32_eq)

private def box10569_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram34_run32 0 0 4 11 (-104660670382451) false).map Grid.toRows)
private def box10569_15_gram34_left : Option (Grid 12) := box10569_15_gram34_leftRows.map Grid.ofRows
private theorem box10569_15_gram34_left_eq : splitChild? row10569Orientation.signs box10569_15_gram34_run32 0 0 4 11 (-104660670382451) false = box10569_15_gram34_left := by decide +kernel

private def box10569_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram34_run32 0 0 4 11 (-104660670382451) true).map Grid.toRows)
private def box10569_15_gram34_right : Option (Grid 12) := box10569_15_gram34_rightRows.map Grid.ofRows
private theorem box10569_15_gram34_right_eq : splitChild? row10569Orientation.signs box10569_15_gram34_run32 0 0 4 11 (-104660670382451) true = box10569_15_gram34_right := by decide +kernel

private def box10569_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram34_left.bind (run row10569Orientation.signs 5 0xb74186bab2a6ba94b184))).map Grid.toRows)
private def box10569_15_gram35_run0 : Option (Grid 12) := box10569_15_gram35_run0Rows.map Grid.ofRows
private theorem box10569_15_gram35_run0_eq : (box10569_15_gram34_left.bind (run row10569Orientation.signs 5 0xb74186bab2a6ba94b184)) = box10569_15_gram35_run0 := by decide +kernel

private theorem box10569_15_gram35_run : box10569_15_gram34_left.bind (run row10569Orientation.signs 5 0xb74186bab2a6ba94b184) = box10569_15_gram35_run0 :=
  box10569_15_gram35_run0_eq

private def box10569_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram35_run0 0 0 7 8 (117025421627431) false).map Grid.toRows)
private def box10569_15_gram35_left : Option (Grid 12) := box10569_15_gram35_leftRows.map Grid.ofRows
private theorem box10569_15_gram35_left_eq : splitChild? row10569Orientation.signs box10569_15_gram35_run0 0 0 7 8 (117025421627431) false = box10569_15_gram35_left := by decide +kernel

private def box10569_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram35_run0 0 0 7 8 (117025421627431) true).map Grid.toRows)
private def box10569_15_gram35_right : Option (Grid 12) := box10569_15_gram35_rightRows.map Grid.ofRows
private theorem box10569_15_gram35_right_eq : splitChild? row10569Orientation.signs box10569_15_gram35_run0 0 0 7 8 (117025421627431) true = box10569_15_gram35_right := by decide +kernel

private def box10569_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram35_left.bind (run row10569Orientation.signs 22 0x21b992b6b29691a4b984b1849874a1748174718392b1b971b271723072b598a4b784b184a874817471837083))).map Grid.toRows)
private def box10569_15_gram36_run0 : Option (Grid 12) := box10569_15_gram36_run0Rows.map Grid.ofRows
private theorem box10569_15_gram36_run0_eq : (box10569_15_gram35_left.bind (run row10569Orientation.signs 22 0x21b992b6b29691a4b984b1849874a1748174718392b1b971b271723072b598a4b784b184a874817471837083)) = box10569_15_gram36_run0 := by decide +kernel

private theorem box10569_15_gram36_run : box10569_15_gram35_left.bind (run row10569Orientation.signs 22 0x21b992b6b29691a4b984b1849874a1748174718392b1b971b271723072b598a4b784b184a874817471837083) = box10569_15_gram36_run0 :=
  box10569_15_gram36_run0_eq

def box10569_15_gram36 : Tree 12 := .close 22 0x21b992b6b29691a4b984b1849874a1748174718392b1b971b271723072b598a4b784b184a874817471837083
private theorem box10569_15_gram36_checked : box10569_15_gram36.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box10569_15_gram36_run (by decide +kernel)

private def box10569_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram35_right.bind (run row10569Orientation.signs 32 0x321032ba21b9b3a8b198a39792b6b296a2b591a481a4ba94b984a174b2937183926392b1b29163903290923063bab9a8b3a893a860a8ba98b19893a7a38798a491a481a4ba84b984b1849874a17481747183a873))).map Grid.toRows)
private def box10569_15_gram37_run0 : Option (Grid 12) := box10569_15_gram37_run0Rows.map Grid.ofRows
private theorem box10569_15_gram37_run0_eq : (box10569_15_gram35_right.bind (run row10569Orientation.signs 32 0x321032ba21b9b3a8b198a39792b6b296a2b591a481a4ba94b984a174b2937183926392b1b29163903290923063bab9a8b3a893a860a8ba98b19893a7a38798a491a481a4ba84b984b1849874a17481747183a873)) = box10569_15_gram37_run0 := by decide +kernel

private def box10569_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram37_run0.bind (run row10569Orientation.signs 10 0x321032ba21b9b3a8b198a39792b6b296a2b591a4))).map Grid.toRows)
private def box10569_15_gram37_run32 : Option (Grid 12) := box10569_15_gram37_run32Rows.map Grid.ofRows
private theorem box10569_15_gram37_run32_eq : (box10569_15_gram37_run0.bind (run row10569Orientation.signs 10 0x321032ba21b9b3a8b198a39792b6b296a2b591a4)) = box10569_15_gram37_run32 := by decide +kernel

private theorem box10569_15_gram37_run : box10569_15_gram35_right.bind (run row10569Orientation.signs 42 0x321032ba21b9b3a8b198a39792b6b296a2b591a481a4ba94b984a174b2937183926392b1b29163903290923063bab9a8b3a893a860a8ba98b19893a7a38798a491a481a4ba84b984b1849874a17481747183a873) = box10569_15_gram37_run32 :=
  run_from_eq row10569Orientation.signs 32 10 0x321032ba21b9b3a8b198a39792b6b296a2b591a481a4ba94b984a174b2937183926392b1b29163903290923063bab9a8b3a893a860a8ba98b19893a7a38798a491a481a4ba84b984b1849874a17481747183a873 box10569_15_gram37_run0_eq (box10569_15_gram37_run32_eq)

def box10569_15_gram37 : Tree 12 := .close 42 0x321032ba21b9b3a8b198a39792b6b296a2b591a481a4ba94b984a174b2937183926392b1b29163903290923063bab9a8b3a893a860a8ba98b19893a7a38798a491a481a4ba84b984b1849874a17481747183a873
private theorem box10569_15_gram37_checked : box10569_15_gram37.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box10569_15_gram37_run (by decide +kernel)

def box10569_15_gram35 : Tree 12 := .split 5 0xb74186bab2a6ba94b184 7 8 (117025421627431) box10569_15_gram36 box10569_15_gram37
private theorem box10569_15_gram35_checked : box10569_15_gram35.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box10569_15_gram35_run box10569_15_gram35_left_eq box10569_15_gram35_right_eq box10569_15_gram36_checked box10569_15_gram37_checked

private def box10569_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram34_right.bind (run row10569Orientation.signs 5 0xb791b2a6ba94b984b184))).map Grid.toRows)
private def box10569_15_gram38_run0 : Option (Grid 12) := box10569_15_gram38_run0Rows.map Grid.ofRows
private theorem box10569_15_gram38_run0_eq : (box10569_15_gram34_right.bind (run row10569Orientation.signs 5 0xb791b2a6ba94b984b184)) = box10569_15_gram38_run0 := by decide +kernel

private theorem box10569_15_gram38_run : box10569_15_gram34_right.bind (run row10569Orientation.signs 5 0xb791b2a6ba94b984b184) = box10569_15_gram38_run0 :=
  box10569_15_gram38_run0_eq

private def box10569_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram38_run0 0 0 7 8 (117025421627431) false).map Grid.toRows)
private def box10569_15_gram38_left : Option (Grid 12) := box10569_15_gram38_leftRows.map Grid.ofRows
private theorem box10569_15_gram38_left_eq : splitChild? row10569Orientation.signs box10569_15_gram38_run0 0 0 7 8 (117025421627431) false = box10569_15_gram38_left := by decide +kernel

private def box10569_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram38_run0 0 0 7 8 (117025421627431) true).map Grid.toRows)
private def box10569_15_gram38_right : Option (Grid 12) := box10569_15_gram38_rightRows.map Grid.ofRows
private theorem box10569_15_gram38_right_eq : splitChild? row10569Orientation.signs box10569_15_gram38_run0 0 0 7 8 (117025421627431) true = box10569_15_gram38_right := by decide +kernel

private def box10569_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram38_left.bind (run row10569Orientation.signs 32 0xb93292b1b291b921b2902130321021b992b6b296b09690a4b984b384b184b08498748174718392b1b971b27140317230438772b598a4b784b184a874817471837083))).map Grid.toRows)
private def box10569_15_gram39_run0 : Option (Grid 12) := box10569_15_gram39_run0Rows.map Grid.ofRows
private theorem box10569_15_gram39_run0_eq : (box10569_15_gram38_left.bind (run row10569Orientation.signs 32 0xb93292b1b291b921b2902130321021b992b6b296b09690a4b984b384b184b08498748174718392b1b971b27140317230438772b598a4b784b184a874817471837083)) = box10569_15_gram39_run0 := by decide +kernel

private def box10569_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram39_run0.bind (run row10569Orientation.signs 1 0xb932))).map Grid.toRows)
private def box10569_15_gram39_run32 : Option (Grid 12) := box10569_15_gram39_run32Rows.map Grid.ofRows
private theorem box10569_15_gram39_run32_eq : (box10569_15_gram39_run0.bind (run row10569Orientation.signs 1 0xb932)) = box10569_15_gram39_run32 := by decide +kernel

private theorem box10569_15_gram39_run : box10569_15_gram38_left.bind (run row10569Orientation.signs 33 0xb93292b1b291b921b2902130321021b992b6b296b09690a4b984b384b184b08498748174718392b1b971b27140317230438772b598a4b784b184a874817471837083) = box10569_15_gram39_run32 :=
  run_from_eq row10569Orientation.signs 32 1 0xb93292b1b291b921b2902130321021b992b6b296b09690a4b984b384b184b08498748174718392b1b971b27140317230438772b598a4b784b184a874817471837083 box10569_15_gram39_run0_eq (box10569_15_gram39_run32_eq)

def box10569_15_gram39 : Tree 12 := .close 33 0xb93292b1b291b921b2902130321021b992b6b296b09690a4b984b384b184b08498748174718392b1b971b27140317230438772b598a4b784b184a874817471837083
private theorem box10569_15_gram39_checked : box10569_15_gram39.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box10569_15_gram39_run (by decide +kernel)

private def box10569_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram38_right.bind (run row10569Orientation.signs 17 0xb062605265a860a850a8b084b2a386ba85bab3a8a387a2b5ba94ba84b9849874a873))).map Grid.toRows)
private def box10569_15_gram40_run0 : Option (Grid 12) := box10569_15_gram40_run0Rows.map Grid.ofRows
private theorem box10569_15_gram40_run0_eq : (box10569_15_gram38_right.bind (run row10569Orientation.signs 17 0xb062605265a860a850a8b084b2a386ba85bab3a8a387a2b5ba94ba84b9849874a873)) = box10569_15_gram40_run0 := by decide +kernel

private theorem box10569_15_gram40_run : box10569_15_gram38_right.bind (run row10569Orientation.signs 17 0xb062605265a860a850a8b084b2a386ba85bab3a8a387a2b5ba94ba84b9849874a873) = box10569_15_gram40_run0 :=
  box10569_15_gram40_run0_eq

def box10569_15_gram40 : Tree 12 := .close 17 0xb062605265a860a850a8b084b2a386ba85bab3a8a387a2b5ba94ba84b9849874a873
private theorem box10569_15_gram40_checked : box10569_15_gram40.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box10569_15_gram40_run (by decide +kernel)

def box10569_15_gram38 : Tree 12 := .split 5 0xb791b2a6ba94b984b184 7 8 (117025421627431) box10569_15_gram39 box10569_15_gram40
private theorem box10569_15_gram38_checked : box10569_15_gram38.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box10569_15_gram38_run box10569_15_gram38_left_eq box10569_15_gram38_right_eq box10569_15_gram39_checked box10569_15_gram40_checked

def box10569_15_gram34 : Tree 12 := .split 35 0x213090a4329092309031403193a893a7a3974397438790a487a3a041403193a893a7a3974397438791a4a174718393a893a7a39787a393a893a7a39793a893a7a39793a893a7 4 11 (-104660670382451) box10569_15_gram35 box10569_15_gram38
private theorem box10569_15_gram34_checked : box10569_15_gram34.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box10569_15_gram34_run box10569_15_gram34_left_eq box10569_15_gram34_right_eq box10569_15_gram35_checked box10569_15_gram38_checked

private def box10569_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram33_right.bind (run row10569Orientation.signs 32 0x82304031329053a8a3974397903193a893a7a397438790a487a380a3a041403193a893a7a397a174718393a893a7a39787a393a893a7a397439793a7a39793a8a397438791a493a893a7a39793a893a7a39785ba93a893a7b2a6ba94b984))).map Grid.toRows)
private def box10569_15_gram41_run0 : Option (Grid 12) := box10569_15_gram41_run0Rows.map Grid.ofRows
private theorem box10569_15_gram41_run0_eq : (box10569_15_gram33_right.bind (run row10569Orientation.signs 32 0x82304031329053a8a3974397903193a893a7a397438790a487a380a3a041403193a893a7a397a174718393a893a7a39787a393a893a7a397439793a7a39793a8a397438791a493a893a7a39793a893a7a39785ba93a893a7b2a6ba94b984)) = box10569_15_gram41_run0 := by decide +kernel

private def box10569_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram41_run0.bind (run row10569Orientation.signs 15 0x82304031329053a8a3974397903193a893a7a397438790a487a380a3a041))).map Grid.toRows)
private def box10569_15_gram41_run32 : Option (Grid 12) := box10569_15_gram41_run32Rows.map Grid.ofRows
private theorem box10569_15_gram41_run32_eq : (box10569_15_gram41_run0.bind (run row10569Orientation.signs 15 0x82304031329053a8a3974397903193a893a7a397438790a487a380a3a041)) = box10569_15_gram41_run32 := by decide +kernel

private theorem box10569_15_gram41_run : box10569_15_gram33_right.bind (run row10569Orientation.signs 47 0x82304031329053a8a3974397903193a893a7a397438790a487a380a3a041403193a893a7a397a174718393a893a7a39787a393a893a7a397439793a7a39793a8a397438791a493a893a7a39793a893a7a39785ba93a893a7b2a6ba94b984) = box10569_15_gram41_run32 :=
  run_from_eq row10569Orientation.signs 32 15 0x82304031329053a8a3974397903193a893a7a397438790a487a380a3a041403193a893a7a397a174718393a893a7a39787a393a893a7a397439793a7a39793a8a397438791a493a893a7a39793a893a7a39785ba93a893a7b2a6ba94b984 box10569_15_gram41_run0_eq (box10569_15_gram41_run32_eq)

private def box10569_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram41_run32 0 0 4 11 (-83293727974209) false).map Grid.toRows)
private def box10569_15_gram41_left : Option (Grid 12) := box10569_15_gram41_leftRows.map Grid.ofRows
private theorem box10569_15_gram41_left_eq : splitChild? row10569Orientation.signs box10569_15_gram41_run32 0 0 4 11 (-83293727974209) false = box10569_15_gram41_left := by decide +kernel

private def box10569_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram41_run32 0 0 4 11 (-83293727974209) true).map Grid.toRows)
private def box10569_15_gram41_right : Option (Grid 12) := box10569_15_gram41_rightRows.map Grid.ofRows
private theorem box10569_15_gram41_right_eq : splitChild? row10569Orientation.signs box10569_15_gram41_run32 0 0 4 11 (-83293727974209) true = box10569_15_gram41_right := by decide +kernel

private def box10569_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram41_left.bind (run row10569Orientation.signs 32 0xb42042b840b8b29892b642b682a6a2b586a2b042b2a082a042a042b6a2b5b052b2a0a2b5b2a3b052b2a132a02130a28582a032a082b6a2b5b2a332a050a8a2b582a332a086ba85ba64b9b3a8b2a6a2b5ba94b184b084))).map Grid.toRows)
private def box10569_15_gram42_run0 : Option (Grid 12) := box10569_15_gram42_run0Rows.map Grid.ofRows
private theorem box10569_15_gram42_run0_eq : (box10569_15_gram41_left.bind (run row10569Orientation.signs 32 0xb42042b840b8b29892b642b682a6a2b586a2b042b2a082a042a042b6a2b5b052b2a0a2b5b2a3b052b2a132a02130a28582a032a082b6a2b5b2a332a050a8a2b582a332a086ba85ba64b9b3a8b2a6a2b5ba94b184b084)) = box10569_15_gram42_run0 := by decide +kernel

private def box10569_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram42_run0.bind (run row10569Orientation.signs 11 0xb42042b840b8b29892b642b682a6a2b586a2b042b2a0))).map Grid.toRows)
private def box10569_15_gram42_run32 : Option (Grid 12) := box10569_15_gram42_run32Rows.map Grid.ofRows
private theorem box10569_15_gram42_run32_eq : (box10569_15_gram42_run0.bind (run row10569Orientation.signs 11 0xb42042b840b8b29892b642b682a6a2b586a2b042b2a0)) = box10569_15_gram42_run32 := by decide +kernel

private theorem box10569_15_gram42_run : box10569_15_gram41_left.bind (run row10569Orientation.signs 43 0xb42042b840b8b29892b642b682a6a2b586a2b042b2a082a042a042b6a2b5b052b2a0a2b5b2a3b052b2a132a02130a28582a032a082b6a2b5b2a332a050a8a2b582a332a086ba85ba64b9b3a8b2a6a2b5ba94b184b084) = box10569_15_gram42_run32 :=
  run_from_eq row10569Orientation.signs 32 11 0xb42042b840b8b29892b642b682a6a2b586a2b042b2a082a042a042b6a2b5b052b2a0a2b5b2a3b052b2a132a02130a28582a032a082b6a2b5b2a332a050a8a2b582a332a086ba85ba64b9b3a8b2a6a2b5ba94b184b084 box10569_15_gram42_run0_eq (box10569_15_gram42_run32_eq)

def box10569_15_gram42 : Tree 12 := .close 43 0xb42042b840b8b29892b642b682a6a2b586a2b042b2a082a042a042b6a2b5b052b2a0a2b5b2a3b052b2a132a02130a28582a032a082b6a2b5b2a332a050a8a2b582a332a086ba85ba64b9b3a8b2a6a2b5ba94b184b084
private theorem box10569_15_gram42_checked : box10569_15_gram42.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box10569_15_gram42_run (by decide +kernel)

private def box10569_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram41_right.bind (run row10569Orientation.signs 23 0x20a882a6a2b5b2a5b2a3a08232a0a28082b6a2b5b2a3a25382a032a086ba53ba53b9b387a2b5ba94b794b984b784))).map Grid.toRows)
private def box10569_15_gram43_run0 : Option (Grid 12) := box10569_15_gram43_run0Rows.map Grid.ofRows
private theorem box10569_15_gram43_run0_eq : (box10569_15_gram41_right.bind (run row10569Orientation.signs 23 0x20a882a6a2b5b2a5b2a3a08232a0a28082b6a2b5b2a3a25382a032a086ba53ba53b9b387a2b5ba94b794b984b784)) = box10569_15_gram43_run0 := by decide +kernel

private theorem box10569_15_gram43_run : box10569_15_gram41_right.bind (run row10569Orientation.signs 23 0x20a882a6a2b5b2a5b2a3a08232a0a28082b6a2b5b2a3a25382a032a086ba53ba53b9b387a2b5ba94b794b984b784) = box10569_15_gram43_run0 :=
  box10569_15_gram43_run0_eq

def box10569_15_gram43 : Tree 12 := .close 23 0x20a882a6a2b5b2a5b2a3a08232a0a28082b6a2b5b2a3a25382a032a086ba53ba53b9b387a2b5ba94b794b984b784
private theorem box10569_15_gram43_checked : box10569_15_gram43.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box10569_15_gram43_run (by decide +kernel)

def box10569_15_gram41 : Tree 12 := .split 47 0x82304031329053a8a3974397903193a893a7a397438790a487a380a3a041403193a893a7a397a174718393a893a7a39787a393a893a7a397439793a7a39793a8a397438791a493a893a7a39793a893a7a39785ba93a893a7b2a6ba94b984 4 11 (-83293727974209) box10569_15_gram42 box10569_15_gram43
private theorem box10569_15_gram41_checked : box10569_15_gram41.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box10569_15_gram41_run box10569_15_gram41_left_eq box10569_15_gram41_right_eq box10569_15_gram42_checked box10569_15_gram43_checked

def box10569_15_gram33 : Tree 12 := .split 14 0xa387b0a6a041a17487a37183632075a860a8a387b98498748174a873 4 11 (-93977199178330) box10569_15_gram34 box10569_15_gram41
private theorem box10569_15_gram33_checked : box10569_15_gram33.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box10569_15_gram33_run box10569_15_gram33_left_eq box10569_15_gram33_right_eq box10569_15_gram34_checked box10569_15_gram41_checked

def box10569_15_gram27 : Tree 12 := .split 0 0x0 7 8 (109025297269214) box10569_15_gram28 box10569_15_gram33
private theorem box10569_15_gram27_checked : box10569_15_gram27.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box10569_15_gram27_run box10569_15_gram27_left_eq box10569_15_gram27_right_eq box10569_15_gram28_checked box10569_15_gram33_checked

private def box10569_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram26_right.bind (run row10569Orientation.signs 3 0x98b4ba94b984))).map Grid.toRows)
private def box10569_15_gram44_run0 : Option (Grid 12) := box10569_15_gram44_run0Rows.map Grid.ofRows
private theorem box10569_15_gram44_run0_eq : (box10569_15_gram26_right.bind (run row10569Orientation.signs 3 0x98b4ba94b984)) = box10569_15_gram44_run0 := by decide +kernel

private theorem box10569_15_gram44_run : box10569_15_gram26_right.bind (run row10569Orientation.signs 3 0x98b4ba94b984) = box10569_15_gram44_run0 :=
  box10569_15_gram44_run0_eq

private def box10569_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram44_run0 0 0 7 8 (108210101294409) false).map Grid.toRows)
private def box10569_15_gram44_left : Option (Grid 12) := box10569_15_gram44_leftRows.map Grid.ofRows
private theorem box10569_15_gram44_left_eq : splitChild? row10569Orientation.signs box10569_15_gram44_run0 0 0 7 8 (108210101294409) false = box10569_15_gram44_left := by decide +kernel

private def box10569_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram44_run0 0 0 7 8 (108210101294409) true).map Grid.toRows)
private def box10569_15_gram44_right : Option (Grid 12) := box10569_15_gram44_rightRows.map Grid.ofRows
private theorem box10569_15_gram44_right_eq : splitChild? row10569Orientation.signs box10569_15_gram44_run0 0 0 7 8 (108210101294409) true = box10569_15_gram44_right := by decide +kernel

private def box10569_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram44_left.bind (run row10569Orientation.signs 10 0x4380403143804031438040314380403185ba4387))).map Grid.toRows)
private def box10569_15_gram45_run0 : Option (Grid 12) := box10569_15_gram45_run0Rows.map Grid.ofRows
private theorem box10569_15_gram45_run0_eq : (box10569_15_gram44_left.bind (run row10569Orientation.signs 10 0x4380403143804031438040314380403185ba4387)) = box10569_15_gram45_run0 := by decide +kernel

private theorem box10569_15_gram45_run : box10569_15_gram44_left.bind (run row10569Orientation.signs 10 0x4380403143804031438040314380403185ba4387) = box10569_15_gram45_run0 :=
  box10569_15_gram45_run0_eq

private def box10569_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram45_run0 0 0 4 11 (-51243314361845) false).map Grid.toRows)
private def box10569_15_gram45_left : Option (Grid 12) := box10569_15_gram45_leftRows.map Grid.ofRows
private theorem box10569_15_gram45_left_eq : splitChild? row10569Orientation.signs box10569_15_gram45_run0 0 0 4 11 (-51243314361845) false = box10569_15_gram45_left := by decide +kernel

private def box10569_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram45_run0 0 0 4 11 (-51243314361845) true).map Grid.toRows)
private def box10569_15_gram45_right : Option (Grid 12) := box10569_15_gram45_rightRows.map Grid.ofRows
private theorem box10569_15_gram45_right_eq : splitChild? row10569Orientation.signs box10569_15_gram45_run0 0 0 4 11 (-51243314361845) true = box10569_15_gram45_right := by decide +kernel

private def box10569_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram45_left.bind (run row10569Orientation.signs 2 0x85baba85))).map Grid.toRows)
private def box10569_15_gram46_run0 : Option (Grid 12) := box10569_15_gram46_run0Rows.map Grid.ofRows
private theorem box10569_15_gram46_run0_eq : (box10569_15_gram45_left.bind (run row10569Orientation.signs 2 0x85baba85)) = box10569_15_gram46_run0 := by decide +kernel

private theorem box10569_15_gram46_run : box10569_15_gram45_left.bind (run row10569Orientation.signs 2 0x85baba85) = box10569_15_gram46_run0 :=
  box10569_15_gram46_run0_eq

private def box10569_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram46_run0 0 0 7 8 (96502915936125) false).map Grid.toRows)
private def box10569_15_gram46_left : Option (Grid 12) := box10569_15_gram46_leftRows.map Grid.ofRows
private theorem box10569_15_gram46_left_eq : splitChild? row10569Orientation.signs box10569_15_gram46_run0 0 0 7 8 (96502915936125) false = box10569_15_gram46_left := by decide +kernel

private def box10569_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram46_run0 0 0 7 8 (96502915936125) true).map Grid.toRows)
private def box10569_15_gram46_right : Option (Grid 12) := box10569_15_gram46_rightRows.map Grid.ofRows
private theorem box10569_15_gram46_right_eq : splitChild? row10569Orientation.signs box10569_15_gram46_run0 0 0 7 8 (96502915936125) true = box10569_15_gram46_right := by decide +kernel

private def box10569_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram46_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_15_gram47_run0 : Option (Grid 12) := box10569_15_gram47_run0Rows.map Grid.ofRows
private theorem box10569_15_gram47_run0_eq : (box10569_15_gram46_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_15_gram47_run0 := by decide +kernel

private theorem box10569_15_gram47_run : box10569_15_gram46_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_15_gram47_run0 :=
  box10569_15_gram47_run0_eq

def box10569_15_gram47 : Tree 12 := .close 2 0x30414387
private theorem box10569_15_gram47_checked : box10569_15_gram47.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box10569_15_gram47_run (by decide +kernel)

private def box10569_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram46_right.bind (run row10569Orientation.signs 28 0x312032a821a882a6a2b58174b2a37183a253814332a04310b3a853a882b6a2b5ba85a043403186ba85b9a3874387b2a6ba94b984a8749874))).map Grid.toRows)
private def box10569_15_gram48_run0 : Option (Grid 12) := box10569_15_gram48_run0Rows.map Grid.ofRows
private theorem box10569_15_gram48_run0_eq : (box10569_15_gram46_right.bind (run row10569Orientation.signs 28 0x312032a821a882a6a2b58174b2a37183a253814332a04310b3a853a882b6a2b5ba85a043403186ba85b9a3874387b2a6ba94b984a8749874)) = box10569_15_gram48_run0 := by decide +kernel

private theorem box10569_15_gram48_run : box10569_15_gram46_right.bind (run row10569Orientation.signs 28 0x312032a821a882a6a2b58174b2a37183a253814332a04310b3a853a882b6a2b5ba85a043403186ba85b9a3874387b2a6ba94b984a8749874) = box10569_15_gram48_run0 :=
  box10569_15_gram48_run0_eq

def box10569_15_gram48 : Tree 12 := .close 28 0x312032a821a882a6a2b58174b2a37183a253814332a04310b3a853a882b6a2b5ba85a043403186ba85b9a3874387b2a6ba94b984a8749874
private theorem box10569_15_gram48_checked : box10569_15_gram48.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box10569_15_gram48_run (by decide +kernel)

def box10569_15_gram46 : Tree 12 := .split 2 0x85baba85 7 8 (96502915936125) box10569_15_gram47 box10569_15_gram48
private theorem box10569_15_gram46_checked : box10569_15_gram46.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box10569_15_gram46_run box10569_15_gram46_left_eq box10569_15_gram46_right_eq box10569_15_gram47_checked box10569_15_gram48_checked

private def box10569_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram45_right.bind (run row10569Orientation.signs 20 0x312021ba32a8a38782a6a2b5ba85a894b17486b985b982b6b2a6b2a598b4ba94b794b984b784b184))).map Grid.toRows)
private def box10569_15_gram49_run0 : Option (Grid 12) := box10569_15_gram49_run0Rows.map Grid.ofRows
private theorem box10569_15_gram49_run0_eq : (box10569_15_gram45_right.bind (run row10569Orientation.signs 20 0x312021ba32a8a38782a6a2b5ba85a894b17486b985b982b6b2a6b2a598b4ba94b794b984b784b184)) = box10569_15_gram49_run0 := by decide +kernel

private theorem box10569_15_gram49_run : box10569_15_gram45_right.bind (run row10569Orientation.signs 20 0x312021ba32a8a38782a6a2b5ba85a894b17486b985b982b6b2a6b2a598b4ba94b794b984b784b184) = box10569_15_gram49_run0 :=
  box10569_15_gram49_run0_eq

def box10569_15_gram49 : Tree 12 := .close 20 0x312021ba32a8a38782a6a2b5ba85a894b17486b985b982b6b2a6b2a598b4ba94b794b984b784b184
private theorem box10569_15_gram49_checked : box10569_15_gram49.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box10569_15_gram49_run (by decide +kernel)

def box10569_15_gram45 : Tree 12 := .split 10 0x4380403143804031438040314380403185ba4387 4 11 (-51243314361845) box10569_15_gram46 box10569_15_gram49
private theorem box10569_15_gram45_checked : box10569_15_gram45.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box10569_15_gram45_run box10569_15_gram45_left_eq box10569_15_gram45_right_eq box10569_15_gram46_checked box10569_15_gram49_checked

private def box10569_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram44_right.bind (run row10569Orientation.signs 26 0x20a882a6a285a085a8945062a04182a085b995a865a882b6a2b598b4a174718386b985b960a8b498b2a6ba94b98498748174a873))).map Grid.toRows)
private def box10569_15_gram50_run0 : Option (Grid 12) := box10569_15_gram50_run0Rows.map Grid.ofRows
private theorem box10569_15_gram50_run0_eq : (box10569_15_gram44_right.bind (run row10569Orientation.signs 26 0x20a882a6a285a085a8945062a04182a085b995a865a882b6a2b598b4a174718386b985b960a8b498b2a6ba94b98498748174a873)) = box10569_15_gram50_run0 := by decide +kernel

private theorem box10569_15_gram50_run : box10569_15_gram44_right.bind (run row10569Orientation.signs 26 0x20a882a6a285a085a8945062a04182a085b995a865a882b6a2b598b4a174718386b985b960a8b498b2a6ba94b98498748174a873) = box10569_15_gram50_run0 :=
  box10569_15_gram50_run0_eq

def box10569_15_gram50 : Tree 12 := .close 26 0x20a882a6a285a085a8945062a04182a085b995a865a882b6a2b598b4a174718386b985b960a8b498b2a6ba94b98498748174a873
private theorem box10569_15_gram50_checked : box10569_15_gram50.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box10569_15_gram50_run (by decide +kernel)

def box10569_15_gram44 : Tree 12 := .split 3 0x98b4ba94b984 7 8 (108210101294409) box10569_15_gram45 box10569_15_gram50
private theorem box10569_15_gram44_checked : box10569_15_gram44.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box10569_15_gram44_run box10569_15_gram44_left_eq box10569_15_gram44_right_eq box10569_15_gram45_checked box10569_15_gram50_checked

def box10569_15_gram26 : Tree 12 := .split 2 0x87a39874 4 11 (-72610256770087) box10569_15_gram27 box10569_15_gram44
private theorem box10569_15_gram26_checked : box10569_15_gram26.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box10569_15_gram26_run box10569_15_gram26_left_eq box10569_15_gram26_right_eq box10569_15_gram27_checked box10569_15_gram44_checked

def box10569_15_gram14 : Tree 12 := .split 0 0x0 7 8 (84795730577841) box10569_15_gram15 box10569_15_gram26
theorem box10569_15_gram14_checked : box10569_15_gram14.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box10569_15_gram14_run box10569_15_gram14_left_eq box10569_15_gram14_right_eq box10569_15_gram15_checked box10569_15_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
