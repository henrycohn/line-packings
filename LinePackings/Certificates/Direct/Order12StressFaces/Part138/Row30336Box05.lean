module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30336 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30336_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30336Pattern row30336Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30336_5_start : Option (Grid 12) := box30336_5_startRows.map Grid.ofRows
private theorem box30336_5_start_eq : (some (angleStart row30336Pattern row30336Cuts (205635062673177, 206004498580110))) = box30336_5_start := by decide +kernel

private def box30336_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_start.bind (run row30336Orientation.signs 6 0x326091b482a3926372636032))).map Grid.toRows)
private def box30336_5_gram0_run0 : Option (Grid 12) := box30336_5_gram0_run0Rows.map Grid.ofRows
private theorem box30336_5_gram0_run0_eq : (box30336_5_start.bind (run row30336Orientation.signs 6 0x326091b482a3926372636032)) = box30336_5_gram0_run0 := by decide +kernel

private theorem box30336_5_gram0_run : box30336_5_start.bind (run row30336Orientation.signs 6 0x326091b482a3926372636032) = box30336_5_gram0_run0 :=
  box30336_5_gram0_run0_eq

private def box30336_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram0_run0 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box30336_5_gram0_left : Option (Grid 12) := box30336_5_gram0_leftRows.map Grid.ofRows
private theorem box30336_5_gram0_left_eq : splitChild? row30336Orientation.signs box30336_5_gram0_run0 0 0 4 7 (-112494026408898) false = box30336_5_gram0_left := by decide +kernel

private def box30336_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram0_run0 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box30336_5_gram0_right : Option (Grid 12) := box30336_5_gram0_rightRows.map Grid.ofRows
private theorem box30336_5_gram0_right_eq : splitChild? row30336Orientation.signs box30336_5_gram0_run0 0 0 4 7 (-112494026408898) true = box30336_5_gram0_right := by decide +kernel

private def box30336_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram0_left.bind (run row30336Orientation.signs 4 0x648775b471b4b374))).map Grid.toRows)
private def box30336_5_gram1_run0 : Option (Grid 12) := box30336_5_gram1_run0Rows.map Grid.ofRows
private theorem box30336_5_gram1_run0_eq : (box30336_5_gram0_left.bind (run row30336Orientation.signs 4 0x648775b471b4b374)) = box30336_5_gram1_run0 := by decide +kernel

private theorem box30336_5_gram1_run : box30336_5_gram0_left.bind (run row30336Orientation.signs 4 0x648775b471b4b374) = box30336_5_gram1_run0 :=
  box30336_5_gram1_run0_eq

private def box30336_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram1_run0 0 0 7 8 (81667850810512) false).map Grid.toRows)
private def box30336_5_gram1_left : Option (Grid 12) := box30336_5_gram1_leftRows.map Grid.ofRows
private theorem box30336_5_gram1_left_eq : splitChild? row30336Orientation.signs box30336_5_gram1_run0 0 0 7 8 (81667850810512) false = box30336_5_gram1_left := by decide +kernel

private def box30336_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram1_run0 0 0 7 8 (81667850810512) true).map Grid.toRows)
private def box30336_5_gram1_right : Option (Grid 12) := box30336_5_gram1_rightRows.map Grid.ofRows
private theorem box30336_5_gram1_right_eq : splitChild? row30336Orientation.signs box30336_5_gram1_run0 0 0 7 8 (81667850810512) true = box30336_5_gram1_right := by decide +kernel

private def box30336_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram1_left.bind (run row30336Orientation.signs 4 0xa1b4ba83a687b387))).map Grid.toRows)
private def box30336_5_gram2_run0 : Option (Grid 12) := box30336_5_gram2_run0Rows.map Grid.ofRows
private theorem box30336_5_gram2_run0_eq : (box30336_5_gram1_left.bind (run row30336Orientation.signs 4 0xa1b4ba83a687b387)) = box30336_5_gram2_run0 := by decide +kernel

private theorem box30336_5_gram2_run : box30336_5_gram1_left.bind (run row30336Orientation.signs 4 0xa1b4ba83a687b387) = box30336_5_gram2_run0 :=
  box30336_5_gram2_run0_eq

private def box30336_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram2_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box30336_5_gram2_left : Option (Grid 12) := box30336_5_gram2_leftRows.map Grid.ofRows
private theorem box30336_5_gram2_left_eq : splitChild? row30336Orientation.signs box30336_5_gram2_run0 0 0 4 7 (-159249262494504) false = box30336_5_gram2_left := by decide +kernel

private def box30336_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram2_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box30336_5_gram2_right : Option (Grid 12) := box30336_5_gram2_rightRows.map Grid.ofRows
private theorem box30336_5_gram2_right_eq : splitChild? row30336Orientation.signs box30336_5_gram2_run0 0 0 4 7 (-159249262494504) true = box30336_5_gram2_right := by decide +kernel

private def box30336_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram2_left.bind (run row30336Orientation.signs 1 0xb374))).map Grid.toRows)
private def box30336_5_gram3_run0 : Option (Grid 12) := box30336_5_gram3_run0Rows.map Grid.ofRows
private theorem box30336_5_gram3_run0_eq : (box30336_5_gram2_left.bind (run row30336Orientation.signs 1 0xb374)) = box30336_5_gram3_run0 := by decide +kernel

private theorem box30336_5_gram3_run : box30336_5_gram2_left.bind (run row30336Orientation.signs 1 0xb374) = box30336_5_gram3_run0 :=
  box30336_5_gram3_run0_eq

def box30336_5_gram3 : Tree 12 := .close 1 0xb374
private theorem box30336_5_gram3_checked : box30336_5_gram3.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box30336_5_gram3_run (by decide +kernel)

private def box30336_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram2_right.bind (run row30336Orientation.signs 32 0x632032a860a882a680a6a69464a380a36052a632a051502132a02130a3b743b7a1b731b732a6b1a571b471a4ba94a694a97465a374b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a591a471a4ba94a694a97474b1ba91a3b7a1b7b1a575b491b471b491a471a4ba94a97474b1ba91b971b4715471b1a591a471a4ba94a974a17474b1ba91b971b471b1a591b471b491a471a4ba94a97474b1ba91b971b47191a471a4a974a17474b171a4a1b771a4))).map Grid.toRows)
private def box30336_5_gram4_run0 : Option (Grid 12) := box30336_5_gram4_run0Rows.map Grid.ofRows
private theorem box30336_5_gram4_run0_eq : (box30336_5_gram2_right.bind (run row30336Orientation.signs 32 0x632032a860a882a680a6a69464a380a36052a632a051502132a02130a3b743b7a1b731b732a6b1a571b471a4ba94a694a97465a374b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a591a471a4ba94a694a97474b1ba91a3b7a1b7b1a575b491b471b491a471a4ba94a97474b1ba91b971b4715471b1a591a471a4ba94a974a17474b1ba91b971b471b1a591b471b491a471a4ba94a97474b1ba91b971b47191a471a4a974a17474b171a4a1b771a4)) = box30336_5_gram4_run0 := by decide +kernel

private def box30336_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram4_run0.bind (run row30336Orientation.signs 32 0x632032a860a882a680a6a69464a380a36052a632a051502132a02130a3b743b7a1b731b732a6b1a571b471a4ba94a694a97465a374b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a591a471a4ba94a694a97474b1ba91a3b7a1b7b1a575b491b471b491a471a4ba94a97474b1ba91))).map Grid.toRows)
private def box30336_5_gram4_run32 : Option (Grid 12) := box30336_5_gram4_run32Rows.map Grid.ofRows
private theorem box30336_5_gram4_run32_eq : (box30336_5_gram4_run0.bind (run row30336Orientation.signs 32 0x632032a860a882a680a6a69464a380a36052a632a051502132a02130a3b743b7a1b731b732a6b1a571b471a4ba94a694a97465a374b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a591a471a4ba94a694a97474b1ba91a3b7a1b7b1a575b491b471b491a471a4ba94a97474b1ba91)) = box30336_5_gram4_run32 := by decide +kernel

private def box30336_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram4_run32.bind (run row30336Orientation.signs 26 0x632032a860a882a680a6a69464a380a36052a632a051502132a02130a3b743b7a1b731b732a6b1a571b471a4ba94a694a97465a3))).map Grid.toRows)
private def box30336_5_gram4_run64 : Option (Grid 12) := box30336_5_gram4_run64Rows.map Grid.ofRows
private theorem box30336_5_gram4_run64_eq : (box30336_5_gram4_run32.bind (run row30336Orientation.signs 26 0x632032a860a882a680a6a69464a380a36052a632a051502132a02130a3b743b7a1b731b732a6b1a571b471a4ba94a694a97465a3)) = box30336_5_gram4_run64 := by decide +kernel

private theorem box30336_5_gram4_run : box30336_5_gram2_right.bind (run row30336Orientation.signs 90 0x632032a860a882a680a6a69464a380a36052a632a051502132a02130a3b743b7a1b731b732a6b1a571b471a4ba94a694a97465a374b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a591a471a4ba94a694a97474b1ba91a3b7a1b7b1a575b491b471b491a471a4ba94a97474b1ba91b971b4715471b1a591a471a4ba94a974a17474b1ba91b971b471b1a591b471b491a471a4ba94a97474b1ba91b971b47191a471a4a974a17474b171a4a1b771a4) = box30336_5_gram4_run64 :=
  run_from_eq row30336Orientation.signs 32 58 0x632032a860a882a680a6a69464a380a36052a632a051502132a02130a3b743b7a1b731b732a6b1a571b471a4ba94a694a97465a374b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a591a471a4ba94a694a97474b1ba91a3b7a1b7b1a575b491b471b491a471a4ba94a97474b1ba91b971b4715471b1a591a471a4ba94a974a17474b1ba91b971b471b1a591b471b491a471a4ba94a97474b1ba91b971b47191a471a4a974a17474b171a4a1b771a4 box30336_5_gram4_run0_eq (run_from_eq row30336Orientation.signs 32 26 0x632032a860a882a680a6a69464a380a36052a632a051502132a02130a3b743b7a1b731b732a6b1a571b471a4ba94a694a97465a374b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a591a471a4ba94a694a97474b1ba91a3b7a1b7b1a575b491b471b491a471a4ba94a97474b1ba91 box30336_5_gram4_run32_eq (box30336_5_gram4_run64_eq))

def box30336_5_gram4 : Tree 12 := .close 90 0x632032a860a882a680a6a69464a380a36052a632a051502132a02130a3b743b7a1b731b732a6b1a571b471a4ba94a694a97465a374b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a591a471a4ba94a694a97474b1ba91a3b7a1b7b1a575b491b471b491a471a4ba94a97474b1ba91b971b4715471b1a591a471a4ba94a974a17474b1ba91b971b471b1a591b471b491a471a4ba94a97474b1ba91b971b47191a471a4a974a17474b171a4a1b771a4
private theorem box30336_5_gram4_checked : box30336_5_gram4.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box30336_5_gram4_run (by decide +kernel)

def box30336_5_gram2 : Tree 12 := .split 4 0xa1b4ba83a687b387 4 7 (-159249262494504) box30336_5_gram3 box30336_5_gram4
private theorem box30336_5_gram2_checked : box30336_5_gram2.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30336_5_gram2_run box30336_5_gram2_left_eq box30336_5_gram2_right_eq box30336_5_gram3_checked box30336_5_gram4_checked

private def box30336_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram1_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_5_gram5_run0 : Option (Grid 12) := box30336_5_gram5_run0Rows.map Grid.ofRows
private theorem box30336_5_gram5_run0_eq : (box30336_5_gram1_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_5_gram5_run0 := by decide +kernel

private theorem box30336_5_gram5_run : box30336_5_gram1_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_5_gram5_run0 :=
  box30336_5_gram5_run0_eq

private def box30336_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram5_run0 0 0 4 7 (-147851455560391) false).map Grid.toRows)
private def box30336_5_gram5_left : Option (Grid 12) := box30336_5_gram5_leftRows.map Grid.ofRows
private theorem box30336_5_gram5_left_eq : splitChild? row30336Orientation.signs box30336_5_gram5_run0 0 0 4 7 (-147851455560391) false = box30336_5_gram5_left := by decide +kernel

private def box30336_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram5_run0 0 0 4 7 (-147851455560391) true).map Grid.toRows)
private def box30336_5_gram5_right : Option (Grid 12) := box30336_5_gram5_rightRows.map Grid.ofRows
private theorem box30336_5_gram5_right_eq : splitChild? row30336Orientation.signs box30336_5_gram5_run0 0 0 4 7 (-147851455560391) true = box30336_5_gram5_right := by decide +kernel

private def box30336_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram5_left.bind (run row30336Orientation.signs 1 0x8074))).map Grid.toRows)
private def box30336_5_gram6_run0 : Option (Grid 12) := box30336_5_gram6_run0Rows.map Grid.ofRows
private theorem box30336_5_gram6_run0_eq : (box30336_5_gram5_left.bind (run row30336Orientation.signs 1 0x8074)) = box30336_5_gram6_run0 := by decide +kernel

private theorem box30336_5_gram6_run : box30336_5_gram5_left.bind (run row30336Orientation.signs 1 0x8074) = box30336_5_gram6_run0 :=
  box30336_5_gram6_run0_eq

def box30336_5_gram6 : Tree 12 := .close 1 0x8074
private theorem box30336_5_gram6_checked : box30336_5_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box30336_5_gram6_run (by decide +kernel)

private def box30336_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram5_right.bind (run row30336Orientation.signs 32 0x72102196927691b472a471a476946184708381a280a2617274b142b142a1b2917291b971b4717251a0515021213031b782a672964296b1a591a471a46184a174ba9192a8a197a68787a682a632a698a471a4ba94a6947694a194a9749874))).map Grid.toRows)
private def box30336_5_gram7_run0 : Option (Grid 12) := box30336_5_gram7_run0Rows.map Grid.ofRows
private theorem box30336_5_gram7_run0_eq : (box30336_5_gram5_right.bind (run row30336Orientation.signs 32 0x72102196927691b472a471a476946184708381a280a2617274b142b142a1b2917291b971b4717251a0515021213031b782a672964296b1a591a471a46184a174ba9192a8a197a68787a682a632a698a471a4ba94a6947694a194a9749874)) = box30336_5_gram7_run0 := by decide +kernel

private def box30336_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram7_run0.bind (run row30336Orientation.signs 15 0x72102196927691b472a471a476946184708381a280a2617274b142b142a1))).map Grid.toRows)
private def box30336_5_gram7_run32 : Option (Grid 12) := box30336_5_gram7_run32Rows.map Grid.ofRows
private theorem box30336_5_gram7_run32_eq : (box30336_5_gram7_run0.bind (run row30336Orientation.signs 15 0x72102196927691b472a471a476946184708381a280a2617274b142b142a1)) = box30336_5_gram7_run32 := by decide +kernel

private theorem box30336_5_gram7_run : box30336_5_gram5_right.bind (run row30336Orientation.signs 47 0x72102196927691b472a471a476946184708381a280a2617274b142b142a1b2917291b971b4717251a0515021213031b782a672964296b1a591a471a46184a174ba9192a8a197a68787a682a632a698a471a4ba94a6947694a194a9749874) = box30336_5_gram7_run32 :=
  run_from_eq row30336Orientation.signs 32 15 0x72102196927691b472a471a476946184708381a280a2617274b142b142a1b2917291b971b4717251a0515021213031b782a672964296b1a591a471a46184a174ba9192a8a197a68787a682a632a698a471a4ba94a6947694a194a9749874 box30336_5_gram7_run0_eq (box30336_5_gram7_run32_eq)

def box30336_5_gram7 : Tree 12 := .close 47 0x72102196927691b472a471a476946184708381a280a2617274b142b142a1b2917291b971b4717251a0515021213031b782a672964296b1a591a471a46184a174ba9192a8a197a68787a682a632a698a471a4ba94a6947694a194a9749874
private theorem box30336_5_gram7_checked : box30336_5_gram7.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box30336_5_gram7_run (by decide +kernel)

def box30336_5_gram5 : Tree 12 := .split 1 0x6487 4 7 (-147851455560391) box30336_5_gram6 box30336_5_gram7
private theorem box30336_5_gram5_checked : box30336_5_gram5.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30336_5_gram5_run box30336_5_gram5_left_eq box30336_5_gram5_right_eq box30336_5_gram6_checked box30336_5_gram7_checked

def box30336_5_gram1 : Tree 12 := .split 4 0x648775b471b4b374 7 8 (81667850810512) box30336_5_gram2 box30336_5_gram5
private theorem box30336_5_gram1_checked : box30336_5_gram1.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30336_5_gram1_run box30336_5_gram1_left_eq box30336_5_gram1_right_eq box30336_5_gram2_checked box30336_5_gram5_checked

private theorem box30336_5_gram8_run : box30336_5_gram0_right.bind (run row30336Orientation.signs 0 0x0) = box30336_5_gram0_right :=
  run_from_zero row30336Orientation.signs 0 box30336_5_gram0_right

private def box30336_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram0_right 0 0 7 8 (112494026408898) false).map Grid.toRows)
private def box30336_5_gram8_left : Option (Grid 12) := box30336_5_gram8_leftRows.map Grid.ofRows
private theorem box30336_5_gram8_left_eq : splitChild? row30336Orientation.signs box30336_5_gram0_right 0 0 7 8 (112494026408898) false = box30336_5_gram8_left := by decide +kernel

private def box30336_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram0_right 0 0 7 8 (112494026408898) true).map Grid.toRows)
private def box30336_5_gram8_right : Option (Grid 12) := box30336_5_gram8_rightRows.map Grid.ofRows
private theorem box30336_5_gram8_right_eq : splitChild? row30336Orientation.signs box30336_5_gram0_right 0 0 7 8 (112494026408898) true = box30336_5_gram8_right := by decide +kernel

private theorem box30336_5_gram9_run : box30336_5_gram8_left.bind (run row30336Orientation.signs 0 0x0) = box30336_5_gram8_left :=
  run_from_zero row30336Orientation.signs 0 box30336_5_gram8_left

private def box30336_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram8_left 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box30336_5_gram9_left : Option (Grid 12) := box30336_5_gram9_leftRows.map Grid.ofRows
private theorem box30336_5_gram9_left_eq : splitChild? row30336Orientation.signs box30336_5_gram8_left 0 0 4 7 (-65738790323292) false = box30336_5_gram9_left := by decide +kernel

private def box30336_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram8_left 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box30336_5_gram9_right : Option (Grid 12) := box30336_5_gram9_rightRows.map Grid.ofRows
private theorem box30336_5_gram9_right_eq : splitChild? row30336Orientation.signs box30336_5_gram8_left 0 0 4 7 (-65738790323292) true = box30336_5_gram9_right := by decide +kernel

private def box30336_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram9_left.bind (run row30336Orientation.signs 4 0xa1b471b4ba94a974))).map Grid.toRows)
private def box30336_5_gram10_run0 : Option (Grid 12) := box30336_5_gram10_run0Rows.map Grid.ofRows
private theorem box30336_5_gram10_run0_eq : (box30336_5_gram9_left.bind (run row30336Orientation.signs 4 0xa1b471b4ba94a974)) = box30336_5_gram10_run0 := by decide +kernel

private theorem box30336_5_gram10_run : box30336_5_gram9_left.bind (run row30336Orientation.signs 4 0xa1b471b4ba94a974) = box30336_5_gram10_run0 :=
  box30336_5_gram10_run0_eq

private def box30336_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram10_run0 0 0 7 8 (65738790323292) false).map Grid.toRows)
private def box30336_5_gram10_left : Option (Grid 12) := box30336_5_gram10_leftRows.map Grid.ofRows
private theorem box30336_5_gram10_left_eq : splitChild? row30336Orientation.signs box30336_5_gram10_run0 0 0 7 8 (65738790323292) false = box30336_5_gram10_left := by decide +kernel

private def box30336_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram10_run0 0 0 7 8 (65738790323292) true).map Grid.toRows)
private def box30336_5_gram10_right : Option (Grid 12) := box30336_5_gram10_rightRows.map Grid.ofRows
private theorem box30336_5_gram10_right_eq : splitChild? row30336Orientation.signs box30336_5_gram10_run0 0 0 7 8 (65738790323292) true = box30336_5_gram10_right := by decide +kernel

private def box30336_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram10_left.bind (run row30336Orientation.signs 27 0xa3b7a1b7ba87a68787b3b387938771b487b3b4876487b38787b3b387b1a571a487b3a1b7b38771a487b398a7ba87b38787b3ba83b387))).map Grid.toRows)
private def box30336_5_gram11_run0 : Option (Grid 12) := box30336_5_gram11_run0Rows.map Grid.ofRows
private theorem box30336_5_gram11_run0_eq : (box30336_5_gram10_left.bind (run row30336Orientation.signs 27 0xa3b7a1b7ba87a68787b3b387938771b487b3b4876487b38787b3b387b1a571a487b3a1b7b38771a487b398a7ba87b38787b3ba83b387)) = box30336_5_gram11_run0 := by decide +kernel

private theorem box30336_5_gram11_run : box30336_5_gram10_left.bind (run row30336Orientation.signs 27 0xa3b7a1b7ba87a68787b3b387938771b487b3b4876487b38787b3b387b1a571a487b3a1b7b38771a487b398a7ba87b38787b3ba83b387) = box30336_5_gram11_run0 :=
  box30336_5_gram11_run0_eq

private def box30336_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram11_run0 0 0 4 7 (-89116408366095) false).map Grid.toRows)
private def box30336_5_gram11_left : Option (Grid 12) := box30336_5_gram11_leftRows.map Grid.ofRows
private theorem box30336_5_gram11_left_eq : splitChild? row30336Orientation.signs box30336_5_gram11_run0 0 0 4 7 (-89116408366095) false = box30336_5_gram11_left := by decide +kernel

private def box30336_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram11_run0 0 0 4 7 (-89116408366095) true).map Grid.toRows)
private def box30336_5_gram11_right : Option (Grid 12) := box30336_5_gram11_rightRows.map Grid.ofRows
private theorem box30336_5_gram11_right_eq : splitChild? row30336Orientation.signs box30336_5_gram11_run0 0 0 4 7 (-89116408366095) true = box30336_5_gram11_right := by decide +kernel

private def box30336_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram11_left.bind (run row30336Orientation.signs 32 0x76427632643242b1b29172913291b271923193212130312031b976a872a842a832a821a8a6986498a1b781b7b9a798a7b4879387438782a69286b1a571b491a471a4a894a694a9749874))).map Grid.toRows)
private def box30336_5_gram12_run0 : Option (Grid 12) := box30336_5_gram12_run0Rows.map Grid.ofRows
private theorem box30336_5_gram12_run0_eq : (box30336_5_gram11_left.bind (run row30336Orientation.signs 32 0x76427632643242b1b29172913291b271923193212130312031b976a872a842a832a821a8a6986498a1b781b7b9a798a7b4879387438782a69286b1a571b491a471a4a894a694a9749874)) = box30336_5_gram12_run0 := by decide +kernel

private def box30336_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram12_run0.bind (run row30336Orientation.signs 5 0x76427632643242b1b291))).map Grid.toRows)
private def box30336_5_gram12_run32 : Option (Grid 12) := box30336_5_gram12_run32Rows.map Grid.ofRows
private theorem box30336_5_gram12_run32_eq : (box30336_5_gram12_run0.bind (run row30336Orientation.signs 5 0x76427632643242b1b291)) = box30336_5_gram12_run32 := by decide +kernel

private theorem box30336_5_gram12_run : box30336_5_gram11_left.bind (run row30336Orientation.signs 37 0x76427632643242b1b29172913291b271923193212130312031b976a872a842a832a821a8a6986498a1b781b7b9a798a7b4879387438782a69286b1a571b491a471a4a894a694a9749874) = box30336_5_gram12_run32 :=
  run_from_eq row30336Orientation.signs 32 5 0x76427632643242b1b29172913291b271923193212130312031b976a872a842a832a821a8a6986498a1b781b7b9a798a7b4879387438782a69286b1a571b491a471a4a894a694a9749874 box30336_5_gram12_run0_eq (box30336_5_gram12_run32_eq)

def box30336_5_gram12 : Tree 12 := .close 37 0x76427632643242b1b29172913291b271923193212130312031b976a872a842a832a821a8a6986498a1b781b7b9a798a7b4879387438782a69286b1a571b491a471a4a894a694a9749874
private theorem box30336_5_gram12_checked : box30336_5_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box30336_5_gram12_run (by decide +kernel)

private def box30336_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram11_right.bind (run row30336Orientation.signs 26 0x986282918271923121303120321031b972a832a821a8b9a7ba87938782969286b1a591b471a4a8948194a9749874a174817492a3))).map Grid.toRows)
private def box30336_5_gram13_run0 : Option (Grid 12) := box30336_5_gram13_run0Rows.map Grid.ofRows
private theorem box30336_5_gram13_run0_eq : (box30336_5_gram11_right.bind (run row30336Orientation.signs 26 0x986282918271923121303120321031b972a832a821a8b9a7ba87938782969286b1a591b471a4a8948194a9749874a174817492a3)) = box30336_5_gram13_run0 := by decide +kernel

private theorem box30336_5_gram13_run : box30336_5_gram11_right.bind (run row30336Orientation.signs 26 0x986282918271923121303120321031b972a832a821a8b9a7ba87938782969286b1a591b471a4a8948194a9749874a174817492a3) = box30336_5_gram13_run0 :=
  box30336_5_gram13_run0_eq

def box30336_5_gram13 : Tree 12 := .close 26 0x986282918271923121303120321031b972a832a821a8b9a7ba87938782969286b1a591b471a4a8948194a9749874a174817492a3
private theorem box30336_5_gram13_checked : box30336_5_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box30336_5_gram13_run (by decide +kernel)

def box30336_5_gram11 : Tree 12 := .split 27 0xa3b7a1b7ba87a68787b3b387938771b487b3b4876487b38787b3b387b1a571a487b3a1b7b38771a487b398a7ba87b38787b3ba83b387 4 7 (-89116408366095) box30336_5_gram12 box30336_5_gram13
private theorem box30336_5_gram11_checked : box30336_5_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box30336_5_gram11_run box30336_5_gram11_left_eq box30336_5_gram11_right_eq box30336_5_gram12_checked box30336_5_gram13_checked

private def box30336_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram10_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_5_gram14_run0 : Option (Grid 12) := box30336_5_gram14_run0Rows.map Grid.ofRows
private theorem box30336_5_gram14_run0_eq : (box30336_5_gram10_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_5_gram14_run0 := by decide +kernel

private theorem box30336_5_gram14_run : box30336_5_gram10_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_5_gram14_run0 :=
  box30336_5_gram14_run0_eq

private def box30336_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram14_run0 0 0 4 7 (-89116408366095) false).map Grid.toRows)
private def box30336_5_gram14_left : Option (Grid 12) := box30336_5_gram14_leftRows.map Grid.ofRows
private theorem box30336_5_gram14_left_eq : splitChild? row30336Orientation.signs box30336_5_gram14_run0 0 0 4 7 (-89116408366095) false = box30336_5_gram14_left := by decide +kernel

private def box30336_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram14_run0 0 0 4 7 (-89116408366095) true).map Grid.toRows)
private def box30336_5_gram14_right : Option (Grid 12) := box30336_5_gram14_rightRows.map Grid.ofRows
private theorem box30336_5_gram14_right_eq : splitChild? row30336Orientation.signs box30336_5_gram14_run0 0 0 4 7 (-89116408366095) true = box30336_5_gram14_right := by decide +kernel

private def box30336_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram14_left.bind (run row30336Orientation.signs 11 0x32a691a471a4ba94a694a174a197648771b471a4a974))).map Grid.toRows)
private def box30336_5_gram15_run0 : Option (Grid 12) := box30336_5_gram15_run0Rows.map Grid.ofRows
private theorem box30336_5_gram15_run0_eq : (box30336_5_gram14_left.bind (run row30336Orientation.signs 11 0x32a691a471a4ba94a694a174a197648771b471a4a974)) = box30336_5_gram15_run0 := by decide +kernel

private theorem box30336_5_gram15_run : box30336_5_gram14_left.bind (run row30336Orientation.signs 11 0x32a691a471a4ba94a694a174a197648771b471a4a974) = box30336_5_gram15_run0 :=
  box30336_5_gram15_run0_eq

private def box30336_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram15_run0 0 0 7 8 (89116408366095) false).map Grid.toRows)
private def box30336_5_gram15_left : Option (Grid 12) := box30336_5_gram15_leftRows.map Grid.ofRows
private theorem box30336_5_gram15_left_eq : splitChild? row30336Orientation.signs box30336_5_gram15_run0 0 0 7 8 (89116408366095) false = box30336_5_gram15_left := by decide +kernel

private def box30336_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram15_run0 0 0 7 8 (89116408366095) true).map Grid.toRows)
private def box30336_5_gram15_right : Option (Grid 12) := box30336_5_gram15_rightRows.map Grid.ofRows
private theorem box30336_5_gram15_right_eq : splitChild? row30336Orientation.signs box30336_5_gram15_run0 0 0 7 8 (89116408366095) true = box30336_5_gram15_right := by decide +kernel

private def box30336_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram15_left.bind (run row30336Orientation.signs 23 0x42969271937672637691618481a2612072a882a6a632603232a0a0515021213031b732a6b1a5a3b781b7ba87b387))).map Grid.toRows)
private def box30336_5_gram16_run0 : Option (Grid 12) := box30336_5_gram16_run0Rows.map Grid.ofRows
private theorem box30336_5_gram16_run0_eq : (box30336_5_gram15_left.bind (run row30336Orientation.signs 23 0x42969271937672637691618481a2612072a882a6a632603232a0a0515021213031b732a6b1a5a3b781b7ba87b387)) = box30336_5_gram16_run0 := by decide +kernel

private theorem box30336_5_gram16_run : box30336_5_gram15_left.bind (run row30336Orientation.signs 23 0x42969271937672637691618481a2612072a882a6a632603232a0a0515021213031b732a6b1a5a3b781b7ba87b387) = box30336_5_gram16_run0 :=
  box30336_5_gram16_run0_eq

private def box30336_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram16_run0 0 0 4 7 (-100805217387497) false).map Grid.toRows)
private def box30336_5_gram16_left : Option (Grid 12) := box30336_5_gram16_leftRows.map Grid.ofRows
private theorem box30336_5_gram16_left_eq : splitChild? row30336Orientation.signs box30336_5_gram16_run0 0 0 4 7 (-100805217387497) false = box30336_5_gram16_left := by decide +kernel

private def box30336_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram16_run0 0 0 4 7 (-100805217387497) true).map Grid.toRows)
private def box30336_5_gram16_right : Option (Grid 12) := box30336_5_gram16_rightRows.map Grid.ofRows
private theorem box30336_5_gram16_right_eq : splitChild? row30336Orientation.signs box30336_5_gram16_run0 0 0 4 7 (-100805217387497) true = box30336_5_gram16_right := by decide +kernel

private def box30336_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram16_left.bind (run row30336Orientation.signs 23 0x72417231423121303120321032a821a8a3b743b781b731b7a19782a6b1a571b491a471a4ba94a694a974a874b471))).map Grid.toRows)
private def box30336_5_gram17_run0 : Option (Grid 12) := box30336_5_gram17_run0Rows.map Grid.ofRows
private theorem box30336_5_gram17_run0_eq : (box30336_5_gram16_left.bind (run row30336Orientation.signs 23 0x72417231423121303120321032a821a8a3b743b781b731b7a19782a6b1a571b491a471a4ba94a694a974a874b471)) = box30336_5_gram17_run0 := by decide +kernel

private theorem box30336_5_gram17_run : box30336_5_gram16_left.bind (run row30336Orientation.signs 23 0x72417231423121303120321032a821a8a3b743b781b731b7a19782a6b1a571b491a471a4ba94a694a974a874b471) = box30336_5_gram17_run0 :=
  box30336_5_gram17_run0_eq

def box30336_5_gram17 : Tree 12 := .close 23 0x72417231423121303120321032a821a8a3b743b781b731b7a19782a6b1a571b491a471a4ba94a694a974a874b471
private theorem box30336_5_gram17_checked : box30336_5_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box30336_5_gram17_run (by decide +kernel)

private def box30336_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram16_right.bind (run row30336Orientation.signs 12 0x329193712130312032a821a882a671a4a694a974a8748174))).map Grid.toRows)
private def box30336_5_gram18_run0 : Option (Grid 12) := box30336_5_gram18_run0Rows.map Grid.ofRows
private theorem box30336_5_gram18_run0_eq : (box30336_5_gram16_right.bind (run row30336Orientation.signs 12 0x329193712130312032a821a882a671a4a694a974a8748174)) = box30336_5_gram18_run0 := by decide +kernel

private theorem box30336_5_gram18_run : box30336_5_gram16_right.bind (run row30336Orientation.signs 12 0x329193712130312032a821a882a671a4a694a974a8748174) = box30336_5_gram18_run0 :=
  box30336_5_gram18_run0_eq

def box30336_5_gram18 : Tree 12 := .close 12 0x329193712130312032a821a882a671a4a694a974a8748174
private theorem box30336_5_gram18_checked : box30336_5_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box30336_5_gram18_run (by decide +kernel)

def box30336_5_gram16 : Tree 12 := .split 23 0x42969271937672637691618481a2612072a882a6a632603232a0a0515021213031b732a6b1a5a3b781b7ba87b387 4 7 (-100805217387497) box30336_5_gram17 box30336_5_gram18
private theorem box30336_5_gram16_checked : box30336_5_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box30336_5_gram16_run box30336_5_gram16_left_eq box30336_5_gram16_right_eq box30336_5_gram17_checked box30336_5_gram18_checked

private def box30336_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram15_right.bind (run row30336Orientation.signs 16 0xa63232a0a23032a6a694a06360a2a05150212130a3b731b7ba87a6876487b387))).map Grid.toRows)
private def box30336_5_gram19_run0 : Option (Grid 12) := box30336_5_gram19_run0Rows.map Grid.ofRows
private theorem box30336_5_gram19_run0_eq : (box30336_5_gram15_right.bind (run row30336Orientation.signs 16 0xa63232a0a23032a6a694a06360a2a05150212130a3b731b7ba87a6876487b387)) = box30336_5_gram19_run0 := by decide +kernel

private theorem box30336_5_gram19_run : box30336_5_gram15_right.bind (run row30336Orientation.signs 16 0xa63232a0a23032a6a694a06360a2a05150212130a3b731b7ba87a6876487b387) = box30336_5_gram19_run0 :=
  box30336_5_gram19_run0_eq

def box30336_5_gram19 : Tree 12 := .close 16 0xa63232a0a23032a6a694a06360a2a05150212130a3b731b7ba87a6876487b387
private theorem box30336_5_gram19_checked : box30336_5_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box30336_5_gram19_run (by decide +kernel)

def box30336_5_gram15 : Tree 12 := .split 11 0x32a691a471a4ba94a694a174a197648771b471a4a974 7 8 (89116408366095) box30336_5_gram16 box30336_5_gram19
private theorem box30336_5_gram15_checked : box30336_5_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box30336_5_gram15_run box30336_5_gram15_left_eq box30336_5_gram15_right_eq box30336_5_gram16_checked box30336_5_gram19_checked

private def box30336_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram14_right.bind (run row30336Orientation.signs 6 0xa19771a4a19771a4ba94a974))).map Grid.toRows)
private def box30336_5_gram20_run0 : Option (Grid 12) := box30336_5_gram20_run0Rows.map Grid.ofRows
private theorem box30336_5_gram20_run0_eq : (box30336_5_gram14_right.bind (run row30336Orientation.signs 6 0xa19771a4a19771a4ba94a974)) = box30336_5_gram20_run0 := by decide +kernel

private theorem box30336_5_gram20_run : box30336_5_gram14_right.bind (run row30336Orientation.signs 6 0xa19771a4a19771a4ba94a974) = box30336_5_gram20_run0 :=
  box30336_5_gram20_run0_eq

private def box30336_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram20_run0 0 0 7 8 (89116408366095) false).map Grid.toRows)
private def box30336_5_gram20_left : Option (Grid 12) := box30336_5_gram20_leftRows.map Grid.ofRows
private theorem box30336_5_gram20_left_eq : splitChild? row30336Orientation.signs box30336_5_gram20_run0 0 0 7 8 (89116408366095) false = box30336_5_gram20_left := by decide +kernel

private def box30336_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram20_run0 0 0 7 8 (89116408366095) true).map Grid.toRows)
private def box30336_5_gram20_right : Option (Grid 12) := box30336_5_gram20_rightRows.map Grid.ofRows
private theorem box30336_5_gram20_right_eq : splitChild? row30336Orientation.signs box30336_5_gram20_run0 0 0 7 8 (89116408366095) true = box30336_5_gram20_right := by decide +kernel

private def box30336_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram20_left.bind (run row30336Orientation.signs 12 0x829692a3938771b49874a3b743b798a7ba87b487b387a874))).map Grid.toRows)
private def box30336_5_gram21_run0 : Option (Grid 12) := box30336_5_gram21_run0Rows.map Grid.ofRows
private theorem box30336_5_gram21_run0_eq : (box30336_5_gram20_left.bind (run row30336Orientation.signs 12 0x829692a3938771b49874a3b743b798a7ba87b487b387a874)) = box30336_5_gram21_run0 := by decide +kernel

private theorem box30336_5_gram21_run : box30336_5_gram20_left.bind (run row30336Orientation.signs 12 0x829692a3938771b49874a3b743b798a7ba87b487b387a874) = box30336_5_gram21_run0 :=
  box30336_5_gram21_run0_eq

private def box30336_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram21_run0 0 0 4 7 (-77427599344694) false).map Grid.toRows)
private def box30336_5_gram21_left : Option (Grid 12) := box30336_5_gram21_leftRows.map Grid.ofRows
private theorem box30336_5_gram21_left_eq : splitChild? row30336Orientation.signs box30336_5_gram21_run0 0 0 4 7 (-77427599344694) false = box30336_5_gram21_left := by decide +kernel

private def box30336_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram21_run0 0 0 4 7 (-77427599344694) true).map Grid.toRows)
private def box30336_5_gram21_right : Option (Grid 12) := box30336_5_gram21_rightRows.map Grid.ofRows
private theorem box30336_5_gram21_right_eq : splitChild? row30336Orientation.signs box30336_5_gram21_run0 0 0 4 7 (-77427599344694) true = box30336_5_gram21_right := by decide +kernel

private def box30336_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram21_left.bind (run row30336Orientation.signs 18 0xa23121303120321032a821a831b78296b1a5a174817492a882a671b4a894a694a9749874))).map Grid.toRows)
private def box30336_5_gram22_run0 : Option (Grid 12) := box30336_5_gram22_run0Rows.map Grid.ofRows
private theorem box30336_5_gram22_run0_eq : (box30336_5_gram21_left.bind (run row30336Orientation.signs 18 0xa23121303120321032a821a831b78296b1a5a174817492a882a671b4a894a694a9749874)) = box30336_5_gram22_run0 := by decide +kernel

private theorem box30336_5_gram22_run : box30336_5_gram21_left.bind (run row30336Orientation.signs 18 0xa23121303120321032a821a831b78296b1a5a174817492a882a671b4a894a694a9749874) = box30336_5_gram22_run0 :=
  box30336_5_gram22_run0_eq

def box30336_5_gram22 : Tree 12 := .close 18 0xa23121303120321032a821a831b78296b1a5a174817492a882a671b4a894a694a9749874
private theorem box30336_5_gram22_checked : box30336_5_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box30336_5_gram22_run (by decide +kernel)

private def box30336_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram21_right.bind (run row30336Orientation.signs 32 0x432121303120321032a8219882964296928692a382a381a22130321032a821a8a3b731b78296b1a591b471b49384ba7492a86498b4874387829671a4a894a9749874a1748174))).map Grid.toRows)
private def box30336_5_gram23_run0 : Option (Grid 12) := box30336_5_gram23_run0Rows.map Grid.ofRows
private theorem box30336_5_gram23_run0_eq : (box30336_5_gram21_right.bind (run row30336Orientation.signs 32 0x432121303120321032a8219882964296928692a382a381a22130321032a821a8a3b731b78296b1a591b471b49384ba7492a86498b4874387829671a4a894a9749874a1748174)) = box30336_5_gram23_run0 := by decide +kernel

private def box30336_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram23_run0.bind (run row30336Orientation.signs 3 0x432121303120))).map Grid.toRows)
private def box30336_5_gram23_run32 : Option (Grid 12) := box30336_5_gram23_run32Rows.map Grid.ofRows
private theorem box30336_5_gram23_run32_eq : (box30336_5_gram23_run0.bind (run row30336Orientation.signs 3 0x432121303120)) = box30336_5_gram23_run32 := by decide +kernel

private theorem box30336_5_gram23_run : box30336_5_gram21_right.bind (run row30336Orientation.signs 35 0x432121303120321032a8219882964296928692a382a381a22130321032a821a8a3b731b78296b1a591b471b49384ba7492a86498b4874387829671a4a894a9749874a1748174) = box30336_5_gram23_run32 :=
  run_from_eq row30336Orientation.signs 32 3 0x432121303120321032a8219882964296928692a382a381a22130321032a821a8a3b731b78296b1a591b471b49384ba7492a86498b4874387829671a4a894a9749874a1748174 box30336_5_gram23_run0_eq (box30336_5_gram23_run32_eq)

def box30336_5_gram23 : Tree 12 := .close 35 0x432121303120321032a8219882964296928692a382a381a22130321032a821a8a3b731b78296b1a591b471b49384ba7492a86498b4874387829671a4a894a9749874a1748174
private theorem box30336_5_gram23_checked : box30336_5_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box30336_5_gram23_run (by decide +kernel)

def box30336_5_gram21 : Tree 12 := .split 12 0x829692a3938771b49874a3b743b798a7ba87b487b387a874 4 7 (-77427599344694) box30336_5_gram22 box30336_5_gram23
private theorem box30336_5_gram21_checked : box30336_5_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box30336_5_gram21_run box30336_5_gram21_left_eq box30336_5_gram21_right_eq box30336_5_gram22_checked box30336_5_gram23_checked

private def box30336_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram20_right.bind (run row30336Orientation.signs 7 0xb1a5a694a3b7ba87a6876487b387))).map Grid.toRows)
private def box30336_5_gram24_run0 : Option (Grid 12) := box30336_5_gram24_run0Rows.map Grid.ofRows
private theorem box30336_5_gram24_run0_eq : (box30336_5_gram20_right.bind (run row30336Orientation.signs 7 0xb1a5a694a3b7ba87a6876487b387)) = box30336_5_gram24_run0 := by decide +kernel

private theorem box30336_5_gram24_run : box30336_5_gram20_right.bind (run row30336Orientation.signs 7 0xb1a5a694a3b7ba87a6876487b387) = box30336_5_gram24_run0 :=
  box30336_5_gram24_run0_eq

private def box30336_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram24_run0 0 0 4 7 (-77427599344694) false).map Grid.toRows)
private def box30336_5_gram24_left : Option (Grid 12) := box30336_5_gram24_leftRows.map Grid.ofRows
private theorem box30336_5_gram24_left_eq : splitChild? row30336Orientation.signs box30336_5_gram24_run0 0 0 4 7 (-77427599344694) false = box30336_5_gram24_left := by decide +kernel

private def box30336_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram24_run0 0 0 4 7 (-77427599344694) true).map Grid.toRows)
private def box30336_5_gram24_right : Option (Grid 12) := box30336_5_gram24_rightRows.map Grid.ofRows
private theorem box30336_5_gram24_right_eq : splitChild? row30336Orientation.signs box30336_5_gram24_run0 0 0 4 7 (-77427599344694) true = box30336_5_gram24_right := by decide +kernel

private def box30336_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram24_left.bind (run row30336Orientation.signs 32 0x7683764364a263a243a24382a63276914271423182a032a0a23021306120312063b832a860a8428782a672a642862176617482a380a37263a063a6326032b6917691b671a05132a02130612072a882a632a6a694a174617460a36032a0515021213032a843b731b7b9a7648782a671b491a471a4a69476946184a974a1748174))).map Grid.toRows)
private def box30336_5_gram25_run0 : Option (Grid 12) := box30336_5_gram25_run0Rows.map Grid.ofRows
private theorem box30336_5_gram25_run0_eq : (box30336_5_gram24_left.bind (run row30336Orientation.signs 32 0x7683764364a263a243a24382a63276914271423182a032a0a23021306120312063b832a860a8428782a672a642862176617482a380a37263a063a6326032b6917691b671a05132a02130612072a882a632a6a694a174617460a36032a0515021213032a843b731b7b9a7648782a671b491a471a4a69476946184a974a1748174)) = box30336_5_gram25_run0 := by decide +kernel

private def box30336_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram25_run0.bind (run row30336Orientation.signs 32 0x7683764364a263a243a24382a63276914271423182a032a0a23021306120312063b832a860a8428782a672a642862176617482a380a37263a063a6326032b691))).map Grid.toRows)
private def box30336_5_gram25_run32 : Option (Grid 12) := box30336_5_gram25_run32Rows.map Grid.ofRows
private theorem box30336_5_gram25_run32_eq : (box30336_5_gram25_run0.bind (run row30336Orientation.signs 32 0x7683764364a263a243a24382a63276914271423182a032a0a23021306120312063b832a860a8428782a672a642862176617482a380a37263a063a6326032b691)) = box30336_5_gram25_run32 := by decide +kernel

private theorem box30336_5_gram25_run : box30336_5_gram24_left.bind (run row30336Orientation.signs 64 0x7683764364a263a243a24382a63276914271423182a032a0a23021306120312063b832a860a8428782a672a642862176617482a380a37263a063a6326032b6917691b671a05132a02130612072a882a632a6a694a174617460a36032a0515021213032a843b731b7b9a7648782a671b491a471a4a69476946184a974a1748174) = box30336_5_gram25_run32 :=
  run_from_eq row30336Orientation.signs 32 32 0x7683764364a263a243a24382a63276914271423182a032a0a23021306120312063b832a860a8428782a672a642862176617482a380a37263a063a6326032b6917691b671a05132a02130612072a882a632a6a694a174617460a36032a0515021213032a843b731b7b9a7648782a671b491a471a4a69476946184a974a1748174 box30336_5_gram25_run0_eq (box30336_5_gram25_run32_eq)

def box30336_5_gram25 : Tree 12 := .close 64 0x7683764364a263a243a24382a63276914271423182a032a0a23021306120312063b832a860a8428782a672a642862176617482a380a37263a063a6326032b6917691b671a05132a02130612072a882a632a6a694a174617460a36032a0515021213032a843b731b7b9a7648782a671b491a471a4a69476946184a974a1748174
private theorem box30336_5_gram25_checked : box30336_5_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box30336_5_gram25_run (by decide +kernel)

private def box30336_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram24_right.bind (run row30336Orientation.signs 32 0x31623142613242714231432132a02130312063a872a832a882a6219692864286617482a3a0636172a6326032769132a021306320612032a860a8a3b771b46184ba7480a381a26032a0515021213092a872a832a843b731b798a7b48782a671a47694a974a8749874a174))).map Grid.toRows)
private def box30336_5_gram26_run0 : Option (Grid 12) := box30336_5_gram26_run0Rows.map Grid.ofRows
private theorem box30336_5_gram26_run0_eq : (box30336_5_gram24_right.bind (run row30336Orientation.signs 32 0x31623142613242714231432132a02130312063a872a832a882a6219692864286617482a3a0636172a6326032769132a021306320612032a860a8a3b771b46184ba7480a381a26032a0515021213092a872a832a843b731b798a7b48782a671a47694a974a8749874a174)) = box30336_5_gram26_run0 := by decide +kernel

private def box30336_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram26_run0.bind (run row30336Orientation.signs 21 0x31623142613242714231432132a02130312063a872a832a882a6219692864286617482a3a0636172a632))).map Grid.toRows)
private def box30336_5_gram26_run32 : Option (Grid 12) := box30336_5_gram26_run32Rows.map Grid.ofRows
private theorem box30336_5_gram26_run32_eq : (box30336_5_gram26_run0.bind (run row30336Orientation.signs 21 0x31623142613242714231432132a02130312063a872a832a882a6219692864286617482a3a0636172a632)) = box30336_5_gram26_run32 := by decide +kernel

private theorem box30336_5_gram26_run : box30336_5_gram24_right.bind (run row30336Orientation.signs 53 0x31623142613242714231432132a02130312063a872a832a882a6219692864286617482a3a0636172a6326032769132a021306320612032a860a8a3b771b46184ba7480a381a26032a0515021213092a872a832a843b731b798a7b48782a671a47694a974a8749874a174) = box30336_5_gram26_run32 :=
  run_from_eq row30336Orientation.signs 32 21 0x31623142613242714231432132a02130312063a872a832a882a6219692864286617482a3a0636172a6326032769132a021306320612032a860a8a3b771b46184ba7480a381a26032a0515021213092a872a832a843b731b798a7b48782a671a47694a974a8749874a174 box30336_5_gram26_run0_eq (box30336_5_gram26_run32_eq)

def box30336_5_gram26 : Tree 12 := .close 53 0x31623142613242714231432132a02130312063a872a832a882a6219692864286617482a3a0636172a6326032769132a021306320612032a860a8a3b771b46184ba7480a381a26032a0515021213092a872a832a843b731b798a7b48782a671a47694a974a8749874a174
private theorem box30336_5_gram26_checked : box30336_5_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box30336_5_gram26_run (by decide +kernel)

def box30336_5_gram24 : Tree 12 := .split 7 0xb1a5a694a3b7ba87a6876487b387 4 7 (-77427599344694) box30336_5_gram25 box30336_5_gram26
private theorem box30336_5_gram24_checked : box30336_5_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box30336_5_gram24_run box30336_5_gram24_left_eq box30336_5_gram24_right_eq box30336_5_gram25_checked box30336_5_gram26_checked

def box30336_5_gram20 : Tree 12 := .split 6 0xa19771a4a19771a4ba94a974 7 8 (89116408366095) box30336_5_gram21 box30336_5_gram24
private theorem box30336_5_gram20_checked : box30336_5_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box30336_5_gram20_run box30336_5_gram20_left_eq box30336_5_gram20_right_eq box30336_5_gram21_checked box30336_5_gram24_checked

def box30336_5_gram14 : Tree 12 := .split 1 0x6487 4 7 (-89116408366095) box30336_5_gram15 box30336_5_gram20
private theorem box30336_5_gram14_checked : box30336_5_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box30336_5_gram14_run box30336_5_gram14_left_eq box30336_5_gram14_right_eq box30336_5_gram15_checked box30336_5_gram20_checked

def box30336_5_gram10 : Tree 12 := .split 4 0xa1b471b4ba94a974 7 8 (65738790323292) box30336_5_gram11 box30336_5_gram14
private theorem box30336_5_gram10_checked : box30336_5_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box30336_5_gram10_run box30336_5_gram10_left_eq box30336_5_gram10_right_eq box30336_5_gram11_checked box30336_5_gram14_checked

private def box30336_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram9_right.bind (run row30336Orientation.signs 20 0x817474a971b491a4a974a17474a9a97474a9a97474a9a19771b4a97474a9a97474a9ba947194a974))).map Grid.toRows)
private def box30336_5_gram27_run0 : Option (Grid 12) := box30336_5_gram27_run0Rows.map Grid.ofRows
private theorem box30336_5_gram27_run0_eq : (box30336_5_gram9_right.bind (run row30336Orientation.signs 20 0x817474a971b491a4a974a17474a9a97474a9a97474a9a19771b4a97474a9a97474a9ba947194a974)) = box30336_5_gram27_run0 := by decide +kernel

private theorem box30336_5_gram27_run : box30336_5_gram9_right.bind (run row30336Orientation.signs 20 0x817474a971b491a4a974a17474a9a97474a9a97474a9a19771b4a97474a9a97474a9ba947194a974) = box30336_5_gram27_run0 :=
  box30336_5_gram27_run0_eq

private def box30336_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram27_run0 0 0 7 8 (65738790323292) false).map Grid.toRows)
private def box30336_5_gram27_left : Option (Grid 12) := box30336_5_gram27_leftRows.map Grid.ofRows
private theorem box30336_5_gram27_left_eq : splitChild? row30336Orientation.signs box30336_5_gram27_run0 0 0 7 8 (65738790323292) false = box30336_5_gram27_left := by decide +kernel

private def box30336_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram27_run0 0 0 7 8 (65738790323292) true).map Grid.toRows)
private def box30336_5_gram27_right : Option (Grid 12) := box30336_5_gram27_rightRows.map Grid.ofRows
private theorem box30336_5_gram27_right_eq : splitChild? row30336Orientation.signs box30336_5_gram27_run0 0 0 7 8 (65738790323292) true = box30336_5_gram27_right := by decide +kernel

private def box30336_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram27_left.bind (run row30336Orientation.signs 19 0x21a5a29392632130321031b993a832a821a8a3b7b9a7b3878296b1a5a894ba74987481749871))).map Grid.toRows)
private def box30336_5_gram28_run0 : Option (Grid 12) := box30336_5_gram28_run0Rows.map Grid.ofRows
private theorem box30336_5_gram28_run0_eq : (box30336_5_gram27_left.bind (run row30336Orientation.signs 19 0x21a5a29392632130321031b993a832a821a8a3b7b9a7b3878296b1a5a894ba74987481749871)) = box30336_5_gram28_run0 := by decide +kernel

private theorem box30336_5_gram28_run : box30336_5_gram27_left.bind (run row30336Orientation.signs 19 0x21a5a29392632130321031b993a832a821a8a3b7b9a7b3878296b1a5a894ba74987481749871) = box30336_5_gram28_run0 :=
  box30336_5_gram28_run0_eq

def box30336_5_gram28 : Tree 12 := .close 19 0x21a5a29392632130321031b993a832a821a8a3b7b9a7b3878296b1a5a894ba74987481749871
private theorem box30336_5_gram28_checked : box30336_5_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box30336_5_gram28_run (by decide +kernel)

private def box30336_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram27_right.bind (run row30336Orientation.signs 9 0xa693a3b798a7b1a5a694ba74a8746487b387))).map Grid.toRows)
private def box30336_5_gram29_run0 : Option (Grid 12) := box30336_5_gram29_run0Rows.map Grid.ofRows
private theorem box30336_5_gram29_run0_eq : (box30336_5_gram27_right.bind (run row30336Orientation.signs 9 0xa693a3b798a7b1a5a694ba74a8746487b387)) = box30336_5_gram29_run0 := by decide +kernel

private theorem box30336_5_gram29_run : box30336_5_gram27_right.bind (run row30336Orientation.signs 9 0xa693a3b798a7b1a5a694ba74a8746487b387) = box30336_5_gram29_run0 :=
  box30336_5_gram29_run0_eq

private def box30336_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram29_run0 0 0 7 8 (89116408366095) false).map Grid.toRows)
private def box30336_5_gram29_left : Option (Grid 12) := box30336_5_gram29_leftRows.map Grid.ofRows
private theorem box30336_5_gram29_left_eq : splitChild? row30336Orientation.signs box30336_5_gram29_run0 0 0 7 8 (89116408366095) false = box30336_5_gram29_left := by decide +kernel

private def box30336_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram29_run0 0 0 7 8 (89116408366095) true).map Grid.toRows)
private def box30336_5_gram29_right : Option (Grid 12) := box30336_5_gram29_rightRows.map Grid.ofRows
private theorem box30336_5_gram29_right_eq : splitChild? row30336Orientation.signs box30336_5_gram29_run0 0 0 7 8 (89116408366095) true = box30336_5_gram29_right := by decide +kernel

private def box30336_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram29_left.bind (run row30336Orientation.signs 15 0xa86363a2a632321031b993a863a821a8a698b9a782a68296a89498748174))).map Grid.toRows)
private def box30336_5_gram30_run0 : Option (Grid 12) := box30336_5_gram30_run0Rows.map Grid.ofRows
private theorem box30336_5_gram30_run0_eq : (box30336_5_gram29_left.bind (run row30336Orientation.signs 15 0xa86363a2a632321031b993a863a821a8a698b9a782a68296a89498748174)) = box30336_5_gram30_run0 := by decide +kernel

private theorem box30336_5_gram30_run : box30336_5_gram29_left.bind (run row30336Orientation.signs 15 0xa86363a2a632321031b993a863a821a8a698b9a782a68296a89498748174) = box30336_5_gram30_run0 :=
  box30336_5_gram30_run0_eq

def box30336_5_gram30 : Tree 12 := .close 15 0xa86363a2a632321031b993a863a821a8a698b9a782a68296a89498748174
private theorem box30336_5_gram30_checked : box30336_5_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box30336_5_gram30_run (by decide +kernel)

private def box30336_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram29_right.bind (run row30336Orientation.signs 17 0x321032a8219882a6928682a3321021a8a698a3b731b7b38782a68296a89481949874))).map Grid.toRows)
private def box30336_5_gram31_run0 : Option (Grid 12) := box30336_5_gram31_run0Rows.map Grid.ofRows
private theorem box30336_5_gram31_run0_eq : (box30336_5_gram29_right.bind (run row30336Orientation.signs 17 0x321032a8219882a6928682a3321021a8a698a3b731b7b38782a68296a89481949874)) = box30336_5_gram31_run0 := by decide +kernel

private theorem box30336_5_gram31_run : box30336_5_gram29_right.bind (run row30336Orientation.signs 17 0x321032a8219882a6928682a3321021a8a698a3b731b7b38782a68296a89481949874) = box30336_5_gram31_run0 :=
  box30336_5_gram31_run0_eq

def box30336_5_gram31 : Tree 12 := .close 17 0x321032a8219882a6928682a3321021a8a698a3b731b7b38782a68296a89481949874
private theorem box30336_5_gram31_checked : box30336_5_gram31.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box30336_5_gram31_run (by decide +kernel)

def box30336_5_gram29 : Tree 12 := .split 9 0xa693a3b798a7b1a5a694ba74a8746487b387 7 8 (89116408366095) box30336_5_gram30 box30336_5_gram31
private theorem box30336_5_gram29_checked : box30336_5_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box30336_5_gram29_run box30336_5_gram29_left_eq box30336_5_gram29_right_eq box30336_5_gram30_checked box30336_5_gram31_checked

def box30336_5_gram27 : Tree 12 := .split 20 0x817474a971b491a4a974a17474a9a97474a9a97474a9a19771b4a97474a9a97474a9ba947194a974 7 8 (65738790323292) box30336_5_gram28 box30336_5_gram29
private theorem box30336_5_gram27_checked : box30336_5_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box30336_5_gram27_run box30336_5_gram27_left_eq box30336_5_gram27_right_eq box30336_5_gram28_checked box30336_5_gram29_checked

def box30336_5_gram9 : Tree 12 := .split 0 0x0 4 7 (-65738790323292) box30336_5_gram10 box30336_5_gram27
private theorem box30336_5_gram9_checked : box30336_5_gram9.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box30336_5_gram9_run box30336_5_gram9_left_eq box30336_5_gram9_right_eq box30336_5_gram10_checked box30336_5_gram27_checked

private def box30336_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram8_right.bind (run row30336Orientation.signs 2 0x72a8a687))).map Grid.toRows)
private def box30336_5_gram32_run0 : Option (Grid 12) := box30336_5_gram32_run0Rows.map Grid.ofRows
private theorem box30336_5_gram32_run0_eq : (box30336_5_gram8_right.bind (run row30336Orientation.signs 2 0x72a8a687)) = box30336_5_gram32_run0 := by decide +kernel

private theorem box30336_5_gram32_run : box30336_5_gram8_right.bind (run row30336Orientation.signs 2 0x72a8a687) = box30336_5_gram32_run0 :=
  box30336_5_gram32_run0_eq

private def box30336_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram32_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box30336_5_gram32_left : Option (Grid 12) := box30336_5_gram32_leftRows.map Grid.ofRows
private theorem box30336_5_gram32_left_eq : splitChild? row30336Orientation.signs box30336_5_gram32_run0 0 0 4 7 (-65738790323292) false = box30336_5_gram32_left := by decide +kernel

private def box30336_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram32_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box30336_5_gram32_right : Option (Grid 12) := box30336_5_gram32_rightRows.map Grid.ofRows
private theorem box30336_5_gram32_right_eq : splitChild? row30336Orientation.signs box30336_5_gram32_run0 0 0 4 7 (-65738790323292) true = box30336_5_gram32_right := by decide +kernel

private def box30336_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram32_left.bind (run row30336Orientation.signs 11 0x7286a19782a671a4a69461846487a1b471b4ba94a974))).map Grid.toRows)
private def box30336_5_gram33_run0 : Option (Grid 12) := box30336_5_gram33_run0Rows.map Grid.ofRows
private theorem box30336_5_gram33_run0_eq : (box30336_5_gram32_left.bind (run row30336Orientation.signs 11 0x7286a19782a671a4a69461846487a1b471b4ba94a974)) = box30336_5_gram33_run0 := by decide +kernel

private theorem box30336_5_gram33_run : box30336_5_gram32_left.bind (run row30336Orientation.signs 11 0x7286a19782a671a4a69461846487a1b471b4ba94a974) = box30336_5_gram33_run0 :=
  box30336_5_gram33_run0_eq

private def box30336_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram33_run0 0 0 7 8 (137904565935167) false).map Grid.toRows)
private def box30336_5_gram33_left : Option (Grid 12) := box30336_5_gram33_leftRows.map Grid.ofRows
private theorem box30336_5_gram33_left_eq : splitChild? row30336Orientation.signs box30336_5_gram33_run0 0 0 7 8 (137904565935167) false = box30336_5_gram33_left := by decide +kernel

private def box30336_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram33_run0 0 0 7 8 (137904565935167) true).map Grid.toRows)
private def box30336_5_gram33_right : Option (Grid 12) := box30336_5_gram33_rightRows.map Grid.ofRows
private theorem box30336_5_gram33_right_eq : splitChild? row30336Orientation.signs box30336_5_gram33_run0 0 0 7 8 (137904565935167) true = box30336_5_gram33_right := by decide +kernel

private def box30336_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram33_left.bind (run row30336Orientation.signs 3 0x76a8ba87b387))).map Grid.toRows)
private def box30336_5_gram34_run0 : Option (Grid 12) := box30336_5_gram34_run0Rows.map Grid.ofRows
private theorem box30336_5_gram34_run0_eq : (box30336_5_gram33_left.bind (run row30336Orientation.signs 3 0x76a8ba87b387)) = box30336_5_gram34_run0 := by decide +kernel

private theorem box30336_5_gram34_run : box30336_5_gram33_left.bind (run row30336Orientation.signs 3 0x76a8ba87b387) = box30336_5_gram34_run0 :=
  box30336_5_gram34_run0_eq

private def box30336_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram34_run0 0 0 4 7 (-89116408366095) false).map Grid.toRows)
private def box30336_5_gram34_left : Option (Grid 12) := box30336_5_gram34_leftRows.map Grid.ofRows
private theorem box30336_5_gram34_left_eq : splitChild? row30336Orientation.signs box30336_5_gram34_run0 0 0 4 7 (-89116408366095) false = box30336_5_gram34_left := by decide +kernel

private def box30336_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram34_run0 0 0 4 7 (-89116408366095) true).map Grid.toRows)
private def box30336_5_gram34_right : Option (Grid 12) := box30336_5_gram34_rightRows.map Grid.ofRows
private theorem box30336_5_gram34_right_eq : splitChild? row30336Orientation.signs box30336_5_gram34_run0 0 0 4 7 (-89116408366095) true = box30336_5_gram34_right := by decide +kernel

private def box30336_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram34_left.bind (run row30336Orientation.signs 23 0x432121303120321032a843b731b7428782a672a642969286a876a376217671b471a4a69476846184a97498748174))).map Grid.toRows)
private def box30336_5_gram35_run0 : Option (Grid 12) := box30336_5_gram35_run0Rows.map Grid.ofRows
private theorem box30336_5_gram35_run0_eq : (box30336_5_gram34_left.bind (run row30336Orientation.signs 23 0x432121303120321032a843b731b7428782a672a642969286a876a376217671b471a4a69476846184a97498748174)) = box30336_5_gram35_run0 := by decide +kernel

private theorem box30336_5_gram35_run : box30336_5_gram34_left.bind (run row30336Orientation.signs 23 0x432121303120321032a843b731b7428782a672a642969286a876a376217671b471a4a69476846184a97498748174) = box30336_5_gram35_run0 :=
  box30336_5_gram35_run0_eq

def box30336_5_gram35 : Tree 12 := .close 23 0x432121303120321032a843b731b7428782a672a642969286a876a376217671b471a4a69476846184a97498748174
private theorem box30336_5_gram35_checked : box30336_5_gram35.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box30336_5_gram35_run (by decide +kernel)

private def box30336_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram34_right.bind (run row30336Orientation.signs 32 0xa07660a3708380a260a2a06260717083a06380a2603232a070a6a07660a3708380a26032a051502132102196a1746172213063a832a8a3b731b7a197b1a571a46184ba74817492a8a197217671a4ba94a97498746174))).map Grid.toRows)
private def box30336_5_gram36_run0 : Option (Grid 12) := box30336_5_gram36_run0Rows.map Grid.ofRows
private theorem box30336_5_gram36_run0_eq : (box30336_5_gram34_right.bind (run row30336Orientation.signs 32 0xa07660a3708380a260a2a06260717083a06380a2603232a070a6a07660a3708380a26032a051502132102196a1746172213063a832a8a3b731b7a197b1a571a46184ba74817492a8a197217671a4ba94a97498746174)) = box30336_5_gram36_run0 := by decide +kernel

private def box30336_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram36_run0.bind (run row30336Orientation.signs 11 0xa07660a3708380a260a2a06260717083a06380a26032))).map Grid.toRows)
private def box30336_5_gram36_run32 : Option (Grid 12) := box30336_5_gram36_run32Rows.map Grid.ofRows
private theorem box30336_5_gram36_run32_eq : (box30336_5_gram36_run0.bind (run row30336Orientation.signs 11 0xa07660a3708380a260a2a06260717083a06380a26032)) = box30336_5_gram36_run32 := by decide +kernel

private theorem box30336_5_gram36_run : box30336_5_gram34_right.bind (run row30336Orientation.signs 43 0xa07660a3708380a260a2a06260717083a06380a2603232a070a6a07660a3708380a26032a051502132102196a1746172213063a832a8a3b731b7a197b1a571a46184ba74817492a8a197217671a4ba94a97498746174) = box30336_5_gram36_run32 :=
  run_from_eq row30336Orientation.signs 32 11 0xa07660a3708380a260a2a06260717083a06380a2603232a070a6a07660a3708380a26032a051502132102196a1746172213063a832a8a3b731b7a197b1a571a46184ba74817492a8a197217671a4ba94a97498746174 box30336_5_gram36_run0_eq (box30336_5_gram36_run32_eq)

def box30336_5_gram36 : Tree 12 := .close 43 0xa07660a3708380a260a2a06260717083a06380a2603232a070a6a07660a3708380a26032a051502132102196a1746172213063a832a8a3b731b7a197b1a571a46184ba74817492a8a197217671a4ba94a97498746174
private theorem box30336_5_gram36_checked : box30336_5_gram36.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box30336_5_gram36_run (by decide +kernel)

def box30336_5_gram34 : Tree 12 := .split 3 0x76a8ba87b387 4 7 (-89116408366095) box30336_5_gram35 box30336_5_gram36
private theorem box30336_5_gram34_checked : box30336_5_gram34.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box30336_5_gram34_run box30336_5_gram34_left_eq box30336_5_gram34_right_eq box30336_5_gram35_checked box30336_5_gram36_checked

private def box30336_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram33_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_5_gram37_run0 : Option (Grid 12) := box30336_5_gram37_run0Rows.map Grid.ofRows
private theorem box30336_5_gram37_run0_eq : (box30336_5_gram33_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_5_gram37_run0 := by decide +kernel

private theorem box30336_5_gram37_run : box30336_5_gram33_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_5_gram37_run0 :=
  box30336_5_gram37_run0_eq

def box30336_5_gram37 : Tree 12 := .close 1 0x6487
private theorem box30336_5_gram37_checked : box30336_5_gram37.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box30336_5_gram37_run (by decide +kernel)

def box30336_5_gram33 : Tree 12 := .split 11 0x7286a19782a671a4a69461846487a1b471b4ba94a974 7 8 (137904565935167) box30336_5_gram34 box30336_5_gram37
private theorem box30336_5_gram33_checked : box30336_5_gram33.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box30336_5_gram33_run box30336_5_gram33_left_eq box30336_5_gram33_right_eq box30336_5_gram34_checked box30336_5_gram37_checked

private def box30336_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram32_right.bind (run row30336Orientation.signs 32 0x74a9769481946184a97432a8a3b731b76487b38787a64296728674a9b3a882a671b4a694ba74a974987474a96487a97474a9a197a97474a971b4a97474a9ba947194a974))).map Grid.toRows)
private def box30336_5_gram38_run0 : Option (Grid 12) := box30336_5_gram38_run0Rows.map Grid.ofRows
private theorem box30336_5_gram38_run0_eq : (box30336_5_gram32_right.bind (run row30336Orientation.signs 32 0x74a9769481946184a97432a8a3b731b76487b38787a64296728674a9b3a882a671b4a694ba74a974987474a96487a97474a9a197a97474a971b4a97474a9ba947194a974)) = box30336_5_gram38_run0 := by decide +kernel

private def box30336_5_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram38_run0.bind (run row30336Orientation.signs 2 0x74a97694))).map Grid.toRows)
private def box30336_5_gram38_run32 : Option (Grid 12) := box30336_5_gram38_run32Rows.map Grid.ofRows
private theorem box30336_5_gram38_run32_eq : (box30336_5_gram38_run0.bind (run row30336Orientation.signs 2 0x74a97694)) = box30336_5_gram38_run32 := by decide +kernel

private theorem box30336_5_gram38_run : box30336_5_gram32_right.bind (run row30336Orientation.signs 34 0x74a9769481946184a97432a8a3b731b76487b38787a64296728674a9b3a882a671b4a694ba74a974987474a96487a97474a9a197a97474a971b4a97474a9ba947194a974) = box30336_5_gram38_run32 :=
  run_from_eq row30336Orientation.signs 32 2 0x74a9769481946184a97432a8a3b731b76487b38787a64296728674a9b3a882a671b4a694ba74a974987474a96487a97474a9a197a97474a971b4a97474a9ba947194a974 box30336_5_gram38_run0_eq (box30336_5_gram38_run32_eq)

private def box30336_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram38_run32 0 0 7 8 (138486541685059) false).map Grid.toRows)
private def box30336_5_gram38_left : Option (Grid 12) := box30336_5_gram38_leftRows.map Grid.ofRows
private theorem box30336_5_gram38_left_eq : splitChild? row30336Orientation.signs box30336_5_gram38_run32 0 0 7 8 (138486541685059) false = box30336_5_gram38_left := by decide +kernel

private def box30336_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_5_gram38_run32 0 0 7 8 (138486541685059) true).map Grid.toRows)
private def box30336_5_gram38_right : Option (Grid 12) := box30336_5_gram38_rightRows.map Grid.ofRows
private theorem box30336_5_gram38_right_eq : splitChild? row30336Orientation.signs box30336_5_gram38_run32 0 0 7 8 (138486541685059) true = box30336_5_gram38_right := by decide +kernel

private def box30336_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram38_left.bind (run row30336Orientation.signs 21 0x432121303120321032a8a3b743b731b7b38782a642762176b1a571b4a69476946184ba74a17461742130))).map Grid.toRows)
private def box30336_5_gram39_run0 : Option (Grid 12) := box30336_5_gram39_run0Rows.map Grid.ofRows
private theorem box30336_5_gram39_run0_eq : (box30336_5_gram38_left.bind (run row30336Orientation.signs 21 0x432121303120321032a8a3b743b731b7b38782a642762176b1a571b4a69476946184ba74a17461742130)) = box30336_5_gram39_run0 := by decide +kernel

private theorem box30336_5_gram39_run : box30336_5_gram38_left.bind (run row30336Orientation.signs 21 0x432121303120321032a8a3b743b731b7b38782a642762176b1a571b4a69476946184ba74a17461742130) = box30336_5_gram39_run0 :=
  box30336_5_gram39_run0_eq

def box30336_5_gram39 : Tree 12 := .close 21 0x432121303120321032a8a3b743b731b7b38782a642762176b1a571b4a69476946184ba74a17461742130
private theorem box30336_5_gram39_checked : box30336_5_gram39.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box30336_5_gram39_run (by decide +kernel)

private def box30336_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_5_gram38_right.bind (run row30336Orientation.signs 1 0x8674))).map Grid.toRows)
private def box30336_5_gram40_run0 : Option (Grid 12) := box30336_5_gram40_run0Rows.map Grid.ofRows
private theorem box30336_5_gram40_run0_eq : (box30336_5_gram38_right.bind (run row30336Orientation.signs 1 0x8674)) = box30336_5_gram40_run0 := by decide +kernel

private theorem box30336_5_gram40_run : box30336_5_gram38_right.bind (run row30336Orientation.signs 1 0x8674) = box30336_5_gram40_run0 :=
  box30336_5_gram40_run0_eq

def box30336_5_gram40 : Tree 12 := .close 1 0x8674
private theorem box30336_5_gram40_checked : box30336_5_gram40.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box30336_5_gram40_run (by decide +kernel)

def box30336_5_gram38 : Tree 12 := .split 34 0x74a9769481946184a97432a8a3b731b76487b38787a64296728674a9b3a882a671b4a694ba74a974987474a96487a97474a9a197a97474a971b4a97474a9ba947194a974 7 8 (138486541685059) box30336_5_gram39 box30336_5_gram40
private theorem box30336_5_gram38_checked : box30336_5_gram38.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box30336_5_gram38_run box30336_5_gram38_left_eq box30336_5_gram38_right_eq box30336_5_gram39_checked box30336_5_gram40_checked

def box30336_5_gram32 : Tree 12 := .split 2 0x72a8a687 4 7 (-65738790323292) box30336_5_gram33 box30336_5_gram38
private theorem box30336_5_gram32_checked : box30336_5_gram32.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box30336_5_gram32_run box30336_5_gram32_left_eq box30336_5_gram32_right_eq box30336_5_gram33_checked box30336_5_gram38_checked

def box30336_5_gram8 : Tree 12 := .split 0 0x0 7 8 (112494026408898) box30336_5_gram9 box30336_5_gram32
private theorem box30336_5_gram8_checked : box30336_5_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_5_gram8_run box30336_5_gram8_left_eq box30336_5_gram8_right_eq box30336_5_gram9_checked box30336_5_gram32_checked

def box30336_5_gram0 : Tree 12 := .split 6 0x326091b482a3926372636032 4 7 (-112494026408898) box30336_5_gram1 box30336_5_gram8
private theorem box30336_5_gram0_checked : box30336_5_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_5_start = true :=
  Tree.checkToFrom_split_eq box30336_5_gram0_run box30336_5_gram0_left_eq box30336_5_gram0_right_eq box30336_5_gram1_checked box30336_5_gram8_checked

def box30336_5 : CoherenceTree 12 := .box box30336_5_gram0

theorem box30336_5_checked : box30336_5.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30336_5_gram0)
    box30336_5_start_eq box30336_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
