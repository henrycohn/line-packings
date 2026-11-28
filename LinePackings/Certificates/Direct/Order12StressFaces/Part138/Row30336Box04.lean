module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30336 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30336_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30336Pattern row30336Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30336_4_start : Option (Grid 12) := box30336_4_startRows.map Grid.ofRows
private theorem box30336_4_start_eq : (some (angleStart row30336Pattern row30336Cuts (205265626766245, 205635062673177))) = box30336_4_start := by decide +kernel

private def box30336_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_start.bind (run row30336Orientation.signs 4 0x3260603282a37263))).map Grid.toRows)
private def box30336_4_gram0_run0 : Option (Grid 12) := box30336_4_gram0_run0Rows.map Grid.ofRows
private theorem box30336_4_gram0_run0_eq : (box30336_4_start.bind (run row30336Orientation.signs 4 0x3260603282a37263)) = box30336_4_gram0_run0 := by decide +kernel

private theorem box30336_4_gram0_run : box30336_4_start.bind (run row30336Orientation.signs 4 0x3260603282a37263) = box30336_4_gram0_run0 :=
  box30336_4_gram0_run0_eq

private def box30336_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram0_run0 0 0 4 7 (-111770001300544) false).map Grid.toRows)
private def box30336_4_gram0_left : Option (Grid 12) := box30336_4_gram0_leftRows.map Grid.ofRows
private theorem box30336_4_gram0_left_eq : splitChild? row30336Orientation.signs box30336_4_gram0_run0 0 0 4 7 (-111770001300544) false = box30336_4_gram0_left := by decide +kernel

private def box30336_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram0_run0 0 0 4 7 (-111770001300544) true).map Grid.toRows)
private def box30336_4_gram0_right : Option (Grid 12) := box30336_4_gram0_rightRows.map Grid.ofRows
private theorem box30336_4_gram0_right_eq : splitChild? row30336Orientation.signs box30336_4_gram0_run0 0 0 4 7 (-111770001300544) true = box30336_4_gram0_right := by decide +kernel

private def box30336_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram0_left.bind (run row30336Orientation.signs 4 0x648775b471b4b374))).map Grid.toRows)
private def box30336_4_gram1_run0 : Option (Grid 12) := box30336_4_gram1_run0Rows.map Grid.ofRows
private theorem box30336_4_gram1_run0_eq : (box30336_4_gram0_left.bind (run row30336Orientation.signs 4 0x648775b471b4b374)) = box30336_4_gram1_run0 := by decide +kernel

private theorem box30336_4_gram1_run : box30336_4_gram0_left.bind (run row30336Orientation.signs 4 0x648775b471b4b374) = box30336_4_gram1_run0 :=
  box30336_4_gram1_run0_eq

private def box30336_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram1_run0 0 0 7 8 (81782999132096) false).map Grid.toRows)
private def box30336_4_gram1_left : Option (Grid 12) := box30336_4_gram1_leftRows.map Grid.ofRows
private theorem box30336_4_gram1_left_eq : splitChild? row30336Orientation.signs box30336_4_gram1_run0 0 0 7 8 (81782999132096) false = box30336_4_gram1_left := by decide +kernel

private def box30336_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram1_run0 0 0 7 8 (81782999132096) true).map Grid.toRows)
private def box30336_4_gram1_right : Option (Grid 12) := box30336_4_gram1_rightRows.map Grid.ofRows
private theorem box30336_4_gram1_right_eq : splitChild? row30336Orientation.signs box30336_4_gram1_run0 0 0 7 8 (81782999132096) true = box30336_4_gram1_right := by decide +kernel

private def box30336_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram1_left.bind (run row30336Orientation.signs 4 0xa1b4ba83a687b387))).map Grid.toRows)
private def box30336_4_gram2_run0 : Option (Grid 12) := box30336_4_gram2_run0Rows.map Grid.ofRows
private theorem box30336_4_gram2_run0_eq : (box30336_4_gram1_left.bind (run row30336Orientation.signs 4 0xa1b4ba83a687b387)) = box30336_4_gram2_run0 := by decide +kernel

private theorem box30336_4_gram2_run : box30336_4_gram1_left.bind (run row30336Orientation.signs 4 0xa1b4ba83a687b387) = box30336_4_gram2_run0 :=
  box30336_4_gram2_run0_eq

private def box30336_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram2_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box30336_4_gram2_left : Option (Grid 12) := box30336_4_gram2_leftRows.map Grid.ofRows
private theorem box30336_4_gram2_left_eq : splitChild? row30336Orientation.signs box30336_4_gram2_run0 0 0 4 7 (-158702531986861) false = box30336_4_gram2_left := by decide +kernel

private def box30336_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram2_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box30336_4_gram2_right : Option (Grid 12) := box30336_4_gram2_rightRows.map Grid.ofRows
private theorem box30336_4_gram2_right_eq : splitChild? row30336Orientation.signs box30336_4_gram2_run0 0 0 4 7 (-158702531986861) true = box30336_4_gram2_right := by decide +kernel

private def box30336_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram2_left.bind (run row30336Orientation.signs 1 0xb374))).map Grid.toRows)
private def box30336_4_gram3_run0 : Option (Grid 12) := box30336_4_gram3_run0Rows.map Grid.ofRows
private theorem box30336_4_gram3_run0_eq : (box30336_4_gram2_left.bind (run row30336Orientation.signs 1 0xb374)) = box30336_4_gram3_run0 := by decide +kernel

private theorem box30336_4_gram3_run : box30336_4_gram2_left.bind (run row30336Orientation.signs 1 0xb374) = box30336_4_gram3_run0 :=
  box30336_4_gram3_run0_eq

def box30336_4_gram3 : Tree 12 := .close 1 0xb374
private theorem box30336_4_gram3_checked : box30336_4_gram3.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box30336_4_gram3_run (by decide +kernel)

private def box30336_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram2_right.bind (run row30336Orientation.signs 32 0xa3b7a1b731b732a6b1a571a4ba94a694a97474b1ba91a3b7a1b7b1a591b471b491a471a4ba94a97474b1ba91b971b471b1a591b471b491a471a4ba947694a97474b1ba91b971b471a1b7b1a591a471a4ba94a97474b1ba91b971b1a591b471b491a471a4ba94a974a17474b1ba91b97191a471a4a974a17474b1b471b1a591b471b471a4ba94a97474b1ba91b971b471b1a591b491a471a4ba94a974a17474b1ba91b971b47171b491a471a4a974a17474b1b47171a474b171a4a1b771a4))).map Grid.toRows)
private def box30336_4_gram4_run0 : Option (Grid 12) := box30336_4_gram4_run0Rows.map Grid.ofRows
private theorem box30336_4_gram4_run0_eq : (box30336_4_gram2_right.bind (run row30336Orientation.signs 32 0xa3b7a1b731b732a6b1a571a4ba94a694a97474b1ba91a3b7a1b7b1a591b471b491a471a4ba94a97474b1ba91b971b471b1a591b471b491a471a4ba947694a97474b1ba91b971b471a1b7b1a591a471a4ba94a97474b1ba91b971b1a591b471b491a471a4ba94a974a17474b1ba91b97191a471a4a974a17474b1b471b1a591b471b471a4ba94a97474b1ba91b971b471b1a591b491a471a4ba94a974a17474b1ba91b971b47171b491a471a4a974a17474b1b47171a474b171a4a1b771a4)) = box30336_4_gram4_run0 := by decide +kernel

private def box30336_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram4_run0.bind (run row30336Orientation.signs 32 0xa3b7a1b731b732a6b1a571a4ba94a694a97474b1ba91a3b7a1b7b1a591b471b491a471a4ba94a97474b1ba91b971b471b1a591b471b491a471a4ba947694a97474b1ba91b971b471a1b7b1a591a471a4ba94a97474b1ba91b971b1a591b471b491a471a4ba94a974a17474b1ba91b97191a471a4a974a17474b1b471b1a5))).map Grid.toRows)
private def box30336_4_gram4_run32 : Option (Grid 12) := box30336_4_gram4_run32Rows.map Grid.ofRows
private theorem box30336_4_gram4_run32_eq : (box30336_4_gram4_run0.bind (run row30336Orientation.signs 32 0xa3b7a1b731b732a6b1a571a4ba94a694a97474b1ba91a3b7a1b7b1a591b471b491a471a4ba94a97474b1ba91b971b471b1a591b471b491a471a4ba947694a97474b1ba91b971b471a1b7b1a591a471a4ba94a97474b1ba91b971b1a591b471b491a471a4ba94a974a17474b1ba91b97191a471a4a974a17474b1b471b1a5)) = box30336_4_gram4_run32 := by decide +kernel

private def box30336_4_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram4_run32.bind (run row30336Orientation.signs 31 0xa3b7a1b731b732a6b1a571a4ba94a694a97474b1ba91a3b7a1b7b1a591b471b491a471a4ba94a97474b1ba91b971b471b1a591b471b491a471a4ba947694))).map Grid.toRows)
private def box30336_4_gram4_run64 : Option (Grid 12) := box30336_4_gram4_run64Rows.map Grid.ofRows
private theorem box30336_4_gram4_run64_eq : (box30336_4_gram4_run32.bind (run row30336Orientation.signs 31 0xa3b7a1b731b732a6b1a571a4ba94a694a97474b1ba91a3b7a1b7b1a591b471b491a471a4ba94a97474b1ba91b971b471b1a591b471b491a471a4ba947694)) = box30336_4_gram4_run64 := by decide +kernel

private theorem box30336_4_gram4_run : box30336_4_gram2_right.bind (run row30336Orientation.signs 95 0xa3b7a1b731b732a6b1a571a4ba94a694a97474b1ba91a3b7a1b7b1a591b471b491a471a4ba94a97474b1ba91b971b471b1a591b471b491a471a4ba947694a97474b1ba91b971b471a1b7b1a591a471a4ba94a97474b1ba91b971b1a591b471b491a471a4ba94a974a17474b1ba91b97191a471a4a974a17474b1b471b1a591b471b471a4ba94a97474b1ba91b971b471b1a591b491a471a4ba94a974a17474b1ba91b971b47171b491a471a4a974a17474b1b47171a474b171a4a1b771a4) = box30336_4_gram4_run64 :=
  run_from_eq row30336Orientation.signs 32 63 0xa3b7a1b731b732a6b1a571a4ba94a694a97474b1ba91a3b7a1b7b1a591b471b491a471a4ba94a97474b1ba91b971b471b1a591b471b491a471a4ba947694a97474b1ba91b971b471a1b7b1a591a471a4ba94a97474b1ba91b971b1a591b471b491a471a4ba94a974a17474b1ba91b97191a471a4a974a17474b1b471b1a591b471b471a4ba94a97474b1ba91b971b471b1a591b491a471a4ba94a974a17474b1ba91b971b47171b491a471a4a974a17474b1b47171a474b171a4a1b771a4 box30336_4_gram4_run0_eq (run_from_eq row30336Orientation.signs 32 31 0xa3b7a1b731b732a6b1a571a4ba94a694a97474b1ba91a3b7a1b7b1a591b471b491a471a4ba94a97474b1ba91b971b471b1a591b471b491a471a4ba947694a97474b1ba91b971b471a1b7b1a591a471a4ba94a97474b1ba91b971b1a591b471b491a471a4ba94a974a17474b1ba91b97191a471a4a974a17474b1b471b1a5 box30336_4_gram4_run32_eq (box30336_4_gram4_run64_eq))

private def box30336_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram4_run64 0 0 7 8 (49843969530003) false).map Grid.toRows)
private def box30336_4_gram4_left : Option (Grid 12) := box30336_4_gram4_leftRows.map Grid.ofRows
private theorem box30336_4_gram4_left_eq : splitChild? row30336Orientation.signs box30336_4_gram4_run64 0 0 7 8 (49843969530003) false = box30336_4_gram4_left := by decide +kernel

private def box30336_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram4_run64 0 0 7 8 (49843969530003) true).map Grid.toRows)
private def box30336_4_gram4_right : Option (Grid 12) := box30336_4_gram4_rightRows.map Grid.ofRows
private theorem box30336_4_gram4_right_eq : splitChild? row30336Orientation.signs box30336_4_gram4_run64 0 0 7 8 (49843969530003) true = box30336_4_gram4_right := by decide +kernel

private def box30336_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram4_left.bind (run row30336Orientation.signs 1 0xb873))).map Grid.toRows)
private def box30336_4_gram5_run0 : Option (Grid 12) := box30336_4_gram5_run0Rows.map Grid.ofRows
private theorem box30336_4_gram5_run0_eq : (box30336_4_gram4_left.bind (run row30336Orientation.signs 1 0xb873)) = box30336_4_gram5_run0 := by decide +kernel

private theorem box30336_4_gram5_run : box30336_4_gram4_left.bind (run row30336Orientation.signs 1 0xb873) = box30336_4_gram5_run0 :=
  box30336_4_gram5_run0_eq

def box30336_4_gram5 : Tree 12 := .close 1 0xb873
private theorem box30336_4_gram5_checked : box30336_4_gram5.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box30336_4_gram5_run (by decide +kernel)

private def box30336_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram4_right.bind (run row30336Orientation.signs 32 0x71627691729172512130612092a872a898a782a632a6a6946184a632603232a02130a3b781b7a687648732a6ba94a694a974817474b1ba91b971b471a05150212130))).map Grid.toRows)
private def box30336_4_gram6_run0 : Option (Grid 12) := box30336_4_gram6_run0Rows.map Grid.ofRows
private theorem box30336_4_gram6_run0_eq : (box30336_4_gram4_right.bind (run row30336Orientation.signs 32 0x71627691729172512130612092a872a898a782a632a6a6946184a632603232a02130a3b781b7a687648732a6ba94a694a974817474b1ba91b971b471a05150212130)) = box30336_4_gram6_run0 := by decide +kernel

private def box30336_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram6_run0.bind (run row30336Orientation.signs 1 0x7162))).map Grid.toRows)
private def box30336_4_gram6_run32 : Option (Grid 12) := box30336_4_gram6_run32Rows.map Grid.ofRows
private theorem box30336_4_gram6_run32_eq : (box30336_4_gram6_run0.bind (run row30336Orientation.signs 1 0x7162)) = box30336_4_gram6_run32 := by decide +kernel

private theorem box30336_4_gram6_run : box30336_4_gram4_right.bind (run row30336Orientation.signs 33 0x71627691729172512130612092a872a898a782a632a6a6946184a632603232a02130a3b781b7a687648732a6ba94a694a974817474b1ba91b971b471a05150212130) = box30336_4_gram6_run32 :=
  run_from_eq row30336Orientation.signs 32 1 0x71627691729172512130612092a872a898a782a632a6a6946184a632603232a02130a3b781b7a687648732a6ba94a694a974817474b1ba91b971b471a05150212130 box30336_4_gram6_run0_eq (box30336_4_gram6_run32_eq)

def box30336_4_gram6 : Tree 12 := .close 33 0x71627691729172512130612092a872a898a782a632a6a6946184a632603232a02130a3b781b7a687648732a6ba94a694a974817474b1ba91b971b471a05150212130
private theorem box30336_4_gram6_checked : box30336_4_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box30336_4_gram6_run (by decide +kernel)

def box30336_4_gram4 : Tree 12 := .split 95 0xa3b7a1b731b732a6b1a571a4ba94a694a97474b1ba91a3b7a1b7b1a591b471b491a471a4ba94a97474b1ba91b971b471b1a591b471b491a471a4ba947694a97474b1ba91b971b471a1b7b1a591a471a4ba94a97474b1ba91b971b1a591b471b491a471a4ba94a974a17474b1ba91b97191a471a4a974a17474b1b471b1a591b471b471a4ba94a97474b1ba91b971b471b1a591b491a471a4ba94a974a17474b1ba91b971b47171b491a471a4a974a17474b1b47171a474b171a4a1b771a4 7 8 (49843969530003) box30336_4_gram5 box30336_4_gram6
private theorem box30336_4_gram4_checked : box30336_4_gram4.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box30336_4_gram4_run box30336_4_gram4_left_eq box30336_4_gram4_right_eq box30336_4_gram5_checked box30336_4_gram6_checked

def box30336_4_gram2 : Tree 12 := .split 4 0xa1b4ba83a687b387 4 7 (-158702531986861) box30336_4_gram3 box30336_4_gram4
private theorem box30336_4_gram2_checked : box30336_4_gram2.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30336_4_gram2_run box30336_4_gram2_left_eq box30336_4_gram2_right_eq box30336_4_gram3_checked box30336_4_gram4_checked

private def box30336_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram1_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_4_gram7_run0 : Option (Grid 12) := box30336_4_gram7_run0Rows.map Grid.ofRows
private theorem box30336_4_gram7_run0_eq : (box30336_4_gram1_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_4_gram7_run0 := by decide +kernel

private theorem box30336_4_gram7_run : box30336_4_gram1_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_4_gram7_run0 :=
  box30336_4_gram7_run0_eq

private def box30336_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram7_run0 0 0 4 7 (-147517375200025) false).map Grid.toRows)
private def box30336_4_gram7_left : Option (Grid 12) := box30336_4_gram7_leftRows.map Grid.ofRows
private theorem box30336_4_gram7_left_eq : splitChild? row30336Orientation.signs box30336_4_gram7_run0 0 0 4 7 (-147517375200025) false = box30336_4_gram7_left := by decide +kernel

private def box30336_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram7_run0 0 0 4 7 (-147517375200025) true).map Grid.toRows)
private def box30336_4_gram7_right : Option (Grid 12) := box30336_4_gram7_rightRows.map Grid.ofRows
private theorem box30336_4_gram7_right_eq : splitChild? row30336Orientation.signs box30336_4_gram7_run0 0 0 4 7 (-147517375200025) true = box30336_4_gram7_right := by decide +kernel

private def box30336_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram7_left.bind (run row30336Orientation.signs 1 0x8074))).map Grid.toRows)
private def box30336_4_gram8_run0 : Option (Grid 12) := box30336_4_gram8_run0Rows.map Grid.ofRows
private theorem box30336_4_gram8_run0_eq : (box30336_4_gram7_left.bind (run row30336Orientation.signs 1 0x8074)) = box30336_4_gram8_run0 := by decide +kernel

private theorem box30336_4_gram8_run : box30336_4_gram7_left.bind (run row30336Orientation.signs 1 0x8074) = box30336_4_gram8_run0 :=
  box30336_4_gram8_run0_eq

def box30336_4_gram8 : Tree 12 := .close 1 0x8074
private theorem box30336_4_gram8_checked : box30336_4_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box30336_4_gram8_run (by decide +kernel)

private def box30336_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram7_right.bind (run row30336Orientation.signs 32 0x2196927691b492a46184a97474a281a2617242b142a1b2917291b4717251213031b772964296b1a591a471a46184a174ba9192a8a19782a632a671a4ba94a6947694a194a9749874))).map Grid.toRows)
private def box30336_4_gram9_run0 : Option (Grid 12) := box30336_4_gram9_run0Rows.map Grid.ofRows
private theorem box30336_4_gram9_run0_eq : (box30336_4_gram7_right.bind (run row30336Orientation.signs 32 0x2196927691b492a46184a97474a281a2617242b142a1b2917291b4717251213031b772964296b1a591a471a46184a174ba9192a8a19782a632a671a4ba94a6947694a194a9749874)) = box30336_4_gram9_run0 := by decide +kernel

private def box30336_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram9_run0.bind (run row30336Orientation.signs 4 0x2196927691b492a4))).map Grid.toRows)
private def box30336_4_gram9_run32 : Option (Grid 12) := box30336_4_gram9_run32Rows.map Grid.ofRows
private theorem box30336_4_gram9_run32_eq : (box30336_4_gram9_run0.bind (run row30336Orientation.signs 4 0x2196927691b492a4)) = box30336_4_gram9_run32 := by decide +kernel

private theorem box30336_4_gram9_run : box30336_4_gram7_right.bind (run row30336Orientation.signs 36 0x2196927691b492a46184a97474a281a2617242b142a1b2917291b4717251213031b772964296b1a591a471a46184a174ba9192a8a19782a632a671a4ba94a6947694a194a9749874) = box30336_4_gram9_run32 :=
  run_from_eq row30336Orientation.signs 32 4 0x2196927691b492a46184a97474a281a2617242b142a1b2917291b4717251213031b772964296b1a591a471a46184a174ba9192a8a19782a632a671a4ba94a6947694a194a9749874 box30336_4_gram9_run0_eq (box30336_4_gram9_run32_eq)

def box30336_4_gram9 : Tree 12 := .close 36 0x2196927691b492a46184a97474a281a2617242b142a1b2917291b4717251213031b772964296b1a591a471a46184a174ba9192a8a19782a632a671a4ba94a6947694a194a9749874
private theorem box30336_4_gram9_checked : box30336_4_gram9.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box30336_4_gram9_run (by decide +kernel)

def box30336_4_gram7 : Tree 12 := .split 1 0x6487 4 7 (-147517375200025) box30336_4_gram8 box30336_4_gram9
private theorem box30336_4_gram7_checked : box30336_4_gram7.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30336_4_gram7_run box30336_4_gram7_left_eq box30336_4_gram7_right_eq box30336_4_gram8_checked box30336_4_gram9_checked

def box30336_4_gram1 : Tree 12 := .split 4 0x648775b471b4b374 7 8 (81782999132096) box30336_4_gram2 box30336_4_gram7
private theorem box30336_4_gram1_checked : box30336_4_gram1.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30336_4_gram1_run box30336_4_gram1_left_eq box30336_4_gram1_right_eq box30336_4_gram2_checked box30336_4_gram7_checked

private def box30336_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram0_right.bind (run row30336Orientation.signs 1 0x7194))).map Grid.toRows)
private def box30336_4_gram10_run0 : Option (Grid 12) := box30336_4_gram10_run0Rows.map Grid.ofRows
private theorem box30336_4_gram10_run0_eq : (box30336_4_gram0_right.bind (run row30336Orientation.signs 1 0x7194)) = box30336_4_gram10_run0 := by decide +kernel

private theorem box30336_4_gram10_run : box30336_4_gram0_right.bind (run row30336Orientation.signs 1 0x7194) = box30336_4_gram10_run0 :=
  box30336_4_gram10_run0_eq

private def box30336_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram10_run0 0 0 7 8 (111770001300543) false).map Grid.toRows)
private def box30336_4_gram10_left : Option (Grid 12) := box30336_4_gram10_leftRows.map Grid.ofRows
private theorem box30336_4_gram10_left_eq : splitChild? row30336Orientation.signs box30336_4_gram10_run0 0 0 7 8 (111770001300543) false = box30336_4_gram10_left := by decide +kernel

private def box30336_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram10_run0 0 0 7 8 (111770001300543) true).map Grid.toRows)
private def box30336_4_gram10_right : Option (Grid 12) := box30336_4_gram10_rightRows.map Grid.ofRows
private theorem box30336_4_gram10_right_eq : splitChild? row30336Orientation.signs box30336_4_gram10_run0 0 0 7 8 (111770001300543) true = box30336_4_gram10_right := by decide +kernel

private def box30336_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram10_left.bind (run row30336Orientation.signs 1 0xb387))).map Grid.toRows)
private def box30336_4_gram11_run0 : Option (Grid 12) := box30336_4_gram11_run0Rows.map Grid.ofRows
private theorem box30336_4_gram11_run0_eq : (box30336_4_gram10_left.bind (run row30336Orientation.signs 1 0xb387)) = box30336_4_gram11_run0 := by decide +kernel

private theorem box30336_4_gram11_run : box30336_4_gram10_left.bind (run row30336Orientation.signs 1 0xb387) = box30336_4_gram11_run0 :=
  box30336_4_gram11_run0_eq

private def box30336_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram11_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box30336_4_gram11_left : Option (Grid 12) := box30336_4_gram11_leftRows.map Grid.ofRows
private theorem box30336_4_gram11_left_eq : splitChild? row30336Orientation.signs box30336_4_gram11_run0 0 0 4 7 (-64837470614227) false = box30336_4_gram11_left := by decide +kernel

private def box30336_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram11_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box30336_4_gram11_right : Option (Grid 12) := box30336_4_gram11_rightRows.map Grid.ofRows
private theorem box30336_4_gram11_right_eq : splitChild? row30336Orientation.signs box30336_4_gram11_run0 0 0 4 7 (-64837470614227) true = box30336_4_gram11_right := by decide +kernel

private def box30336_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram11_left.bind (run row30336Orientation.signs 3 0xa19771b4a974))).map Grid.toRows)
private def box30336_4_gram12_run0 : Option (Grid 12) := box30336_4_gram12_run0Rows.map Grid.ofRows
private theorem box30336_4_gram12_run0_eq : (box30336_4_gram11_left.bind (run row30336Orientation.signs 3 0xa19771b4a974)) = box30336_4_gram12_run0 := by decide +kernel

private theorem box30336_4_gram12_run : box30336_4_gram11_left.bind (run row30336Orientation.signs 3 0xa19771b4a974) = box30336_4_gram12_run0 :=
  box30336_4_gram12_run0_eq

private def box30336_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram12_run0 0 0 7 8 (64837470614226) false).map Grid.toRows)
private def box30336_4_gram12_left : Option (Grid 12) := box30336_4_gram12_leftRows.map Grid.ofRows
private theorem box30336_4_gram12_left_eq : splitChild? row30336Orientation.signs box30336_4_gram12_run0 0 0 7 8 (64837470614226) false = box30336_4_gram12_left := by decide +kernel

private def box30336_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram12_run0 0 0 7 8 (64837470614226) true).map Grid.toRows)
private def box30336_4_gram12_right : Option (Grid 12) := box30336_4_gram12_rightRows.map Grid.ofRows
private theorem box30336_4_gram12_right_eq : splitChild? row30336Orientation.signs box30336_4_gram12_run0 0 0 7 8 (64837470614226) true = box30336_4_gram12_right := by decide +kernel

private def box30336_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram12_left.bind (run row30336Orientation.signs 17 0xa3b7a1b7ba87a6876487938787b3b38771a487b3b38787b3b38787b3ba8398a7b387))).map Grid.toRows)
private def box30336_4_gram13_run0 : Option (Grid 12) := box30336_4_gram13_run0Rows.map Grid.ofRows
private theorem box30336_4_gram13_run0_eq : (box30336_4_gram12_left.bind (run row30336Orientation.signs 17 0xa3b7a1b7ba87a6876487938787b3b38771a487b3b38787b3b38787b3ba8398a7b387)) = box30336_4_gram13_run0 := by decide +kernel

private theorem box30336_4_gram13_run : box30336_4_gram12_left.bind (run row30336Orientation.signs 17 0xa3b7a1b7ba87a6876487938787b3b38771a487b3b38787b3b38787b3ba8398a7b387) = box30336_4_gram13_run0 :=
  box30336_4_gram13_run0_eq

private def box30336_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram13_run0 0 0 4 7 (-88303735957386) false).map Grid.toRows)
private def box30336_4_gram13_left : Option (Grid 12) := box30336_4_gram13_leftRows.map Grid.ofRows
private theorem box30336_4_gram13_left_eq : splitChild? row30336Orientation.signs box30336_4_gram13_run0 0 0 4 7 (-88303735957386) false = box30336_4_gram13_left := by decide +kernel

private def box30336_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram13_run0 0 0 4 7 (-88303735957386) true).map Grid.toRows)
private def box30336_4_gram13_right : Option (Grid 12) := box30336_4_gram13_rightRows.map Grid.ofRows
private theorem box30336_4_gram13_right_eq : splitChild? row30336Orientation.signs box30336_4_gram13_run0 0 0 4 7 (-88303735957386) true = box30336_4_gram13_right := by decide +kernel

private def box30336_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram13_left.bind (run row30336Orientation.signs 22 0x3291923193212130312031b932a821a8a1b781b7b9a7938782a69286b1a571b491a471a4a894a694a9749874))).map Grid.toRows)
private def box30336_4_gram14_run0 : Option (Grid 12) := box30336_4_gram14_run0Rows.map Grid.ofRows
private theorem box30336_4_gram14_run0_eq : (box30336_4_gram13_left.bind (run row30336Orientation.signs 22 0x3291923193212130312031b932a821a8a1b781b7b9a7938782a69286b1a571b491a471a4a894a694a9749874)) = box30336_4_gram14_run0 := by decide +kernel

private theorem box30336_4_gram14_run : box30336_4_gram13_left.bind (run row30336Orientation.signs 22 0x3291923193212130312031b932a821a8a1b781b7b9a7938782a69286b1a571b491a471a4a894a694a9749874) = box30336_4_gram14_run0 :=
  box30336_4_gram14_run0_eq

def box30336_4_gram14 : Tree 12 := .close 22 0x3291923193212130312031b932a821a8a1b781b7b9a7938782a69286b1a571b491a471a4a894a694a9749874
private theorem box30336_4_gram14_checked : box30336_4_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box30336_4_gram14_run (by decide +kernel)

private def box30336_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram13_right.bind (run row30336Orientation.signs 16 0x932121303120321031b932a821a8b9a7938782969286b1a5a8949874817492a3))).map Grid.toRows)
private def box30336_4_gram15_run0 : Option (Grid 12) := box30336_4_gram15_run0Rows.map Grid.ofRows
private theorem box30336_4_gram15_run0_eq : (box30336_4_gram13_right.bind (run row30336Orientation.signs 16 0x932121303120321031b932a821a8b9a7938782969286b1a5a8949874817492a3)) = box30336_4_gram15_run0 := by decide +kernel

private theorem box30336_4_gram15_run : box30336_4_gram13_right.bind (run row30336Orientation.signs 16 0x932121303120321031b932a821a8b9a7938782969286b1a5a8949874817492a3) = box30336_4_gram15_run0 :=
  box30336_4_gram15_run0_eq

def box30336_4_gram15 : Tree 12 := .close 16 0x932121303120321031b932a821a8b9a7938782969286b1a5a8949874817492a3
private theorem box30336_4_gram15_checked : box30336_4_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box30336_4_gram15_run (by decide +kernel)

def box30336_4_gram13 : Tree 12 := .split 17 0xa3b7a1b7ba87a6876487938787b3b38771a487b3b38787b3b38787b3ba8398a7b387 4 7 (-88303735957386) box30336_4_gram14 box30336_4_gram15
private theorem box30336_4_gram13_checked : box30336_4_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box30336_4_gram13_run box30336_4_gram13_left_eq box30336_4_gram13_right_eq box30336_4_gram14_checked box30336_4_gram15_checked

private def box30336_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram12_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_4_gram16_run0 : Option (Grid 12) := box30336_4_gram16_run0Rows.map Grid.ofRows
private theorem box30336_4_gram16_run0_eq : (box30336_4_gram12_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_4_gram16_run0 := by decide +kernel

private theorem box30336_4_gram16_run : box30336_4_gram12_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_4_gram16_run0 :=
  box30336_4_gram16_run0_eq

private def box30336_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram16_run0 0 0 4 7 (-88303735957386) false).map Grid.toRows)
private def box30336_4_gram16_left : Option (Grid 12) := box30336_4_gram16_leftRows.map Grid.ofRows
private theorem box30336_4_gram16_left_eq : splitChild? row30336Orientation.signs box30336_4_gram16_run0 0 0 4 7 (-88303735957386) false = box30336_4_gram16_left := by decide +kernel

private def box30336_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram16_run0 0 0 4 7 (-88303735957386) true).map Grid.toRows)
private def box30336_4_gram16_right : Option (Grid 12) := box30336_4_gram16_rightRows.map Grid.ofRows
private theorem box30336_4_gram16_right_eq : splitChild? row30336Orientation.signs box30336_4_gram16_run0 0 0 4 7 (-88303735957386) true = box30336_4_gram16_right := by decide +kernel

private def box30336_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram16_left.bind (run row30336Orientation.signs 32 0x72a6726381a2b6917691612072a882a66174a6326032769132a061206184817460a36032a0515021213031b7b9a732a691a471a4a694ba74a174a197648771b4ba94a974))).map Grid.toRows)
private def box30336_4_gram17_run0 : Option (Grid 12) := box30336_4_gram17_run0Rows.map Grid.ofRows
private theorem box30336_4_gram17_run0_eq : (box30336_4_gram16_left.bind (run row30336Orientation.signs 32 0x72a6726381a2b6917691612072a882a66174a6326032769132a061206184817460a36032a0515021213031b7b9a732a691a471a4a694ba74a174a197648771b4ba94a974)) = box30336_4_gram17_run0 := by decide +kernel

private def box30336_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram17_run0.bind (run row30336Orientation.signs 2 0x72a67263))).map Grid.toRows)
private def box30336_4_gram17_run32 : Option (Grid 12) := box30336_4_gram17_run32Rows.map Grid.ofRows
private theorem box30336_4_gram17_run32_eq : (box30336_4_gram17_run0.bind (run row30336Orientation.signs 2 0x72a67263)) = box30336_4_gram17_run32 := by decide +kernel

private theorem box30336_4_gram17_run : box30336_4_gram16_left.bind (run row30336Orientation.signs 34 0x72a6726381a2b6917691612072a882a66174a6326032769132a061206184817460a36032a0515021213031b7b9a732a691a471a4a694ba74a174a197648771b4ba94a974) = box30336_4_gram17_run32 :=
  run_from_eq row30336Orientation.signs 32 2 0x72a6726381a2b6917691612072a882a66174a6326032769132a061206184817460a36032a0515021213031b7b9a732a691a471a4a694ba74a174a197648771b4ba94a974 box30336_4_gram17_run0_eq (box30336_4_gram17_run32_eq)

private def box30336_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram17_run32 0 0 7 8 (88303735957384) false).map Grid.toRows)
private def box30336_4_gram17_left : Option (Grid 12) := box30336_4_gram17_leftRows.map Grid.ofRows
private theorem box30336_4_gram17_left_eq : splitChild? row30336Orientation.signs box30336_4_gram17_run32 0 0 7 8 (88303735957384) false = box30336_4_gram17_left := by decide +kernel

private def box30336_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram17_run32 0 0 7 8 (88303735957384) true).map Grid.toRows)
private def box30336_4_gram17_right : Option (Grid 12) := box30336_4_gram17_rightRows.map Grid.ofRows
private theorem box30336_4_gram17_right_eq : splitChild? row30336Orientation.signs box30336_4_gram17_run32 0 0 7 8 (88303735957384) true = box30336_4_gram17_right := by decide +kernel

private def box30336_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram17_left.bind (run row30336Orientation.signs 32 0x60736072706276916071723132a06170217071203120721063b872a832a8b6a782a670a62176a076618472837083726381a280a260a26172a632b6917691a051502132a02130612031b782a632a62196b1a5618460a37263a063a6326032927132a072a8a3b781b7b9a7ba87))).map Grid.toRows)
private def box30336_4_gram18_run0 : Option (Grid 12) := box30336_4_gram18_run0Rows.map Grid.ofRows
private theorem box30336_4_gram18_run0_eq : (box30336_4_gram17_left.bind (run row30336Orientation.signs 32 0x60736072706276916071723132a06170217071203120721063b872a832a8b6a782a670a62176a076618472837083726381a280a260a26172a632b6917691a051502132a02130612031b782a632a62196b1a5618460a37263a063a6326032927132a072a8a3b781b7b9a7ba87)) = box30336_4_gram18_run0 := by decide +kernel

private def box30336_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram18_run0.bind (run row30336Orientation.signs 22 0x60736072706276916071723132a06170217071203120721063b872a832a8b6a782a670a62176a07661847283))).map Grid.toRows)
private def box30336_4_gram18_run32 : Option (Grid 12) := box30336_4_gram18_run32Rows.map Grid.ofRows
private theorem box30336_4_gram18_run32_eq : (box30336_4_gram18_run0.bind (run row30336Orientation.signs 22 0x60736072706276916071723132a06170217071203120721063b872a832a8b6a782a670a62176a07661847283)) = box30336_4_gram18_run32 := by decide +kernel

private theorem box30336_4_gram18_run : box30336_4_gram17_left.bind (run row30336Orientation.signs 54 0x60736072706276916071723132a06170217071203120721063b872a832a8b6a782a670a62176a076618472837083726381a280a260a26172a632b6917691a051502132a02130612031b782a632a62196b1a5618460a37263a063a6326032927132a072a8a3b781b7b9a7ba87) = box30336_4_gram18_run32 :=
  run_from_eq row30336Orientation.signs 32 22 0x60736072706276916071723132a06170217071203120721063b872a832a8b6a782a670a62176a076618472837083726381a280a260a26172a632b6917691a051502132a02130612031b782a632a62196b1a5618460a37263a063a6326032927132a072a8a3b781b7b9a7ba87 box30336_4_gram18_run0_eq (box30336_4_gram18_run32_eq)

def box30336_4_gram18 : Tree 12 := .close 54 0x60736072706276916071723132a06170217071203120721063b872a832a8b6a782a670a62176a076618472837083726381a280a260a26172a632b6917691a051502132a02130612031b782a632a62196b1a5618460a37263a063a6326032927132a072a8a3b781b7b9a7ba87
private theorem box30336_4_gram18_checked : box30336_4_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box30336_4_gram18_run (by decide +kernel)

private def box30336_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram17_right.bind (run row30336Orientation.signs 21 0x321032a631a62176a6947283726361a26172a632769132a06130213063b832a8a3b731b7ba876487b387))).map Grid.toRows)
private def box30336_4_gram19_run0 : Option (Grid 12) := box30336_4_gram19_run0Rows.map Grid.ofRows
private theorem box30336_4_gram19_run0_eq : (box30336_4_gram17_right.bind (run row30336Orientation.signs 21 0x321032a631a62176a6947283726361a26172a632769132a06130213063b832a8a3b731b7ba876487b387)) = box30336_4_gram19_run0 := by decide +kernel

private theorem box30336_4_gram19_run : box30336_4_gram17_right.bind (run row30336Orientation.signs 21 0x321032a631a62176a6947283726361a26172a632769132a06130213063b832a8a3b731b7ba876487b387) = box30336_4_gram19_run0 :=
  box30336_4_gram19_run0_eq

def box30336_4_gram19 : Tree 12 := .close 21 0x321032a631a62176a6947283726361a26172a632769132a06130213063b832a8a3b731b7ba876487b387
private theorem box30336_4_gram19_checked : box30336_4_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box30336_4_gram19_run (by decide +kernel)

def box30336_4_gram17 : Tree 12 := .split 34 0x72a6726381a2b6917691612072a882a66174a6326032769132a061206184817460a36032a0515021213031b7b9a732a691a471a4a694ba74a174a197648771b4ba94a974 7 8 (88303735957384) box30336_4_gram18 box30336_4_gram19
private theorem box30336_4_gram17_checked : box30336_4_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box30336_4_gram17_run box30336_4_gram17_left_eq box30336_4_gram17_right_eq box30336_4_gram18_checked box30336_4_gram19_checked

private def box30336_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram16_right.bind (run row30336Orientation.signs 5 0x71a4a19771a4ba94a974))).map Grid.toRows)
private def box30336_4_gram20_run0 : Option (Grid 12) := box30336_4_gram20_run0Rows.map Grid.ofRows
private theorem box30336_4_gram20_run0_eq : (box30336_4_gram16_right.bind (run row30336Orientation.signs 5 0x71a4a19771a4ba94a974)) = box30336_4_gram20_run0 := by decide +kernel

private theorem box30336_4_gram20_run : box30336_4_gram16_right.bind (run row30336Orientation.signs 5 0x71a4a19771a4ba94a974) = box30336_4_gram20_run0 :=
  box30336_4_gram20_run0_eq

private def box30336_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram20_run0 0 0 7 8 (88303735957384) false).map Grid.toRows)
private def box30336_4_gram20_left : Option (Grid 12) := box30336_4_gram20_leftRows.map Grid.ofRows
private theorem box30336_4_gram20_left_eq : splitChild? row30336Orientation.signs box30336_4_gram20_run0 0 0 7 8 (88303735957384) false = box30336_4_gram20_left := by decide +kernel

private def box30336_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram20_run0 0 0 7 8 (88303735957384) true).map Grid.toRows)
private def box30336_4_gram20_right : Option (Grid 12) := box30336_4_gram20_rightRows.map Grid.ofRows
private theorem box30336_4_gram20_right_eq : splitChild? row30336Orientation.signs box30336_4_gram20_run0 0 0 7 8 (88303735957384) true = box30336_4_gram20_right := by decide +kernel

private def box30336_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram20_left.bind (run row30336Orientation.signs 10 0x92a39387b1a571b49874a3b798a7ba87a687b487))).map Grid.toRows)
private def box30336_4_gram21_run0 : Option (Grid 12) := box30336_4_gram21_run0Rows.map Grid.ofRows
private theorem box30336_4_gram21_run0_eq : (box30336_4_gram20_left.bind (run row30336Orientation.signs 10 0x92a39387b1a571b49874a3b798a7ba87a687b487)) = box30336_4_gram21_run0 := by decide +kernel

private theorem box30336_4_gram21_run : box30336_4_gram20_left.bind (run row30336Orientation.signs 10 0x92a39387b1a571b49874a3b798a7ba87a687b487) = box30336_4_gram21_run0 :=
  box30336_4_gram21_run0_eq

private def box30336_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram21_run0 0 0 4 7 (-76570603285807) false).map Grid.toRows)
private def box30336_4_gram21_left : Option (Grid 12) := box30336_4_gram21_leftRows.map Grid.ofRows
private theorem box30336_4_gram21_left_eq : splitChild? row30336Orientation.signs box30336_4_gram21_run0 0 0 4 7 (-76570603285807) false = box30336_4_gram21_left := by decide +kernel

private def box30336_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram21_run0 0 0 4 7 (-76570603285807) true).map Grid.toRows)
private def box30336_4_gram21_right : Option (Grid 12) := box30336_4_gram21_rightRows.map Grid.ofRows
private theorem box30336_4_gram21_right_eq : splitChild? row30336Orientation.signs box30336_4_gram21_run0 0 0 4 7 (-76570603285807) true = box30336_4_gram21_right := by decide +kernel

private def box30336_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram21_left.bind (run row30336Orientation.signs 25 0x932121303120321032a821a88296a17481749271213072a832a831b7938782a68296928671b491a471a4a894a694a9749874))).map Grid.toRows)
private def box30336_4_gram22_run0 : Option (Grid 12) := box30336_4_gram22_run0Rows.map Grid.ofRows
private theorem box30336_4_gram22_run0_eq : (box30336_4_gram21_left.bind (run row30336Orientation.signs 25 0x932121303120321032a821a88296a17481749271213072a832a831b7938782a68296928671b491a471a4a894a694a9749874)) = box30336_4_gram22_run0 := by decide +kernel

private theorem box30336_4_gram22_run : box30336_4_gram21_left.bind (run row30336Orientation.signs 25 0x932121303120321032a821a88296a17481749271213072a832a831b7938782a68296928671b491a471a4a894a694a9749874) = box30336_4_gram22_run0 :=
  box30336_4_gram22_run0_eq

def box30336_4_gram22 : Tree 12 := .close 25 0x932121303120321032a821a88296a17481749271213072a832a831b7938782a68296928671b491a471a4a894a694a9749874
private theorem box30336_4_gram22_checked : box30336_4_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box30336_4_gram22_run (by decide +kernel)

private def box30336_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram21_right.bind (run row30336Orientation.signs 28 0x817381a22130312032a821a8a3b731b78296b1a571b4ba7492a3321032a821a8a3b731b7b4879387829671a4a894ba74a9749874a1748174))).map Grid.toRows)
private def box30336_4_gram23_run0 : Option (Grid 12) := box30336_4_gram23_run0Rows.map Grid.ofRows
private theorem box30336_4_gram23_run0_eq : (box30336_4_gram21_right.bind (run row30336Orientation.signs 28 0x817381a22130312032a821a8a3b731b78296b1a571b4ba7492a3321032a821a8a3b731b7b4879387829671a4a894ba74a9749874a1748174)) = box30336_4_gram23_run0 := by decide +kernel

private theorem box30336_4_gram23_run : box30336_4_gram21_right.bind (run row30336Orientation.signs 28 0x817381a22130312032a821a8a3b731b78296b1a571b4ba7492a3321032a821a8a3b731b7b4879387829671a4a894ba74a9749874a1748174) = box30336_4_gram23_run0 :=
  box30336_4_gram23_run0_eq

def box30336_4_gram23 : Tree 12 := .close 28 0x817381a22130312032a821a8a3b731b78296b1a571b4ba7492a3321032a821a8a3b731b7b4879387829671a4a894ba74a9749874a1748174
private theorem box30336_4_gram23_checked : box30336_4_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box30336_4_gram23_run (by decide +kernel)

def box30336_4_gram21 : Tree 12 := .split 10 0x92a39387b1a571b49874a3b798a7ba87a687b487 4 7 (-76570603285807) box30336_4_gram22 box30336_4_gram23
private theorem box30336_4_gram21_checked : box30336_4_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box30336_4_gram21_run box30336_4_gram21_left_eq box30336_4_gram21_right_eq box30336_4_gram22_checked box30336_4_gram23_checked

private def box30336_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram20_right.bind (run row30336Orientation.signs 7 0xb1a5a694a3b7ba87a6876487b387))).map Grid.toRows)
private def box30336_4_gram24_run0 : Option (Grid 12) := box30336_4_gram24_run0Rows.map Grid.ofRows
private theorem box30336_4_gram24_run0_eq : (box30336_4_gram20_right.bind (run row30336Orientation.signs 7 0xb1a5a694a3b7ba87a6876487b387)) = box30336_4_gram24_run0 := by decide +kernel

private theorem box30336_4_gram24_run : box30336_4_gram20_right.bind (run row30336Orientation.signs 7 0xb1a5a694a3b7ba87a6876487b387) = box30336_4_gram24_run0 :=
  box30336_4_gram24_run0_eq

private def box30336_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram24_run0 0 0 4 7 (-76570603285807) false).map Grid.toRows)
private def box30336_4_gram24_left : Option (Grid 12) := box30336_4_gram24_leftRows.map Grid.ofRows
private theorem box30336_4_gram24_left_eq : splitChild? row30336Orientation.signs box30336_4_gram24_run0 0 0 4 7 (-76570603285807) false = box30336_4_gram24_left := by decide +kernel

private def box30336_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram24_run0 0 0 4 7 (-76570603285807) true).map Grid.toRows)
private def box30336_4_gram24_right : Option (Grid 12) := box30336_4_gram24_rightRows.map Grid.ofRows
private theorem box30336_4_gram24_right_eq : splitChild? row30336Orientation.signs box30336_4_gram24_run0 0 0 4 7 (-76570603285807) true = box30336_4_gram24_right := by decide +kernel

private def box30336_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram24_left.bind (run row30336Orientation.signs 32 0x432132a0a2802130312032a8428782a672a642862176617482a380a37263a063a63260327691a05132a0612072a882a632a691a4a6946184a17460a381a26032a0515021213031b76487438782a632a671b471a4a694a974a174))).map Grid.toRows)
private def box30336_4_gram25_run0 : Option (Grid 12) := box30336_4_gram25_run0Rows.map Grid.ofRows
private theorem box30336_4_gram25_run0_eq : (box30336_4_gram24_left.bind (run row30336Orientation.signs 32 0x432132a0a2802130312032a8428782a672a642862176617482a380a37263a063a63260327691a05132a0612072a882a632a691a4a6946184a17460a381a26032a0515021213031b76487438782a632a671b471a4a694a974a174)) = box30336_4_gram25_run0 := by decide +kernel

private def box30336_4_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram25_run0.bind (run row30336Orientation.signs 13 0x432132a0a2802130312032a8428782a672a642862176617482a3))).map Grid.toRows)
private def box30336_4_gram25_run32 : Option (Grid 12) := box30336_4_gram25_run32Rows.map Grid.ofRows
private theorem box30336_4_gram25_run32_eq : (box30336_4_gram25_run0.bind (run row30336Orientation.signs 13 0x432132a0a2802130312032a8428782a672a642862176617482a3)) = box30336_4_gram25_run32 := by decide +kernel

private theorem box30336_4_gram25_run : box30336_4_gram24_left.bind (run row30336Orientation.signs 45 0x432132a0a2802130312032a8428782a672a642862176617482a380a37263a063a63260327691a05132a0612072a882a632a691a4a6946184a17460a381a26032a0515021213031b76487438782a632a671b471a4a694a974a174) = box30336_4_gram25_run32 :=
  run_from_eq row30336Orientation.signs 32 13 0x432132a0a2802130312032a8428782a672a642862176617482a380a37263a063a63260327691a05132a0612072a882a632a691a4a6946184a17460a381a26032a0515021213031b76487438782a632a671b471a4a694a974a174 box30336_4_gram25_run0_eq (box30336_4_gram25_run32_eq)

def box30336_4_gram25 : Tree 12 := .close 45 0x432132a0a2802130312032a8428782a672a642862176617482a380a37263a063a63260327691a05132a0612072a882a632a691a4a6946184a17460a381a26032a0515021213031b76487438782a632a671b471a4a694a974a174
private theorem box30336_4_gram25_checked : box30336_4_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box30336_4_gram25_run (by decide +kernel)

private def box30336_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram24_right.bind (run row30336Orientation.signs 26 0x82a992a898a682a6928682a3a63232a0632060a8987480a3a0515021213032a8a3b731b798a782a6b1a571a4ba74a974a874a174))).map Grid.toRows)
private def box30336_4_gram26_run0 : Option (Grid 12) := box30336_4_gram26_run0Rows.map Grid.ofRows
private theorem box30336_4_gram26_run0_eq : (box30336_4_gram24_right.bind (run row30336Orientation.signs 26 0x82a992a898a682a6928682a3a63232a0632060a8987480a3a0515021213032a8a3b731b798a782a6b1a571a4ba74a974a874a174)) = box30336_4_gram26_run0 := by decide +kernel

private theorem box30336_4_gram26_run : box30336_4_gram24_right.bind (run row30336Orientation.signs 26 0x82a992a898a682a6928682a3a63232a0632060a8987480a3a0515021213032a8a3b731b798a782a6b1a571a4ba74a974a874a174) = box30336_4_gram26_run0 :=
  box30336_4_gram26_run0_eq

def box30336_4_gram26 : Tree 12 := .close 26 0x82a992a898a682a6928682a3a63232a0632060a8987480a3a0515021213032a8a3b731b798a782a6b1a571a4ba74a974a874a174
private theorem box30336_4_gram26_checked : box30336_4_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box30336_4_gram26_run (by decide +kernel)

def box30336_4_gram24 : Tree 12 := .split 7 0xb1a5a694a3b7ba87a6876487b387 4 7 (-76570603285807) box30336_4_gram25 box30336_4_gram26
private theorem box30336_4_gram24_checked : box30336_4_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box30336_4_gram24_run box30336_4_gram24_left_eq box30336_4_gram24_right_eq box30336_4_gram25_checked box30336_4_gram26_checked

def box30336_4_gram20 : Tree 12 := .split 5 0x71a4a19771a4ba94a974 7 8 (88303735957384) box30336_4_gram21 box30336_4_gram24
private theorem box30336_4_gram20_checked : box30336_4_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box30336_4_gram20_run box30336_4_gram20_left_eq box30336_4_gram20_right_eq box30336_4_gram21_checked box30336_4_gram24_checked

def box30336_4_gram16 : Tree 12 := .split 1 0x6487 4 7 (-88303735957386) box30336_4_gram17 box30336_4_gram20
private theorem box30336_4_gram16_checked : box30336_4_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box30336_4_gram16_run box30336_4_gram16_left_eq box30336_4_gram16_right_eq box30336_4_gram17_checked box30336_4_gram20_checked

def box30336_4_gram12 : Tree 12 := .split 3 0xa19771b4a974 7 8 (64837470614226) box30336_4_gram13 box30336_4_gram16
private theorem box30336_4_gram12_checked : box30336_4_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box30336_4_gram12_run box30336_4_gram12_left_eq box30336_4_gram12_right_eq box30336_4_gram13_checked box30336_4_gram16_checked

private def box30336_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram11_right.bind (run row30336Orientation.signs 25 0x9374817474a9a3b771b491a4ba74a974a17474a9a97474a943b771b4a97474a9a19771b4a97474a9a97474a9ba947194a974))).map Grid.toRows)
private def box30336_4_gram27_run0 : Option (Grid 12) := box30336_4_gram27_run0Rows.map Grid.ofRows
private theorem box30336_4_gram27_run0_eq : (box30336_4_gram11_right.bind (run row30336Orientation.signs 25 0x9374817474a9a3b771b491a4ba74a974a17474a9a97474a943b771b4a97474a9a19771b4a97474a9a97474a9ba947194a974)) = box30336_4_gram27_run0 := by decide +kernel

private theorem box30336_4_gram27_run : box30336_4_gram11_right.bind (run row30336Orientation.signs 25 0x9374817474a9a3b771b491a4ba74a974a17474a9a97474a943b771b4a97474a9a19771b4a97474a9a97474a9ba947194a974) = box30336_4_gram27_run0 :=
  box30336_4_gram27_run0_eq

private def box30336_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram27_run0 0 0 7 8 (64837470614226) false).map Grid.toRows)
private def box30336_4_gram27_left : Option (Grid 12) := box30336_4_gram27_leftRows.map Grid.ofRows
private theorem box30336_4_gram27_left_eq : splitChild? row30336Orientation.signs box30336_4_gram27_run0 0 0 7 8 (64837470614226) false = box30336_4_gram27_left := by decide +kernel

private def box30336_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram27_run0 0 0 7 8 (64837470614226) true).map Grid.toRows)
private def box30336_4_gram27_right : Option (Grid 12) := box30336_4_gram27_rightRows.map Grid.ofRows
private theorem box30336_4_gram27_right_eq : splitChild? row30336Orientation.signs box30336_4_gram27_run0 0 0 7 8 (64837470614226) true = box30336_4_gram27_right := by decide +kernel

private def box30336_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram27_left.bind (run row30336Orientation.signs 17 0x21a5a29392632130321031b993a832a821a8b9a78296b1a5a8949874817492a39871))).map Grid.toRows)
private def box30336_4_gram28_run0 : Option (Grid 12) := box30336_4_gram28_run0Rows.map Grid.ofRows
private theorem box30336_4_gram28_run0_eq : (box30336_4_gram27_left.bind (run row30336Orientation.signs 17 0x21a5a29392632130321031b993a832a821a8b9a78296b1a5a8949874817492a39871)) = box30336_4_gram28_run0 := by decide +kernel

private theorem box30336_4_gram28_run : box30336_4_gram27_left.bind (run row30336Orientation.signs 17 0x21a5a29392632130321031b993a832a821a8b9a78296b1a5a8949874817492a39871) = box30336_4_gram28_run0 :=
  box30336_4_gram28_run0_eq

def box30336_4_gram28 : Tree 12 := .close 17 0x21a5a29392632130321031b993a832a821a8b9a78296b1a5a8949874817492a39871
private theorem box30336_4_gram28_checked : box30336_4_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box30336_4_gram28_run (by decide +kernel)

private def box30336_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram27_right.bind (run row30336Orientation.signs 9 0x98a7a694a87492a3937443b76487b387b1a5))).map Grid.toRows)
private def box30336_4_gram29_run0 : Option (Grid 12) := box30336_4_gram29_run0Rows.map Grid.ofRows
private theorem box30336_4_gram29_run0_eq : (box30336_4_gram27_right.bind (run row30336Orientation.signs 9 0x98a7a694a87492a3937443b76487b387b1a5)) = box30336_4_gram29_run0 := by decide +kernel

private theorem box30336_4_gram29_run : box30336_4_gram27_right.bind (run row30336Orientation.signs 9 0x98a7a694a87492a3937443b76487b387b1a5) = box30336_4_gram29_run0 :=
  box30336_4_gram29_run0_eq

private def box30336_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram29_run0 0 0 7 8 (88303735957384) false).map Grid.toRows)
private def box30336_4_gram29_left : Option (Grid 12) := box30336_4_gram29_leftRows.map Grid.ofRows
private theorem box30336_4_gram29_left_eq : splitChild? row30336Orientation.signs box30336_4_gram29_run0 0 0 7 8 (88303735957384) false = box30336_4_gram29_left := by decide +kernel

private def box30336_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram29_run0 0 0 7 8 (88303735957384) true).map Grid.toRows)
private def box30336_4_gram29_right : Option (Grid 12) := box30336_4_gram29_rightRows.map Grid.ofRows
private theorem box30336_4_gram29_right_eq : splitChild? row30336Orientation.signs box30336_4_gram29_run0 0 0 7 8 (88303735957384) true = box30336_4_gram29_right := by decide +kernel

private def box30336_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram29_left.bind (run row30336Orientation.signs 12 0xa362321031b993a863a821a8a698b9a78296a89498748174))).map Grid.toRows)
private def box30336_4_gram30_run0 : Option (Grid 12) := box30336_4_gram30_run0Rows.map Grid.ofRows
private theorem box30336_4_gram30_run0_eq : (box30336_4_gram29_left.bind (run row30336Orientation.signs 12 0xa362321031b993a863a821a8a698b9a78296a89498748174)) = box30336_4_gram30_run0 := by decide +kernel

private theorem box30336_4_gram30_run : box30336_4_gram29_left.bind (run row30336Orientation.signs 12 0xa362321031b993a863a821a8a698b9a78296a89498748174) = box30336_4_gram30_run0 :=
  box30336_4_gram30_run0_eq

def box30336_4_gram30 : Tree 12 := .close 12 0xa362321031b993a863a821a8a698b9a78296a89498748174
private theorem box30336_4_gram30_checked : box30336_4_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box30336_4_gram30_run (by decide +kernel)

private def box30336_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram29_right.bind (run row30336Orientation.signs 15 0x321032a8219831b782a6928671b4a69482a36498a3b7b387a87498748174))).map Grid.toRows)
private def box30336_4_gram31_run0 : Option (Grid 12) := box30336_4_gram31_run0Rows.map Grid.ofRows
private theorem box30336_4_gram31_run0_eq : (box30336_4_gram29_right.bind (run row30336Orientation.signs 15 0x321032a8219831b782a6928671b4a69482a36498a3b7b387a87498748174)) = box30336_4_gram31_run0 := by decide +kernel

private theorem box30336_4_gram31_run : box30336_4_gram29_right.bind (run row30336Orientation.signs 15 0x321032a8219831b782a6928671b4a69482a36498a3b7b387a87498748174) = box30336_4_gram31_run0 :=
  box30336_4_gram31_run0_eq

def box30336_4_gram31 : Tree 12 := .close 15 0x321032a8219831b782a6928671b4a69482a36498a3b7b387a87498748174
private theorem box30336_4_gram31_checked : box30336_4_gram31.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box30336_4_gram31_run (by decide +kernel)

def box30336_4_gram29 : Tree 12 := .split 9 0x98a7a694a87492a3937443b76487b387b1a5 7 8 (88303735957384) box30336_4_gram30 box30336_4_gram31
private theorem box30336_4_gram29_checked : box30336_4_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box30336_4_gram29_run box30336_4_gram29_left_eq box30336_4_gram29_right_eq box30336_4_gram30_checked box30336_4_gram31_checked

def box30336_4_gram27 : Tree 12 := .split 25 0x9374817474a9a3b771b491a4ba74a974a17474a9a97474a943b771b4a97474a9a19771b4a97474a9a97474a9ba947194a974 7 8 (64837470614226) box30336_4_gram28 box30336_4_gram29
private theorem box30336_4_gram27_checked : box30336_4_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box30336_4_gram27_run box30336_4_gram27_left_eq box30336_4_gram27_right_eq box30336_4_gram28_checked box30336_4_gram29_checked

def box30336_4_gram11 : Tree 12 := .split 1 0xb387 4 7 (-64837470614227) box30336_4_gram12 box30336_4_gram27
private theorem box30336_4_gram11_checked : box30336_4_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box30336_4_gram11_run box30336_4_gram11_left_eq box30336_4_gram11_right_eq box30336_4_gram12_checked box30336_4_gram27_checked

private def box30336_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram10_right.bind (run row30336Orientation.signs 1 0x72a8))).map Grid.toRows)
private def box30336_4_gram32_run0 : Option (Grid 12) := box30336_4_gram32_run0Rows.map Grid.ofRows
private theorem box30336_4_gram32_run0_eq : (box30336_4_gram10_right.bind (run row30336Orientation.signs 1 0x72a8)) = box30336_4_gram32_run0 := by decide +kernel

private theorem box30336_4_gram32_run : box30336_4_gram10_right.bind (run row30336Orientation.signs 1 0x72a8) = box30336_4_gram32_run0 :=
  box30336_4_gram32_run0_eq

private def box30336_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram32_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box30336_4_gram32_left : Option (Grid 12) := box30336_4_gram32_leftRows.map Grid.ofRows
private theorem box30336_4_gram32_left_eq : splitChild? row30336Orientation.signs box30336_4_gram32_run0 0 0 4 7 (-64837470614227) false = box30336_4_gram32_left := by decide +kernel

private def box30336_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram32_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box30336_4_gram32_right : Option (Grid 12) := box30336_4_gram32_rightRows.map Grid.ofRows
private theorem box30336_4_gram32_right_eq : splitChild? row30336Orientation.signs box30336_4_gram32_run0 0 0 4 7 (-64837470614227) true = box30336_4_gram32_right := by decide +kernel

private def box30336_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram32_left.bind (run row30336Orientation.signs 7 0xa19771a4a694a197648771b4a974))).map Grid.toRows)
private def box30336_4_gram33_run0 : Option (Grid 12) := box30336_4_gram33_run0Rows.map Grid.ofRows
private theorem box30336_4_gram33_run0_eq : (box30336_4_gram32_left.bind (run row30336Orientation.signs 7 0xa19771a4a694a197648771b4a974)) = box30336_4_gram33_run0 := by decide +kernel

private theorem box30336_4_gram33_run : box30336_4_gram32_left.bind (run row30336Orientation.signs 7 0xa19771a4a694a197648771b4a974) = box30336_4_gram33_run0 :=
  box30336_4_gram33_run0_eq

private def box30336_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram33_run0 0 0 7 8 (139005295178030) false).map Grid.toRows)
private def box30336_4_gram33_left : Option (Grid 12) := box30336_4_gram33_leftRows.map Grid.ofRows
private theorem box30336_4_gram33_left_eq : splitChild? row30336Orientation.signs box30336_4_gram33_run0 0 0 7 8 (139005295178030) false = box30336_4_gram33_left := by decide +kernel

private def box30336_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram33_run0 0 0 7 8 (139005295178030) true).map Grid.toRows)
private def box30336_4_gram33_right : Option (Grid 12) := box30336_4_gram33_rightRows.map Grid.ofRows
private theorem box30336_4_gram33_right_eq : splitChild? row30336Orientation.signs box30336_4_gram33_run0 0 0 7 8 (139005295178030) true = box30336_4_gram33_right := by decide +kernel

private def box30336_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram33_left.bind (run row30336Orientation.signs 5 0x728682a643b8a687b387))).map Grid.toRows)
private def box30336_4_gram34_run0 : Option (Grid 12) := box30336_4_gram34_run0Rows.map Grid.ofRows
private theorem box30336_4_gram34_run0_eq : (box30336_4_gram33_left.bind (run row30336Orientation.signs 5 0x728682a643b8a687b387)) = box30336_4_gram34_run0 := by decide +kernel

private theorem box30336_4_gram34_run : box30336_4_gram33_left.bind (run row30336Orientation.signs 5 0x728682a643b8a687b387) = box30336_4_gram34_run0 :=
  box30336_4_gram34_run0_eq

private def box30336_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram34_run0 0 0 4 7 (-88303735957386) false).map Grid.toRows)
private def box30336_4_gram34_left : Option (Grid 12) := box30336_4_gram34_leftRows.map Grid.ofRows
private theorem box30336_4_gram34_left_eq : splitChild? row30336Orientation.signs box30336_4_gram34_run0 0 0 4 7 (-88303735957386) false = box30336_4_gram34_left := by decide +kernel

private def box30336_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram34_run0 0 0 4 7 (-88303735957386) true).map Grid.toRows)
private def box30336_4_gram34_right : Option (Grid 12) := box30336_4_gram34_rightRows.map Grid.ofRows
private theorem box30336_4_gram34_right_eq : splitChild? row30336Orientation.signs box30336_4_gram34_run0 0 0 4 7 (-88303735957386) true = box30336_4_gram34_right := by decide +kernel

private def box30336_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram34_left.bind (run row30336Orientation.signs 23 0x432121303120321032a843b731b7428782a672a642969286a876a376217671b471a4a69476846184a97498748174))).map Grid.toRows)
private def box30336_4_gram35_run0 : Option (Grid 12) := box30336_4_gram35_run0Rows.map Grid.ofRows
private theorem box30336_4_gram35_run0_eq : (box30336_4_gram34_left.bind (run row30336Orientation.signs 23 0x432121303120321032a843b731b7428782a672a642969286a876a376217671b471a4a69476846184a97498748174)) = box30336_4_gram35_run0 := by decide +kernel

private theorem box30336_4_gram35_run : box30336_4_gram34_left.bind (run row30336Orientation.signs 23 0x432121303120321032a843b731b7428782a672a642969286a876a376217671b471a4a69476846184a97498748174) = box30336_4_gram35_run0 :=
  box30336_4_gram35_run0_eq

def box30336_4_gram35 : Tree 12 := .close 23 0x432121303120321032a843b731b7428782a672a642969286a876a376217671b471a4a69476846184a97498748174
private theorem box30336_4_gram35_checked : box30336_4_gram35.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box30336_4_gram35_run (by decide +kernel)

private def box30336_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram34_right.bind (run row30336Orientation.signs 15 0x618481a2213032a8a3b731b7429671a4ba7492a8a19771a4ba94a9749874))).map Grid.toRows)
private def box30336_4_gram36_run0 : Option (Grid 12) := box30336_4_gram36_run0Rows.map Grid.ofRows
private theorem box30336_4_gram36_run0_eq : (box30336_4_gram34_right.bind (run row30336Orientation.signs 15 0x618481a2213032a8a3b731b7429671a4ba7492a8a19771a4ba94a9749874)) = box30336_4_gram36_run0 := by decide +kernel

private theorem box30336_4_gram36_run : box30336_4_gram34_right.bind (run row30336Orientation.signs 15 0x618481a2213032a8a3b731b7429671a4ba7492a8a19771a4ba94a9749874) = box30336_4_gram36_run0 :=
  box30336_4_gram36_run0_eq

private def box30336_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram36_run0 0 0 7 8 (125387648239286) false).map Grid.toRows)
private def box30336_4_gram36_left : Option (Grid 12) := box30336_4_gram36_leftRows.map Grid.ofRows
private theorem box30336_4_gram36_left_eq : splitChild? row30336Orientation.signs box30336_4_gram36_run0 0 0 7 8 (125387648239286) false = box30336_4_gram36_left := by decide +kernel

private def box30336_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram36_run0 0 0 7 8 (125387648239286) true).map Grid.toRows)
private def box30336_4_gram36_right : Option (Grid 12) := box30336_4_gram36_rightRows.map Grid.ofRows
private theorem box30336_4_gram36_right_eq : splitChild? row30336Orientation.signs box30336_4_gram36_run0 0 0 7 8 (125387648239286) true = box30336_4_gram36_right := by decide +kernel

private def box30336_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram36_left.bind (run row30336Orientation.signs 21 0x432121303120321031b72196b1a5617442a3a1636172213043b876a872a832a8a3b743b731b7ba87b387))).map Grid.toRows)
private def box30336_4_gram37_run0 : Option (Grid 12) := box30336_4_gram37_run0Rows.map Grid.ofRows
private theorem box30336_4_gram37_run0_eq : (box30336_4_gram36_left.bind (run row30336Orientation.signs 21 0x432121303120321031b72196b1a5617442a3a1636172213043b876a872a832a8a3b743b731b7ba87b387)) = box30336_4_gram37_run0 := by decide +kernel

private theorem box30336_4_gram37_run : box30336_4_gram36_left.bind (run row30336Orientation.signs 21 0x432121303120321031b72196b1a5617442a3a1636172213043b876a872a832a8a3b743b731b7ba87b387) = box30336_4_gram37_run0 :=
  box30336_4_gram37_run0_eq

def box30336_4_gram37 : Tree 12 := .close 21 0x432121303120321031b72196b1a5617442a3a1636172213043b876a872a832a8a3b743b731b7ba87b387
private theorem box30336_4_gram37_checked : box30336_4_gram37.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box30336_4_gram37_run (by decide +kernel)

private def box30336_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram36_right.bind (run row30336Orientation.signs 18 0x71527142427172612130312075a872a832a8a3b731b7ba87b38772a67286a87621767684))).map Grid.toRows)
private def box30336_4_gram38_run0 : Option (Grid 12) := box30336_4_gram38_run0Rows.map Grid.ofRows
private theorem box30336_4_gram38_run0_eq : (box30336_4_gram36_right.bind (run row30336Orientation.signs 18 0x71527142427172612130312075a872a832a8a3b731b7ba87b38772a67286a87621767684)) = box30336_4_gram38_run0 := by decide +kernel

private theorem box30336_4_gram38_run : box30336_4_gram36_right.bind (run row30336Orientation.signs 18 0x71527142427172612130312075a872a832a8a3b731b7ba87b38772a67286a87621767684) = box30336_4_gram38_run0 :=
  box30336_4_gram38_run0_eq

def box30336_4_gram38 : Tree 12 := .close 18 0x71527142427172612130312075a872a832a8a3b731b7ba87b38772a67286a87621767684
private theorem box30336_4_gram38_checked : box30336_4_gram38.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box30336_4_gram38_run (by decide +kernel)

def box30336_4_gram36 : Tree 12 := .split 15 0x618481a2213032a8a3b731b7429671a4ba7492a8a19771a4ba94a9749874 7 8 (125387648239286) box30336_4_gram37 box30336_4_gram38
private theorem box30336_4_gram36_checked : box30336_4_gram36.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box30336_4_gram36_run box30336_4_gram36_left_eq box30336_4_gram36_right_eq box30336_4_gram37_checked box30336_4_gram38_checked

def box30336_4_gram34 : Tree 12 := .split 5 0x728682a643b8a687b387 4 7 (-88303735957386) box30336_4_gram35 box30336_4_gram36
private theorem box30336_4_gram34_checked : box30336_4_gram34.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box30336_4_gram34_run box30336_4_gram34_left_eq box30336_4_gram34_right_eq box30336_4_gram35_checked box30336_4_gram36_checked

private def box30336_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram33_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_4_gram39_run0 : Option (Grid 12) := box30336_4_gram39_run0Rows.map Grid.ofRows
private theorem box30336_4_gram39_run0_eq : (box30336_4_gram33_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_4_gram39_run0 := by decide +kernel

private theorem box30336_4_gram39_run : box30336_4_gram33_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_4_gram39_run0 :=
  box30336_4_gram39_run0_eq

def box30336_4_gram39 : Tree 12 := .close 1 0x6487
private theorem box30336_4_gram39_checked : box30336_4_gram39.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box30336_4_gram39_run (by decide +kernel)

def box30336_4_gram33 : Tree 12 := .split 7 0xa19771a4a694a197648771b4a974 7 8 (139005295178030) box30336_4_gram34 box30336_4_gram39
private theorem box30336_4_gram33_checked : box30336_4_gram33.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box30336_4_gram33_run box30336_4_gram33_left_eq box30336_4_gram33_right_eq box30336_4_gram34_checked box30336_4_gram39_checked

private def box30336_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram32_right.bind (run row30336Orientation.signs 32 0x74a932a8a3b731b7b38787a682a62176b1a571b4a69476946184a97474a9b3a864987286ba74a9749874a174617474a96184a97474a982a671b4a69476948194a97474a9a97474a964984296a974987474a992a8a687648787a682a6a694a974987474a9a197a687648771b4a97474a9a97474a9ba947194a974))).map Grid.toRows)
private def box30336_4_gram40_run0 : Option (Grid 12) := box30336_4_gram40_run0Rows.map Grid.ofRows
private theorem box30336_4_gram40_run0_eq : (box30336_4_gram32_right.bind (run row30336Orientation.signs 32 0x74a932a8a3b731b7b38787a682a62176b1a571b4a69476946184a97474a9b3a864987286ba74a9749874a174617474a96184a97474a982a671b4a69476948194a97474a9a97474a964984296a974987474a992a8a687648787a682a6a694a974987474a9a197a687648771b4a97474a9a97474a9ba947194a974)) = box30336_4_gram40_run0 := by decide +kernel

private def box30336_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram40_run0.bind (run row30336Orientation.signs 29 0x74a932a8a3b731b7b38787a682a62176b1a571b4a69476946184a97474a9b3a864987286ba74a9749874a174617474a96184a97474a982a671b4))).map Grid.toRows)
private def box30336_4_gram40_run32 : Option (Grid 12) := box30336_4_gram40_run32Rows.map Grid.ofRows
private theorem box30336_4_gram40_run32_eq : (box30336_4_gram40_run0.bind (run row30336Orientation.signs 29 0x74a932a8a3b731b7b38787a682a62176b1a571b4a69476946184a97474a9b3a864987286ba74a9749874a174617474a96184a97474a982a671b4)) = box30336_4_gram40_run32 := by decide +kernel

private theorem box30336_4_gram40_run : box30336_4_gram32_right.bind (run row30336Orientation.signs 61 0x74a932a8a3b731b7b38787a682a62176b1a571b4a69476946184a97474a9b3a864987286ba74a9749874a174617474a96184a97474a982a671b4a69476948194a97474a9a97474a964984296a974987474a992a8a687648787a682a6a694a974987474a9a197a687648771b4a97474a9a97474a9ba947194a974) = box30336_4_gram40_run32 :=
  run_from_eq row30336Orientation.signs 32 29 0x74a932a8a3b731b7b38787a682a62176b1a571b4a69476946184a97474a9b3a864987286ba74a9749874a174617474a96184a97474a982a671b4a69476948194a97474a9a97474a964984296a974987474a992a8a687648787a682a6a694a974987474a9a197a687648771b4a97474a9a97474a9ba947194a974 box30336_4_gram40_run0_eq (box30336_4_gram40_run32_eq)

private def box30336_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram40_run32 0 0 7 8 (139582962109111) false).map Grid.toRows)
private def box30336_4_gram40_left : Option (Grid 12) := box30336_4_gram40_leftRows.map Grid.ofRows
private theorem box30336_4_gram40_left_eq : splitChild? row30336Orientation.signs box30336_4_gram40_run32 0 0 7 8 (139582962109111) false = box30336_4_gram40_left := by decide +kernel

private def box30336_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_4_gram40_run32 0 0 7 8 (139582962109111) true).map Grid.toRows)
private def box30336_4_gram40_right : Option (Grid 12) := box30336_4_gram40_rightRows.map Grid.ofRows
private theorem box30336_4_gram40_right_eq : splitChild? row30336Orientation.signs box30336_4_gram40_run32 0 0 7 8 (139582962109111) true = box30336_4_gram40_right := by decide +kernel

private def box30336_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram40_left.bind (run row30336Orientation.signs 22 0x3291927172619341724132414231432121303120321032a8a3b743b731b7b3874276217691a4617442712130))).map Grid.toRows)
private def box30336_4_gram41_run0 : Option (Grid 12) := box30336_4_gram41_run0Rows.map Grid.ofRows
private theorem box30336_4_gram41_run0_eq : (box30336_4_gram40_left.bind (run row30336Orientation.signs 22 0x3291927172619341724132414231432121303120321032a8a3b743b731b7b3874276217691a4617442712130)) = box30336_4_gram41_run0 := by decide +kernel

private theorem box30336_4_gram41_run : box30336_4_gram40_left.bind (run row30336Orientation.signs 22 0x3291927172619341724132414231432121303120321032a8a3b743b731b7b3874276217691a4617442712130) = box30336_4_gram41_run0 :=
  box30336_4_gram41_run0_eq

def box30336_4_gram41 : Tree 12 := .close 22 0x3291927172619341724132414231432121303120321032a8a3b743b731b7b3874276217691a4617442712130
private theorem box30336_4_gram41_checked : box30336_4_gram41.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box30336_4_gram41_run (by decide +kernel)

private def box30336_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_4_gram40_right.bind (run row30336Orientation.signs 1 0x8674))).map Grid.toRows)
private def box30336_4_gram42_run0 : Option (Grid 12) := box30336_4_gram42_run0Rows.map Grid.ofRows
private theorem box30336_4_gram42_run0_eq : (box30336_4_gram40_right.bind (run row30336Orientation.signs 1 0x8674)) = box30336_4_gram42_run0 := by decide +kernel

private theorem box30336_4_gram42_run : box30336_4_gram40_right.bind (run row30336Orientation.signs 1 0x8674) = box30336_4_gram42_run0 :=
  box30336_4_gram42_run0_eq

def box30336_4_gram42 : Tree 12 := .close 1 0x8674
private theorem box30336_4_gram42_checked : box30336_4_gram42.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box30336_4_gram42_run (by decide +kernel)

def box30336_4_gram40 : Tree 12 := .split 61 0x74a932a8a3b731b7b38787a682a62176b1a571b4a69476946184a97474a9b3a864987286ba74a9749874a174617474a96184a97474a982a671b4a69476948194a97474a9a97474a964984296a974987474a992a8a687648787a682a6a694a974987474a9a197a687648771b4a97474a9a97474a9ba947194a974 7 8 (139582962109111) box30336_4_gram41 box30336_4_gram42
private theorem box30336_4_gram40_checked : box30336_4_gram40.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box30336_4_gram40_run box30336_4_gram40_left_eq box30336_4_gram40_right_eq box30336_4_gram41_checked box30336_4_gram42_checked

def box30336_4_gram32 : Tree 12 := .split 1 0x72a8 4 7 (-64837470614227) box30336_4_gram33 box30336_4_gram40
private theorem box30336_4_gram32_checked : box30336_4_gram32.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box30336_4_gram32_run box30336_4_gram32_left_eq box30336_4_gram32_right_eq box30336_4_gram33_checked box30336_4_gram40_checked

def box30336_4_gram10 : Tree 12 := .split 1 0x7194 7 8 (111770001300543) box30336_4_gram11 box30336_4_gram32
private theorem box30336_4_gram10_checked : box30336_4_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_4_gram10_run box30336_4_gram10_left_eq box30336_4_gram10_right_eq box30336_4_gram11_checked box30336_4_gram32_checked

def box30336_4_gram0 : Tree 12 := .split 4 0x3260603282a37263 4 7 (-111770001300544) box30336_4_gram1 box30336_4_gram10
private theorem box30336_4_gram0_checked : box30336_4_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_4_start = true :=
  Tree.checkToFrom_split_eq box30336_4_gram0_run box30336_4_gram0_left_eq box30336_4_gram0_right_eq box30336_4_gram1_checked box30336_4_gram10_checked

def box30336_4 : CoherenceTree 12 := .box box30336_4_gram0

theorem box30336_4_checked : box30336_4.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30336_4_gram0)
    box30336_4_start_eq box30336_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
