module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27789 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27789_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27789Pattern row27789Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27789_7_start : Option (Grid 12) := box27789_7_startRows.map Grid.ofRows
private theorem box27789_7_start_eq : (some (angleStart row27789Pattern row27789Cuts (206373934487043, 206743370393976))) = box27789_7_start := by decide +kernel

private def box27789_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_start.bind (run row27789Orientation.signs 13 0xb29692b6b2962130321092b6b2962130321061b8a395a175b184))).map Grid.toRows)
private def box27789_7_gram0_run0 : Option (Grid 12) := box27789_7_gram0_run0Rows.map Grid.ofRows
private theorem box27789_7_gram0_run0_eq : (box27789_7_start.bind (run row27789Orientation.signs 13 0xb29692b6b2962130321092b6b2962130321061b8a395a175b184)) = box27789_7_gram0_run0 := by decide +kernel

private theorem box27789_7_gram0_run : box27789_7_start.bind (run row27789Orientation.signs 13 0xb29692b6b2962130321092b6b2962130321061b8a395a175b184) = box27789_7_gram0_run0 :=
  box27789_7_gram0_run0_eq

private def box27789_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram0_run0 0 0 1 10 (128729686645062) false).map Grid.toRows)
private def box27789_7_gram0_left : Option (Grid 12) := box27789_7_gram0_leftRows.map Grid.ofRows
private theorem box27789_7_gram0_left_eq : splitChild? row27789Orientation.signs box27789_7_gram0_run0 0 0 1 10 (128729686645062) false = box27789_7_gram0_left := by decide +kernel

private def box27789_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram0_run0 0 0 1 10 (128729686645062) true).map Grid.toRows)
private def box27789_7_gram0_right : Option (Grid 12) := box27789_7_gram0_rightRows.map Grid.ofRows
private theorem box27789_7_gram0_right_eq : splitChild? row27789Orientation.signs box27789_7_gram0_run0 0 0 1 10 (128729686645062) true = box27789_7_gram0_right := by decide +kernel

private def box27789_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram0_left.bind (run row27789Orientation.signs 5 0xa072709497a191a591a4))).map Grid.toRows)
private def box27789_7_gram1_run0 : Option (Grid 12) := box27789_7_gram1_run0Rows.map Grid.ofRows
private theorem box27789_7_gram1_run0_eq : (box27789_7_gram0_left.bind (run row27789Orientation.signs 5 0xa072709497a191a591a4)) = box27789_7_gram1_run0 := by decide +kernel

private theorem box27789_7_gram1_run : box27789_7_gram0_left.bind (run row27789Orientation.signs 5 0xa072709497a191a591a4) = box27789_7_gram1_run0 :=
  box27789_7_gram1_run0_eq

private def box27789_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram1_run0 0 0 1 10 (89722844770605) false).map Grid.toRows)
private def box27789_7_gram1_left : Option (Grid 12) := box27789_7_gram1_leftRows.map Grid.ofRows
private theorem box27789_7_gram1_left_eq : splitChild? row27789Orientation.signs box27789_7_gram1_run0 0 0 1 10 (89722844770605) false = box27789_7_gram1_left := by decide +kernel

private def box27789_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram1_run0 0 0 1 10 (89722844770605) true).map Grid.toRows)
private def box27789_7_gram1_right : Option (Grid 12) := box27789_7_gram1_rightRows.map Grid.ofRows
private theorem box27789_7_gram1_right_eq : splitChild? row27789Orientation.signs box27789_7_gram1_run0 0 0 1 10 (89722844770605) true = box27789_7_gram1_right := by decide +kernel

private def box27789_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram1_left.bind (run row27789Orientation.signs 32 0x8761762121307620321061b921b76187b79661b5b1a591a571a4a1947094a974b75497546083657376536072703287a154a173a180915371ba41984190314031732043b8b3a5b1a591a5a39573954395a19595a491a471a476947094a974975454a1ba41))).map Grid.toRows)
private def box27789_7_gram2_run0 : Option (Grid 12) := box27789_7_gram2_run0Rows.map Grid.ofRows
private theorem box27789_7_gram2_run0_eq : (box27789_7_gram1_left.bind (run row27789Orientation.signs 32 0x8761762121307620321061b921b76187b79661b5b1a591a571a4a1947094a974b75497546083657376536072703287a154a173a180915371ba41984190314031732043b8b3a5b1a591a5a39573954395a19595a491a471a476947094a974975454a1ba41)) = box27789_7_gram2_run0 := by decide +kernel

private def box27789_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram2_run0.bind (run row27789Orientation.signs 18 0x8761762121307620321061b921b76187b79661b5b1a591a571a4a1947094a974b7549754))).map Grid.toRows)
private def box27789_7_gram2_run32 : Option (Grid 12) := box27789_7_gram2_run32Rows.map Grid.ofRows
private theorem box27789_7_gram2_run32_eq : (box27789_7_gram2_run0.bind (run row27789Orientation.signs 18 0x8761762121307620321061b921b76187b79661b5b1a591a571a4a1947094a974b7549754)) = box27789_7_gram2_run32 := by decide +kernel

private theorem box27789_7_gram2_run : box27789_7_gram1_left.bind (run row27789Orientation.signs 50 0x8761762121307620321061b921b76187b79661b5b1a591a571a4a1947094a974b75497546083657376536072703287a154a173a180915371ba41984190314031732043b8b3a5b1a591a5a39573954395a19595a491a471a476947094a974975454a1ba41) = box27789_7_gram2_run32 :=
  run_from_eq row27789Orientation.signs 32 18 0x8761762121307620321061b921b76187b79661b5b1a591a571a4a1947094a974b75497546083657376536072703287a154a173a180915371ba41984190314031732043b8b3a5b1a591a5a39573954395a19595a491a471a476947094a974975454a1ba41 box27789_7_gram2_run0_eq (box27789_7_gram2_run32_eq)

def box27789_7_gram2 : Tree 12 := .close 50 0x8761762121307620321061b921b76187b79661b5b1a591a571a4a1947094a974b75497546083657376536072703287a154a173a180915371ba41984190314031732043b8b3a5b1a591a5a39573954395a19595a491a471a476947094a974975454a1ba41
private theorem box27789_7_gram2_checked : box27789_7_gram2.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box27789_7_gram2_run (by decide +kernel)

private def box27789_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram1_right.bind (run row27789Orientation.signs 4 0x439571a454a1a091))).map Grid.toRows)
private def box27789_7_gram3_run0 : Option (Grid 12) := box27789_7_gram3_run0Rows.map Grid.ofRows
private theorem box27789_7_gram3_run0_eq : (box27789_7_gram1_right.bind (run row27789Orientation.signs 4 0x439571a454a1a091)) = box27789_7_gram3_run0 := by decide +kernel

private theorem box27789_7_gram3_run : box27789_7_gram1_right.bind (run row27789Orientation.signs 4 0x439571a454a1a091) = box27789_7_gram3_run0 :=
  box27789_7_gram3_run0_eq

private def box27789_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram3_run0 0 0 3 10 (-54702565096145) false).map Grid.toRows)
private def box27789_7_gram3_left : Option (Grid 12) := box27789_7_gram3_leftRows.map Grid.ofRows
private theorem box27789_7_gram3_left_eq : splitChild? row27789Orientation.signs box27789_7_gram3_run0 0 0 3 10 (-54702565096145) false = box27789_7_gram3_left := by decide +kernel

private def box27789_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram3_run0 0 0 3 10 (-54702565096145) true).map Grid.toRows)
private def box27789_7_gram3_right : Option (Grid 12) := box27789_7_gram3_rightRows.map Grid.ofRows
private theorem box27789_7_gram3_right_eq : splitChild? row27789Orientation.signs box27789_7_gram3_run0 0 0 3 10 (-54702565096145) true = box27789_7_gram3_right := by decide +kernel

private def box27789_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram3_left.bind (run row27789Orientation.signs 14 0x403143a9739597a4a693a953a65397a153a9a39595a391a3a95353a9))).map Grid.toRows)
private def box27789_7_gram4_run0 : Option (Grid 12) := box27789_7_gram4_run0Rows.map Grid.ofRows
private theorem box27789_7_gram4_run0_eq : (box27789_7_gram3_left.bind (run row27789Orientation.signs 14 0x403143a9739597a4a693a953a65397a153a9a39595a391a3a95353a9)) = box27789_7_gram4_run0 := by decide +kernel

private theorem box27789_7_gram4_run : box27789_7_gram3_left.bind (run row27789Orientation.signs 14 0x403143a9739597a4a693a953a65397a153a9a39595a391a3a95353a9) = box27789_7_gram4_run0 :=
  box27789_7_gram4_run0_eq

private def box27789_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram4_run0 0 0 1 10 (109226265707833) false).map Grid.toRows)
private def box27789_7_gram4_left : Option (Grid 12) := box27789_7_gram4_leftRows.map Grid.ofRows
private theorem box27789_7_gram4_left_eq : splitChild? row27789Orientation.signs box27789_7_gram4_run0 0 0 1 10 (109226265707833) false = box27789_7_gram4_left := by decide +kernel

private def box27789_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram4_run0 0 0 1 10 (109226265707833) true).map Grid.toRows)
private def box27789_7_gram4_right : Option (Grid 12) := box27789_7_gram4_rightRows.map Grid.ofRows
private theorem box27789_7_gram4_right_eq : splitChild? row27789Orientation.signs box27789_7_gram4_run0 0 0 1 10 (109226265707833) true = box27789_7_gram4_right := by decide +kernel

private def box27789_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram4_left.bind (run row27789Orientation.signs 18 0x40868063607270627681403161b991a5439591a471a4709460a397a187a154a143a1a031))).map Grid.toRows)
private def box27789_7_gram5_run0 : Option (Grid 12) := box27789_7_gram5_run0Rows.map Grid.ofRows
private theorem box27789_7_gram5_run0_eq : (box27789_7_gram4_left.bind (run row27789Orientation.signs 18 0x40868063607270627681403161b991a5439591a471a4709460a397a187a154a143a1a031)) = box27789_7_gram5_run0 := by decide +kernel

private theorem box27789_7_gram5_run : box27789_7_gram4_left.bind (run row27789Orientation.signs 18 0x40868063607270627681403161b991a5439591a471a4709460a397a187a154a143a1a031) = box27789_7_gram5_run0 :=
  box27789_7_gram5_run0_eq

def box27789_7_gram5 : Tree 12 := .close 18 0x40868063607270627681403161b991a5439591a471a4709460a397a187a154a143a1a031
private theorem box27789_7_gram5_checked : box27789_7_gram5.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27789_7_gram5_run (by decide +kernel)

private def box27789_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram4_right.bind (run row27789Orientation.signs 32 0x7631618081606140762060a973956194709464b3a683a08380639753607297a173a1a091768190317031403163b961b9b3a9b3a8b1a57395439571a487a391a380a397a154a173a143a1ba81a031))).map Grid.toRows)
private def box27789_7_gram6_run0 : Option (Grid 12) := box27789_7_gram6_run0Rows.map Grid.ofRows
private theorem box27789_7_gram6_run0_eq : (box27789_7_gram4_right.bind (run row27789Orientation.signs 32 0x7631618081606140762060a973956194709464b3a683a08380639753607297a173a1a091768190317031403163b961b9b3a9b3a8b1a57395439571a487a391a380a397a154a173a143a1ba81a031)) = box27789_7_gram6_run0 := by decide +kernel

private def box27789_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram6_run0.bind (run row27789Orientation.signs 7 0x7631618081606140762060a97395))).map Grid.toRows)
private def box27789_7_gram6_run32 : Option (Grid 12) := box27789_7_gram6_run32Rows.map Grid.ofRows
private theorem box27789_7_gram6_run32_eq : (box27789_7_gram6_run0.bind (run row27789Orientation.signs 7 0x7631618081606140762060a97395)) = box27789_7_gram6_run32 := by decide +kernel

private theorem box27789_7_gram6_run : box27789_7_gram4_right.bind (run row27789Orientation.signs 39 0x7631618081606140762060a973956194709464b3a683a08380639753607297a173a1a091768190317031403163b961b9b3a9b3a8b1a57395439571a487a391a380a397a154a173a143a1ba81a031) = box27789_7_gram6_run32 :=
  run_from_eq row27789Orientation.signs 32 7 0x7631618081606140762060a973956194709464b3a683a08380639753607297a173a1a091768190317031403163b961b9b3a9b3a8b1a57395439571a487a391a380a397a154a173a143a1ba81a031 box27789_7_gram6_run0_eq (box27789_7_gram6_run32_eq)

def box27789_7_gram6 : Tree 12 := .close 39 0x7631618081606140762060a973956194709464b3a683a08380639753607297a173a1a091768190317031403163b961b9b3a9b3a8b1a57395439571a487a391a380a397a154a173a143a1ba81a031
private theorem box27789_7_gram6_checked : box27789_7_gram6.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box27789_7_gram6_run (by decide +kernel)

def box27789_7_gram4 : Tree 12 := .split 14 0x403143a9739597a4a693a953a65397a153a9a39595a391a3a95353a9 1 10 (109226265707833) box27789_7_gram5 box27789_7_gram6
private theorem box27789_7_gram4_checked : box27789_7_gram4.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box27789_7_gram4_run box27789_7_gram4_left_eq box27789_7_gram4_right_eq box27789_7_gram5_checked box27789_7_gram6_checked

private def box27789_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram3_right.bind (run row27789Orientation.signs 1 0xa693))).map Grid.toRows)
private def box27789_7_gram7_run0 : Option (Grid 12) := box27789_7_gram7_run0Rows.map Grid.ofRows
private theorem box27789_7_gram7_run0_eq : (box27789_7_gram3_right.bind (run row27789Orientation.signs 1 0xa693)) = box27789_7_gram7_run0 := by decide +kernel

private theorem box27789_7_gram7_run : box27789_7_gram3_right.bind (run row27789Orientation.signs 1 0xa693) = box27789_7_gram7_run0 :=
  box27789_7_gram7_run0_eq

private def box27789_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram7_run0 0 0 1 10 (109226265707833) false).map Grid.toRows)
private def box27789_7_gram7_left : Option (Grid 12) := box27789_7_gram7_leftRows.map Grid.ofRows
private theorem box27789_7_gram7_left_eq : splitChild? row27789Orientation.signs box27789_7_gram7_run0 0 0 1 10 (109226265707833) false = box27789_7_gram7_left := by decide +kernel

private def box27789_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram7_run0 0 0 1 10 (109226265707833) true).map Grid.toRows)
private def box27789_7_gram7_right : Option (Grid 12) := box27789_7_gram7_rightRows.map Grid.ofRows
private theorem box27789_7_gram7_right_eq : splitChild? row27789Orientation.signs box27789_7_gram7_run0 0 0 1 10 (109226265707833) true = box27789_7_gram7_right := by decide +kernel

private def box27789_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram7_left.bind (run row27789Orientation.signs 19 0x90b6b096b084608360727681b0417031403161b991a471a4739491a380a397a187a143a1a031))).map Grid.toRows)
private def box27789_7_gram8_run0 : Option (Grid 12) := box27789_7_gram8_run0Rows.map Grid.ofRows
private theorem box27789_7_gram8_run0_eq : (box27789_7_gram7_left.bind (run row27789Orientation.signs 19 0x90b6b096b084608360727681b0417031403161b991a471a4739491a380a397a187a143a1a031)) = box27789_7_gram8_run0 := by decide +kernel

private theorem box27789_7_gram8_run : box27789_7_gram7_left.bind (run row27789Orientation.signs 19 0x90b6b096b084608360727681b0417031403161b991a471a4739491a380a397a187a143a1a031) = box27789_7_gram8_run0 :=
  box27789_7_gram8_run0_eq

def box27789_7_gram8 : Tree 12 := .close 19 0x90b6b096b084608360727681b0417031403161b991a471a4739491a380a397a187a143a1a031
private theorem box27789_7_gram8_checked : box27789_7_gram8.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box27789_7_gram8_run (by decide +kernel)

private def box27789_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram7_right.bind (run row27789Orientation.signs 18 0xa073a063a65360727062703160836573765373a17341534175a471a480a354a143a1a031))).map Grid.toRows)
private def box27789_7_gram9_run0 : Option (Grid 12) := box27789_7_gram9_run0Rows.map Grid.ofRows
private theorem box27789_7_gram9_run0_eq : (box27789_7_gram7_right.bind (run row27789Orientation.signs 18 0xa073a063a65360727062703160836573765373a17341534175a471a480a354a143a1a031)) = box27789_7_gram9_run0 := by decide +kernel

private theorem box27789_7_gram9_run : box27789_7_gram7_right.bind (run row27789Orientation.signs 18 0xa073a063a65360727062703160836573765373a17341534175a471a480a354a143a1a031) = box27789_7_gram9_run0 :=
  box27789_7_gram9_run0_eq

def box27789_7_gram9 : Tree 12 := .close 18 0xa073a063a65360727062703160836573765373a17341534175a471a480a354a143a1a031
private theorem box27789_7_gram9_checked : box27789_7_gram9.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box27789_7_gram9_run (by decide +kernel)

def box27789_7_gram7 : Tree 12 := .split 1 0xa693 1 10 (109226265707833) box27789_7_gram8 box27789_7_gram9
private theorem box27789_7_gram7_checked : box27789_7_gram7.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box27789_7_gram7_run box27789_7_gram7_left_eq box27789_7_gram7_right_eq box27789_7_gram8_checked box27789_7_gram9_checked

def box27789_7_gram3 : Tree 12 := .split 4 0x439571a454a1a091 3 10 (-54702565096145) box27789_7_gram4 box27789_7_gram7
private theorem box27789_7_gram3_checked : box27789_7_gram3.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27789_7_gram3_run box27789_7_gram3_left_eq box27789_7_gram3_right_eq box27789_7_gram4_checked box27789_7_gram7_checked

def box27789_7_gram1 : Tree 12 := .split 5 0xa072709497a191a591a4 1 10 (89722844770605) box27789_7_gram2 box27789_7_gram3
private theorem box27789_7_gram1_checked : box27789_7_gram1.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27789_7_gram1_run box27789_7_gram1_left_eq box27789_7_gram1_right_eq box27789_7_gram2_checked box27789_7_gram3_checked

private def box27789_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram0_right.bind (run row27789Orientation.signs 2 0xa6b9ba81))).map Grid.toRows)
private def box27789_7_gram10_run0 : Option (Grid 12) := box27789_7_gram10_run0Rows.map Grid.ofRows
private theorem box27789_7_gram10_run0_eq : (box27789_7_gram0_right.bind (run row27789Orientation.signs 2 0xa6b9ba81)) = box27789_7_gram10_run0 := by decide +kernel

private theorem box27789_7_gram10_run : box27789_7_gram0_right.bind (run row27789Orientation.signs 2 0xa6b9ba81) = box27789_7_gram10_run0 :=
  box27789_7_gram10_run0_eq

private def box27789_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram10_run0 0 0 1 10 (167736528519519) false).map Grid.toRows)
private def box27789_7_gram10_left : Option (Grid 12) := box27789_7_gram10_leftRows.map Grid.ofRows
private theorem box27789_7_gram10_left_eq : splitChild? row27789Orientation.signs box27789_7_gram10_run0 0 0 1 10 (167736528519519) false = box27789_7_gram10_left := by decide +kernel

private def box27789_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram10_run0 0 0 1 10 (167736528519519) true).map Grid.toRows)
private def box27789_7_gram10_right : Option (Grid 12) := box27789_7_gram10_rightRows.map Grid.ofRows
private theorem box27789_7_gram10_right_eq : splitChild? row27789Orientation.signs box27789_7_gram10_run0 0 0 1 10 (167736528519519) true = box27789_7_gram10_right := by decide +kernel

private def box27789_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram10_left.bind (run row27789Orientation.signs 2 0xb1a571a4))).map Grid.toRows)
private def box27789_7_gram11_run0 : Option (Grid 12) := box27789_7_gram11_run0Rows.map Grid.ofRows
private theorem box27789_7_gram11_run0_eq : (box27789_7_gram10_left.bind (run row27789Orientation.signs 2 0xb1a571a4)) = box27789_7_gram11_run0 := by decide +kernel

private theorem box27789_7_gram11_run : box27789_7_gram10_left.bind (run row27789Orientation.signs 2 0xb1a571a4) = box27789_7_gram11_run0 :=
  box27789_7_gram11_run0_eq

private def box27789_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram11_run0 0 0 3 10 (-54702565096145) false).map Grid.toRows)
private def box27789_7_gram11_left : Option (Grid 12) := box27789_7_gram11_leftRows.map Grid.ofRows
private theorem box27789_7_gram11_left_eq : splitChild? row27789Orientation.signs box27789_7_gram11_run0 0 0 3 10 (-54702565096145) false = box27789_7_gram11_left := by decide +kernel

private def box27789_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram11_run0 0 0 3 10 (-54702565096145) true).map Grid.toRows)
private def box27789_7_gram11_right : Option (Grid 12) := box27789_7_gram11_rightRows.map Grid.ofRows
private theorem box27789_7_gram11_right_eq : splitChild? row27789Orientation.signs box27789_7_gram11_run0 0 0 3 10 (-54702565096145) true = box27789_7_gram11_right := by decide +kernel

private def box27789_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram11_left.bind (run row27789Orientation.signs 32 0x7062603161306194609464b376a361a3a683607276817351705150314031a6b963b943b961b9b3a953a950a9b3a891a595a391a3a693a093a95373a143a1a031))).map Grid.toRows)
private def box27789_7_gram12_run0 : Option (Grid 12) := box27789_7_gram12_run0Rows.map Grid.ofRows
private theorem box27789_7_gram12_run0_eq : (box27789_7_gram11_left.bind (run row27789Orientation.signs 32 0x7062603161306194609464b376a361a3a683607276817351705150314031a6b963b943b961b9b3a953a950a9b3a891a595a391a3a693a093a95373a143a1a031)) = box27789_7_gram12_run0 := by decide +kernel

private theorem box27789_7_gram12_run : box27789_7_gram11_left.bind (run row27789Orientation.signs 32 0x7062603161306194609464b376a361a3a683607276817351705150314031a6b963b943b961b9b3a953a950a9b3a891a595a391a3a693a093a95373a143a1a031) = box27789_7_gram12_run0 :=
  box27789_7_gram12_run0_eq

def box27789_7_gram12 : Tree 12 := .close 32 0x7062603161306194609464b376a361a3a683607276817351705150314031a6b963b943b961b9b3a953a950a9b3a891a595a391a3a693a093a95373a143a1a031
private theorem box27789_7_gram12_checked : box27789_7_gram12.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box27789_7_gram12_run (by decide +kernel)

private theorem box27789_7_gram13_run : box27789_7_gram11_right.bind (run row27789Orientation.signs 0 0x0) = box27789_7_gram11_right :=
  run_from_zero row27789Orientation.signs 0 box27789_7_gram11_right

private def box27789_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram11_right 0 0 1 10 (148233107582290) false).map Grid.toRows)
private def box27789_7_gram13_left : Option (Grid 12) := box27789_7_gram13_leftRows.map Grid.ofRows
private theorem box27789_7_gram13_left_eq : splitChild? row27789Orientation.signs box27789_7_gram11_right 0 0 1 10 (148233107582290) false = box27789_7_gram13_left := by decide +kernel

private def box27789_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram11_right 0 0 1 10 (148233107582290) true).map Grid.toRows)
private def box27789_7_gram13_right : Option (Grid 12) := box27789_7_gram13_rightRows.map Grid.ofRows
private theorem box27789_7_gram13_right_eq : splitChild? row27789Orientation.signs box27789_7_gram11_right 0 0 1 10 (148233107582290) true = box27789_7_gram13_right := by decide +kernel

private def box27789_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram13_left.bind (run row27789Orientation.signs 8 0x439575a4a0915471a05191a571a454a1))).map Grid.toRows)
private def box27789_7_gram14_run0 : Option (Grid 12) := box27789_7_gram14_run0Rows.map Grid.ofRows
private theorem box27789_7_gram14_run0_eq : (box27789_7_gram13_left.bind (run row27789Orientation.signs 8 0x439575a4a0915471a05191a571a454a1)) = box27789_7_gram14_run0 := by decide +kernel

private theorem box27789_7_gram14_run : box27789_7_gram13_left.bind (run row27789Orientation.signs 8 0x439575a4a0915471a05191a571a454a1) = box27789_7_gram14_run0 :=
  box27789_7_gram14_run0_eq

private def box27789_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram14_run0 0 0 3 10 (-37924583284463) false).map Grid.toRows)
private def box27789_7_gram14_left : Option (Grid 12) := box27789_7_gram14_leftRows.map Grid.ofRows
private theorem box27789_7_gram14_left_eq : splitChild? row27789Orientation.signs box27789_7_gram14_run0 0 0 3 10 (-37924583284463) false = box27789_7_gram14_left := by decide +kernel

private def box27789_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram14_run0 0 0 3 10 (-37924583284463) true).map Grid.toRows)
private def box27789_7_gram14_right : Option (Grid 12) := box27789_7_gram14_rightRows.map Grid.ofRows
private theorem box27789_7_gram14_right_eq : splitChild? row27789Orientation.signs box27789_7_gram14_run0 0 0 3 10 (-37924583284463) true = box27789_7_gram14_right := by decide +kernel

private def box27789_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram14_left.bind (run row27789Orientation.signs 7 0xa6b3ba93a091b3a9b3a891a3a693))).map Grid.toRows)
private def box27789_7_gram15_run0 : Option (Grid 12) := box27789_7_gram15_run0Rows.map Grid.ofRows
private theorem box27789_7_gram15_run0_eq : (box27789_7_gram14_left.bind (run row27789Orientation.signs 7 0xa6b3ba93a091b3a9b3a891a3a693)) = box27789_7_gram15_run0 := by decide +kernel

private theorem box27789_7_gram15_run : box27789_7_gram14_left.bind (run row27789Orientation.signs 7 0xa6b3ba93a091b3a9b3a891a3a693) = box27789_7_gram15_run0 :=
  box27789_7_gram15_run0_eq

private def box27789_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram15_run0 0 0 1 10 (138481397113676) false).map Grid.toRows)
private def box27789_7_gram15_left : Option (Grid 12) := box27789_7_gram15_leftRows.map Grid.ofRows
private theorem box27789_7_gram15_left_eq : splitChild? row27789Orientation.signs box27789_7_gram15_run0 0 0 1 10 (138481397113676) false = box27789_7_gram15_left := by decide +kernel

private def box27789_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram15_run0 0 0 1 10 (138481397113676) true).map Grid.toRows)
private def box27789_7_gram15_right : Option (Grid 12) := box27789_7_gram15_rightRows.map Grid.ofRows
private theorem box27789_7_gram15_right_eq : splitChild? row27789Orientation.signs box27789_7_gram15_run0 0 0 1 10 (138481397113676) true = box27789_7_gram15_right := by decide +kernel

private def box27789_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram15_left.bind (run row27789Orientation.signs 22 0xa0636072706276b1b7817051b74163b961b975a471a46194b38464b360a350a387a154a153a143a150a1a031))).map Grid.toRows)
private def box27789_7_gram16_run0 : Option (Grid 12) := box27789_7_gram16_run0Rows.map Grid.ofRows
private theorem box27789_7_gram16_run0_eq : (box27789_7_gram15_left.bind (run row27789Orientation.signs 22 0xa0636072706276b1b7817051b74163b961b975a471a46194b38464b360a350a387a154a153a143a150a1a031)) = box27789_7_gram16_run0 := by decide +kernel

private theorem box27789_7_gram16_run : box27789_7_gram15_left.bind (run row27789Orientation.signs 22 0xa0636072706276b1b7817051b74163b961b975a471a46194b38464b360a350a387a154a153a143a150a1a031) = box27789_7_gram16_run0 :=
  box27789_7_gram16_run0_eq

def box27789_7_gram16 : Tree 12 := .close 22 0xa0636072706276b1b7817051b74163b961b975a471a46194b38464b360a350a387a154a153a143a150a1a031
private theorem box27789_7_gram16_checked : box27789_7_gram16.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box27789_7_gram16_run (by decide +kernel)

private def box27789_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram15_right.bind (run row27789Orientation.signs 27 0xa063a0726072706276b1b7817051b741a6b963b961b9b3a960a9b3a8b1a575a471a4619464b391a350a3504387a154a143a1ba81a031))).map Grid.toRows)
private def box27789_7_gram17_run0 : Option (Grid 12) := box27789_7_gram17_run0Rows.map Grid.ofRows
private theorem box27789_7_gram17_run0_eq : (box27789_7_gram15_right.bind (run row27789Orientation.signs 27 0xa063a0726072706276b1b7817051b741a6b963b961b9b3a960a9b3a8b1a575a471a4619464b391a350a3504387a154a143a1ba81a031)) = box27789_7_gram17_run0 := by decide +kernel

private theorem box27789_7_gram17_run : box27789_7_gram15_right.bind (run row27789Orientation.signs 27 0xa063a0726072706276b1b7817051b741a6b963b961b9b3a960a9b3a8b1a575a471a4619464b391a350a3504387a154a143a1ba81a031) = box27789_7_gram17_run0 :=
  box27789_7_gram17_run0_eq

def box27789_7_gram17 : Tree 12 := .close 27 0xa063a0726072706276b1b7817051b741a6b963b961b9b3a960a9b3a8b1a575a471a4619464b391a350a3504387a154a143a1ba81a031
private theorem box27789_7_gram17_checked : box27789_7_gram17.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box27789_7_gram17_run (by decide +kernel)

def box27789_7_gram15 : Tree 12 := .split 7 0xa6b3ba93a091b3a9b3a891a3a693 1 10 (138481397113676) box27789_7_gram16 box27789_7_gram17
private theorem box27789_7_gram15_checked : box27789_7_gram15.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box27789_7_gram15_run box27789_7_gram15_left_eq box27789_7_gram15_right_eq box27789_7_gram16_checked box27789_7_gram17_checked

private def box27789_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram14_right.bind (run row27789Orientation.signs 10 0x706270316083765373a17341534180a343a1a031))).map Grid.toRows)
private def box27789_7_gram18_run0 : Option (Grid 12) := box27789_7_gram18_run0Rows.map Grid.ofRows
private theorem box27789_7_gram18_run0_eq : (box27789_7_gram14_right.bind (run row27789Orientation.signs 10 0x706270316083765373a17341534180a343a1a031)) = box27789_7_gram18_run0 := by decide +kernel

private theorem box27789_7_gram18_run : box27789_7_gram14_right.bind (run row27789Orientation.signs 10 0x706270316083765373a17341534180a343a1a031) = box27789_7_gram18_run0 :=
  box27789_7_gram18_run0_eq

def box27789_7_gram18 : Tree 12 := .close 10 0x706270316083765373a17341534180a343a1a031
private theorem box27789_7_gram18_checked : box27789_7_gram18.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27789_7_gram18_run (by decide +kernel)

def box27789_7_gram14 : Tree 12 := .split 8 0x439575a4a0915471a05191a571a454a1 3 10 (-37924583284463) box27789_7_gram15 box27789_7_gram18
private theorem box27789_7_gram14_checked : box27789_7_gram14.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box27789_7_gram14_run box27789_7_gram14_left_eq box27789_7_gram14_right_eq box27789_7_gram15_checked box27789_7_gram18_checked

private def box27789_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram13_right.bind (run row27789Orientation.signs 27 0x50a3a072705150a3a07276b1b7a1ba517051b741b1a575a450a3b7a15471ba51a0515041a6b961b9b1a571a491a354a1ba81ba51a031))).map Grid.toRows)
private def box27789_7_gram19_run0 : Option (Grid 12) := box27789_7_gram19_run0Rows.map Grid.ofRows
private theorem box27789_7_gram19_run0_eq : (box27789_7_gram13_right.bind (run row27789Orientation.signs 27 0x50a3a072705150a3a07276b1b7a1ba517051b741b1a575a450a3b7a15471ba51a0515041a6b961b9b1a571a491a354a1ba81ba51a031)) = box27789_7_gram19_run0 := by decide +kernel

private theorem box27789_7_gram19_run : box27789_7_gram13_right.bind (run row27789Orientation.signs 27 0x50a3a072705150a3a07276b1b7a1ba517051b741b1a575a450a3b7a15471ba51a0515041a6b961b9b1a571a491a354a1ba81ba51a031) = box27789_7_gram19_run0 :=
  box27789_7_gram19_run0_eq

private def box27789_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram19_run0 0 0 3 10 (-37924583284463) false).map Grid.toRows)
private def box27789_7_gram19_left : Option (Grid 12) := box27789_7_gram19_leftRows.map Grid.ofRows
private theorem box27789_7_gram19_left_eq : splitChild? row27789Orientation.signs box27789_7_gram19_run0 0 0 3 10 (-37924583284463) false = box27789_7_gram19_left := by decide +kernel

private def box27789_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_7_gram19_run0 0 0 3 10 (-37924583284463) true).map Grid.toRows)
private def box27789_7_gram19_right : Option (Grid 12) := box27789_7_gram19_rightRows.map Grid.ofRows
private theorem box27789_7_gram19_right_eq : splitChild? row27789Orientation.signs box27789_7_gram19_run0 0 0 3 10 (-37924583284463) true = box27789_7_gram19_right := by decide +kernel

private def box27789_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram19_left.bind (run row27789Orientation.signs 19 0x1063607276a17051a6906180a63063b961b9b3a9b3a891a380a350a3a693a07260727051a031))).map Grid.toRows)
private def box27789_7_gram20_run0 : Option (Grid 12) := box27789_7_gram20_run0Rows.map Grid.ofRows
private theorem box27789_7_gram20_run0_eq : (box27789_7_gram19_left.bind (run row27789Orientation.signs 19 0x1063607276a17051a6906180a63063b961b9b3a9b3a891a380a350a3a693a07260727051a031)) = box27789_7_gram20_run0 := by decide +kernel

private theorem box27789_7_gram20_run : box27789_7_gram19_left.bind (run row27789Orientation.signs 19 0x1063607276a17051a6906180a63063b961b9b3a9b3a891a380a350a3a693a07260727051a031) = box27789_7_gram20_run0 :=
  box27789_7_gram20_run0_eq

def box27789_7_gram20 : Tree 12 := .close 19 0x1063607276a17051a6906180a63063b961b9b3a9b3a891a380a350a3a693a07260727051a031
private theorem box27789_7_gram20_checked : box27789_7_gram20.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box27789_7_gram20_run (by decide +kernel)

private def box27789_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram19_right.bind (run row27789Orientation.signs 16 0xa641a69064806180a960a63080a3a0638063a0726072705180a350a3a693a031))).map Grid.toRows)
private def box27789_7_gram21_run0 : Option (Grid 12) := box27789_7_gram21_run0Rows.map Grid.ofRows
private theorem box27789_7_gram21_run0_eq : (box27789_7_gram19_right.bind (run row27789Orientation.signs 16 0xa641a69064806180a960a63080a3a0638063a0726072705180a350a3a693a031)) = box27789_7_gram21_run0 := by decide +kernel

private theorem box27789_7_gram21_run : box27789_7_gram19_right.bind (run row27789Orientation.signs 16 0xa641a69064806180a960a63080a3a0638063a0726072705180a350a3a693a031) = box27789_7_gram21_run0 :=
  box27789_7_gram21_run0_eq

def box27789_7_gram21 : Tree 12 := .close 16 0xa641a69064806180a960a63080a3a0638063a0726072705180a350a3a693a031
private theorem box27789_7_gram21_checked : box27789_7_gram21.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box27789_7_gram21_run (by decide +kernel)

def box27789_7_gram19 : Tree 12 := .split 27 0x50a3a072705150a3a07276b1b7a1ba517051b741b1a575a450a3b7a15471ba51a0515041a6b961b9b1a571a491a354a1ba81ba51a031 3 10 (-37924583284463) box27789_7_gram20 box27789_7_gram21
private theorem box27789_7_gram19_checked : box27789_7_gram19.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box27789_7_gram19_run box27789_7_gram19_left_eq box27789_7_gram19_right_eq box27789_7_gram20_checked box27789_7_gram21_checked

def box27789_7_gram13 : Tree 12 := .split 0 0x0 1 10 (148233107582290) box27789_7_gram14 box27789_7_gram19
private theorem box27789_7_gram13_checked : box27789_7_gram13.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box27789_7_gram13_run box27789_7_gram13_left_eq box27789_7_gram13_right_eq box27789_7_gram14_checked box27789_7_gram19_checked

def box27789_7_gram11 : Tree 12 := .split 2 0xb1a571a4 3 10 (-54702565096145) box27789_7_gram12 box27789_7_gram13
private theorem box27789_7_gram11_checked : box27789_7_gram11.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box27789_7_gram11_run box27789_7_gram11_left_eq box27789_7_gram11_right_eq box27789_7_gram12_checked box27789_7_gram13_checked

private def box27789_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_7_gram10_right.bind (run row27789Orientation.signs 2 0xa1b5ba81))).map Grid.toRows)
private def box27789_7_gram22_run0 : Option (Grid 12) := box27789_7_gram22_run0Rows.map Grid.ofRows
private theorem box27789_7_gram22_run0_eq : (box27789_7_gram10_right.bind (run row27789Orientation.signs 2 0xa1b5ba81)) = box27789_7_gram22_run0 := by decide +kernel

private theorem box27789_7_gram22_run : box27789_7_gram10_right.bind (run row27789Orientation.signs 2 0xa1b5ba81) = box27789_7_gram22_run0 :=
  box27789_7_gram22_run0_eq

def box27789_7_gram22 : Tree 12 := .close 2 0xa1b5ba81
private theorem box27789_7_gram22_checked : box27789_7_gram22.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27789_7_gram22_run (by decide +kernel)

def box27789_7_gram10 : Tree 12 := .split 2 0xa6b9ba81 1 10 (167736528519519) box27789_7_gram11 box27789_7_gram22
private theorem box27789_7_gram10_checked : box27789_7_gram10.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27789_7_gram10_run box27789_7_gram10_left_eq box27789_7_gram10_right_eq box27789_7_gram11_checked box27789_7_gram22_checked

def box27789_7_gram0 : Tree 12 := .split 13 0xb29692b6b2962130321092b6b2962130321061b8a395a175b184 1 10 (128729686645062) box27789_7_gram1 box27789_7_gram10
private theorem box27789_7_gram0_checked : box27789_7_gram0.checkToFrom row27789Orientation.signs (fun _ => false) box27789_7_start = true :=
  Tree.checkToFrom_split_eq box27789_7_gram0_run box27789_7_gram0_left_eq box27789_7_gram0_right_eq box27789_7_gram1_checked box27789_7_gram10_checked

def box27789_7 : CoherenceTree 12 := .box box27789_7_gram0

theorem box27789_7_checked : box27789_7.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27789Pattern) (s := row27789Orientation.signs) (cuts := row27789Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27789_7_gram0)
    box27789_7_start_eq box27789_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
