module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11412 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11412_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11412Pattern row11412Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11412_2_start : Option (Grid 12) := box11412_2_startRows.map Grid.ofRows
private theorem box11412_2_start_eq : (some (angleStart row11412Pattern row11412Cuts (204526754952379, 204896190859312))) = box11412_2_start := by decide +kernel

private def box11412_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_start.bind (run row11412Orientation.signs 17 0x85a787a585a787a585a787a58753706264526032b4a985a753766573875340313270))).map Grid.toRows)
private def box11412_2_gram0_run0 : Option (Grid 12) := box11412_2_gram0_run0Rows.map Grid.ofRows
private theorem box11412_2_gram0_run0_eq : (box11412_2_start.bind (run row11412Orientation.signs 17 0x85a787a585a787a585a787a58753706264526032b4a985a753766573875340313270)) = box11412_2_gram0_run0 := by decide +kernel

private theorem box11412_2_gram0_run : box11412_2_start.bind (run row11412Orientation.signs 17 0x85a787a585a787a585a787a58753706264526032b4a985a753766573875340313270) = box11412_2_gram0_run0 :=
  box11412_2_gram0_run0_eq

private def box11412_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram0_run0 0 0 6 10 (112690954108126) false).map Grid.toRows)
private def box11412_2_gram0_left : Option (Grid 12) := box11412_2_gram0_leftRows.map Grid.ofRows
private theorem box11412_2_gram0_left_eq : splitChild? row11412Orientation.signs box11412_2_gram0_run0 0 0 6 10 (112690954108126) false = box11412_2_gram0_left := by decide +kernel

private def box11412_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram0_run0 0 0 6 10 (112690954108126) true).map Grid.toRows)
private def box11412_2_gram0_right : Option (Grid 12) := box11412_2_gram0_rightRows.map Grid.ofRows
private theorem box11412_2_gram0_right_eq : splitChild? row11412Orientation.signs box11412_2_gram0_run0 0 0 6 10 (112690954108126) true = box11412_2_gram0_right := by decide +kernel

private def box11412_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram0_left.bind (run row11412Orientation.signs 16 0x304143a640a6a083a07364ba64a9a365708364b9a69887a596ba96a885a787a5))).map Grid.toRows)
private def box11412_2_gram1_run0 : Option (Grid 12) := box11412_2_gram1_run0Rows.map Grid.ofRows
private theorem box11412_2_gram1_run0_eq : (box11412_2_gram0_left.bind (run row11412Orientation.signs 16 0x304143a640a6a083a07364ba64a9a365708364b9a69887a596ba96a885a787a5)) = box11412_2_gram1_run0 := by decide +kernel

private theorem box11412_2_gram1_run : box11412_2_gram0_left.bind (run row11412Orientation.signs 16 0x304143a640a6a083a07364ba64a9a365708364b9a69887a596ba96a885a787a5) = box11412_2_gram1_run0 :=
  box11412_2_gram1_run0_eq

def box11412_2_gram1 : Tree 12 := .close 16 0x304143a640a6a083a07364ba64a9a365708364b9a69887a596ba96a885a787a5
private theorem box11412_2_gram1_checked : box11412_2_gram1.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box11412_2_gram1_run (by decide +kernel)

private theorem box11412_2_gram2_run : box11412_2_gram0_right.bind (run row11412Orientation.signs 0 0x0) = box11412_2_gram0_right :=
  run_from_zero row11412Orientation.signs 0 box11412_2_gram0_right

private def box11412_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram0_right 0 0 6 10 (158793572483719) false).map Grid.toRows)
private def box11412_2_gram2_left : Option (Grid 12) := box11412_2_gram2_leftRows.map Grid.ofRows
private theorem box11412_2_gram2_left_eq : splitChild? row11412Orientation.signs box11412_2_gram0_right 0 0 6 10 (158793572483719) false = box11412_2_gram2_left := by decide +kernel

private def box11412_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram0_right 0 0 6 10 (158793572483719) true).map Grid.toRows)
private def box11412_2_gram2_right : Option (Grid 12) := box11412_2_gram2_rightRows.map Grid.ofRows
private theorem box11412_2_gram2_right_eq : splitChild? row11412Orientation.signs box11412_2_gram0_right 0 0 6 10 (158793572483719) true = box11412_2_gram2_right := by decide +kernel

private def box11412_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram2_left.bind (run row11412Orientation.signs 6 0x765363a8a365657363a8a365))).map Grid.toRows)
private def box11412_2_gram3_run0 : Option (Grid 12) := box11412_2_gram3_run0Rows.map Grid.ofRows
private theorem box11412_2_gram3_run0_eq : (box11412_2_gram2_left.bind (run row11412Orientation.signs 6 0x765363a8a365657363a8a365)) = box11412_2_gram3_run0 := by decide +kernel

private theorem box11412_2_gram3_run : box11412_2_gram2_left.bind (run row11412Orientation.signs 6 0x765363a8a365657363a8a365) = box11412_2_gram3_run0 :=
  box11412_2_gram3_run0_eq

private def box11412_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram3_run0 0 0 6 7 (59306657360720) false).map Grid.toRows)
private def box11412_2_gram3_left : Option (Grid 12) := box11412_2_gram3_leftRows.map Grid.ofRows
private theorem box11412_2_gram3_left_eq : splitChild? row11412Orientation.signs box11412_2_gram3_run0 0 0 6 7 (59306657360720) false = box11412_2_gram3_left := by decide +kernel

private def box11412_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram3_run0 0 0 6 7 (59306657360720) true).map Grid.toRows)
private def box11412_2_gram3_right : Option (Grid 12) := box11412_2_gram3_rightRows.map Grid.ofRows
private theorem box11412_2_gram3_right_eq : splitChild? row11412Orientation.signs box11412_2_gram3_run0 0 0 6 7 (59306657360720) true = box11412_2_gram3_right := by decide +kernel

private theorem box11412_2_gram4_run : box11412_2_gram3_left.bind (run row11412Orientation.signs 0 0x0) = box11412_2_gram3_left :=
  run_from_zero row11412Orientation.signs 0 box11412_2_gram3_left

private def box11412_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram3_left 0 0 6 10 (135742263295922) false).map Grid.toRows)
private def box11412_2_gram4_left : Option (Grid 12) := box11412_2_gram4_leftRows.map Grid.ofRows
private theorem box11412_2_gram4_left_eq : splitChild? row11412Orientation.signs box11412_2_gram3_left 0 0 6 10 (135742263295922) false = box11412_2_gram4_left := by decide +kernel

private def box11412_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram3_left 0 0 6 10 (135742263295922) true).map Grid.toRows)
private def box11412_2_gram4_right : Option (Grid 12) := box11412_2_gram4_rightRows.map Grid.ofRows
private theorem box11412_2_gram4_right_eq : splitChild? row11412Orientation.signs box11412_2_gram3_left 0 0 6 10 (135742263295922) true = box11412_2_gram4_right := by decide +kernel

private def box11412_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram4_left.bind (run row11412Orientation.signs 32 0xb231b3212130321021ba21a7b376b27676a5a265b1a4b154a18351836573b173b563a16381726130213063a882a6b376327676a5a365a265657363a865a7a365))).map Grid.toRows)
private def box11412_2_gram5_run0 : Option (Grid 12) := box11412_2_gram5_run0Rows.map Grid.ofRows
private theorem box11412_2_gram5_run0_eq : (box11412_2_gram4_left.bind (run row11412Orientation.signs 32 0xb231b3212130321021ba21a7b376b27676a5a265b1a4b154a18351836573b173b563a16381726130213063a882a6b376327676a5a365a265657363a865a7a365)) = box11412_2_gram5_run0 := by decide +kernel

private theorem box11412_2_gram5_run : box11412_2_gram4_left.bind (run row11412Orientation.signs 32 0xb231b3212130321021ba21a7b376b27676a5a265b1a4b154a18351836573b173b563a16381726130213063a882a6b376327676a5a365a265657363a865a7a365) = box11412_2_gram5_run0 :=
  box11412_2_gram5_run0_eq

def box11412_2_gram5 : Tree 12 := .close 32 0xb231b3212130321021ba21a7b376b27676a5a265b1a4b154a18351836573b173b563a16381726130213063a882a6b376327676a5a365a265657363a865a7a365
private theorem box11412_2_gram5_checked : box11412_2_gram5.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box11412_2_gram5_run (by decide +kernel)

private def box11412_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram4_right.bind (run row11412Orientation.signs 9 0x608363a8a365657363a8a3656573506363a8))).map Grid.toRows)
private def box11412_2_gram6_run0 : Option (Grid 12) := box11412_2_gram6_run0Rows.map Grid.ofRows
private theorem box11412_2_gram6_run0_eq : (box11412_2_gram4_right.bind (run row11412Orientation.signs 9 0x608363a8a365657363a8a3656573506363a8)) = box11412_2_gram6_run0 := by decide +kernel

private theorem box11412_2_gram6_run : box11412_2_gram4_right.bind (run row11412Orientation.signs 9 0x608363a8a365657363a8a3656573506363a8) = box11412_2_gram6_run0 :=
  box11412_2_gram6_run0_eq

private def box11412_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram6_run0 0 0 6 7 (37530093642303) false).map Grid.toRows)
private def box11412_2_gram6_left : Option (Grid 12) := box11412_2_gram6_leftRows.map Grid.ofRows
private theorem box11412_2_gram6_left_eq : splitChild? row11412Orientation.signs box11412_2_gram6_run0 0 0 6 7 (37530093642303) false = box11412_2_gram6_left := by decide +kernel

private def box11412_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram6_run0 0 0 6 7 (37530093642303) true).map Grid.toRows)
private def box11412_2_gram6_right : Option (Grid 12) := box11412_2_gram6_rightRows.map Grid.ofRows
private theorem box11412_2_gram6_right_eq : splitChild? row11412Orientation.signs box11412_2_gram6_run0 0 0 6 7 (37530093642303) true = box11412_2_gram6_right := by decide +kernel

private def box11412_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram6_left.bind (run row11412Orientation.signs 31 0x70834031432087a54031432085a787a54031432085a787a54031432085a787a54031432085a787a54031432085a787a5706342536032403143bab3763276))).map Grid.toRows)
private def box11412_2_gram7_run0 : Option (Grid 12) := box11412_2_gram7_run0Rows.map Grid.ofRows
private theorem box11412_2_gram7_run0_eq : (box11412_2_gram6_left.bind (run row11412Orientation.signs 31 0x70834031432087a54031432085a787a54031432085a787a54031432085a787a54031432085a787a54031432085a787a5706342536032403143bab3763276)) = box11412_2_gram7_run0 := by decide +kernel

private theorem box11412_2_gram7_run : box11412_2_gram6_left.bind (run row11412Orientation.signs 31 0x70834031432087a54031432085a787a54031432085a787a54031432085a787a54031432085a787a54031432085a787a5706342536032403143bab3763276) = box11412_2_gram7_run0 :=
  box11412_2_gram7_run0_eq

private def box11412_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram7_run0 0 0 6 10 (147267917889820) false).map Grid.toRows)
private def box11412_2_gram7_left : Option (Grid 12) := box11412_2_gram7_leftRows.map Grid.ofRows
private theorem box11412_2_gram7_left_eq : splitChild? row11412Orientation.signs box11412_2_gram7_run0 0 0 6 10 (147267917889820) false = box11412_2_gram7_left := by decide +kernel

private def box11412_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram7_run0 0 0 6 10 (147267917889820) true).map Grid.toRows)
private def box11412_2_gram7_right : Option (Grid 12) := box11412_2_gram7_rightRows.map Grid.ofRows
private theorem box11412_2_gram7_right_eq : splitChild? row11412Orientation.signs box11412_2_gram7_run0 0 0 6 10 (147267917889820) true = box11412_2_gram7_right := by decide +kernel

private def box11412_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram7_left.bind (run row11412Orientation.signs 2 0x53a6a376))).map Grid.toRows)
private def box11412_2_gram8_run0 : Option (Grid 12) := box11412_2_gram8_run0Rows.map Grid.ofRows
private theorem box11412_2_gram8_run0_eq : (box11412_2_gram7_left.bind (run row11412Orientation.signs 2 0x53a6a376)) = box11412_2_gram8_run0 := by decide +kernel

private theorem box11412_2_gram8_run : box11412_2_gram7_left.bind (run row11412Orientation.signs 2 0x53a6a376) = box11412_2_gram8_run0 :=
  box11412_2_gram8_run0_eq

def box11412_2_gram8 : Tree 12 := .close 2 0x53a6a376
private theorem box11412_2_gram8_checked : box11412_2_gram8.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box11412_2_gram8_run (by decide +kernel)

private def box11412_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram7_right.bind (run row11412Orientation.signs 28 0xa0b4a073b063a062706260324031b4a03260431043ba40ba60a8b376a073b0637063a0624031432043ba63a860a8a376a073a06240314320))).map Grid.toRows)
private def box11412_2_gram9_run0 : Option (Grid 12) := box11412_2_gram9_run0Rows.map Grid.ofRows
private theorem box11412_2_gram9_run0_eq : (box11412_2_gram7_right.bind (run row11412Orientation.signs 28 0xa0b4a073b063a062706260324031b4a03260431043ba40ba60a8b376a073b0637063a0624031432043ba63a860a8a376a073a06240314320)) = box11412_2_gram9_run0 := by decide +kernel

private theorem box11412_2_gram9_run : box11412_2_gram7_right.bind (run row11412Orientation.signs 28 0xa0b4a073b063a062706260324031b4a03260431043ba40ba60a8b376a073b0637063a0624031432043ba63a860a8a376a073a06240314320) = box11412_2_gram9_run0 :=
  box11412_2_gram9_run0_eq

def box11412_2_gram9 : Tree 12 := .close 28 0xa0b4a073b063a062706260324031b4a03260431043ba40ba60a8b376a073b0637063a0624031432043ba63a860a8a376a073a06240314320
private theorem box11412_2_gram9_checked : box11412_2_gram9.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box11412_2_gram9_run (by decide +kernel)

def box11412_2_gram7 : Tree 12 := .split 31 0x70834031432087a54031432085a787a54031432085a787a54031432085a787a54031432085a787a54031432085a787a5706342536032403143bab3763276 6 10 (147267917889820) box11412_2_gram8 box11412_2_gram9
private theorem box11412_2_gram7_checked : box11412_2_gram7.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box11412_2_gram7_run box11412_2_gram7_left_eq box11412_2_gram7_right_eq box11412_2_gram8_checked box11412_2_gram9_checked

private def box11412_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram6_right.bind (run row11412Orientation.signs 17 0xb0a4a073b0637063a05250426032423140312130432043ba42bab376b2763276a265))).map Grid.toRows)
private def box11412_2_gram10_run0 : Option (Grid 12) := box11412_2_gram10_run0Rows.map Grid.ofRows
private theorem box11412_2_gram10_run0_eq : (box11412_2_gram6_right.bind (run row11412Orientation.signs 17 0xb0a4a073b0637063a05250426032423140312130432043ba42bab376b2763276a265)) = box11412_2_gram10_run0 := by decide +kernel

private theorem box11412_2_gram10_run : box11412_2_gram6_right.bind (run row11412Orientation.signs 17 0xb0a4a073b0637063a05250426032423140312130432043ba42bab376b2763276a265) = box11412_2_gram10_run0 :=
  box11412_2_gram10_run0_eq

def box11412_2_gram10 : Tree 12 := .close 17 0xb0a4a073b0637063a05250426032423140312130432043ba42bab376b2763276a265
private theorem box11412_2_gram10_checked : box11412_2_gram10.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box11412_2_gram10_run (by decide +kernel)

def box11412_2_gram6 : Tree 12 := .split 9 0x608363a8a365657363a8a3656573506363a8 6 7 (37530093642303) box11412_2_gram7 box11412_2_gram10
private theorem box11412_2_gram6_checked : box11412_2_gram6.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box11412_2_gram6_run box11412_2_gram6_left_eq box11412_2_gram6_right_eq box11412_2_gram7_checked box11412_2_gram10_checked

def box11412_2_gram4 : Tree 12 := .split 0 0x0 6 10 (135742263295922) box11412_2_gram5 box11412_2_gram6
private theorem box11412_2_gram4_checked : box11412_2_gram4.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box11412_2_gram4_run box11412_2_gram4_left_eq box11412_2_gram4_right_eq box11412_2_gram5_checked box11412_2_gram6_checked

private def box11412_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram3_right.bind (run row11412Orientation.signs 28 0x30a5a375a065a0b4b0a46573a073b06370635062504265326032423140312130432043ba42ba63a8b3765376b2763276a365a26565737263))).map Grid.toRows)
private def box11412_2_gram11_run0 : Option (Grid 12) := box11412_2_gram11_run0Rows.map Grid.ofRows
private theorem box11412_2_gram11_run0_eq : (box11412_2_gram3_right.bind (run row11412Orientation.signs 28 0x30a5a375a065a0b4b0a46573a073b06370635062504265326032423140312130432043ba42ba63a8b3765376b2763276a365a26565737263)) = box11412_2_gram11_run0 := by decide +kernel

private theorem box11412_2_gram11_run : box11412_2_gram3_right.bind (run row11412Orientation.signs 28 0x30a5a375a065a0b4b0a46573a073b06370635062504265326032423140312130432043ba42ba63a8b3765376b2763276a365a26565737263) = box11412_2_gram11_run0 :=
  box11412_2_gram11_run0_eq

def box11412_2_gram11 : Tree 12 := .close 28 0x30a5a375a065a0b4b0a46573a073b06370635062504265326032423140312130432043ba42ba63a8b3765376b2763276a365a26565737263
private theorem box11412_2_gram11_checked : box11412_2_gram11.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box11412_2_gram11_run (by decide +kernel)

def box11412_2_gram3 : Tree 12 := .split 6 0x765363a8a365657363a8a365 6 7 (59306657360720) box11412_2_gram4 box11412_2_gram11
private theorem box11412_2_gram3_checked : box11412_2_gram3.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box11412_2_gram3_run box11412_2_gram3_left_eq box11412_2_gram3_right_eq box11412_2_gram4_checked box11412_2_gram11_checked

private def box11412_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram2_right.bind (run row11412Orientation.signs 2 0xa3766130))).map Grid.toRows)
private def box11412_2_gram12_run0 : Option (Grid 12) := box11412_2_gram12_run0Rows.map Grid.ofRows
private theorem box11412_2_gram12_run0_eq : (box11412_2_gram2_right.bind (run row11412Orientation.signs 2 0xa3766130)) = box11412_2_gram12_run0 := by decide +kernel

private theorem box11412_2_gram12_run : box11412_2_gram2_right.bind (run row11412Orientation.signs 2 0xa3766130) = box11412_2_gram12_run0 :=
  box11412_2_gram12_run0_eq

private def box11412_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram12_run0 0 0 6 7 (54284630137093) false).map Grid.toRows)
private def box11412_2_gram12_left : Option (Grid 12) := box11412_2_gram12_leftRows.map Grid.ofRows
private theorem box11412_2_gram12_left_eq : splitChild? row11412Orientation.signs box11412_2_gram12_run0 0 0 6 7 (54284630137093) false = box11412_2_gram12_left := by decide +kernel

private def box11412_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram12_run0 0 0 6 7 (54284630137093) true).map Grid.toRows)
private def box11412_2_gram12_right : Option (Grid 12) := box11412_2_gram12_rightRows.map Grid.ofRows
private theorem box11412_2_gram12_right_eq : splitChild? row11412Orientation.signs box11412_2_gram12_run0 0 0 6 7 (54284630137093) true = box11412_2_gram12_right := by decide +kernel

private def box11412_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram12_left.bind (run row11412Orientation.signs 12 0xb07287a5a083708385a787a5a3755376213065a8a2763276))).map Grid.toRows)
private def box11412_2_gram13_run0 : Option (Grid 12) := box11412_2_gram13_run0Rows.map Grid.ofRows
private theorem box11412_2_gram13_run0_eq : (box11412_2_gram12_left.bind (run row11412Orientation.signs 12 0xb07287a5a083708385a787a5a3755376213065a8a2763276)) = box11412_2_gram13_run0 := by decide +kernel

private theorem box11412_2_gram13_run : box11412_2_gram12_left.bind (run row11412Orientation.signs 12 0xb07287a5a083708385a787a5a3755376213065a8a2763276) = box11412_2_gram13_run0 :=
  box11412_2_gram13_run0_eq

private def box11412_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram13_run0 0 0 6 10 (181844881671515) false).map Grid.toRows)
private def box11412_2_gram13_left : Option (Grid 12) := box11412_2_gram13_leftRows.map Grid.ofRows
private theorem box11412_2_gram13_left_eq : splitChild? row11412Orientation.signs box11412_2_gram13_run0 0 0 6 10 (181844881671515) false = box11412_2_gram13_left := by decide +kernel

private def box11412_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram13_run0 0 0 6 10 (181844881671515) true).map Grid.toRows)
private def box11412_2_gram13_right : Option (Grid 12) := box11412_2_gram13_rightRows.map Grid.ofRows
private theorem box11412_2_gram13_right_eq : splitChild? row11412Orientation.signs box11412_2_gram13_run0 0 0 6 10 (181844881671515) true = box11412_2_gram13_right := by decide +kernel

private def box11412_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram13_left.bind (run row11412Orientation.signs 5 0xa1835183817263a882a6))).map Grid.toRows)
private def box11412_2_gram14_run0 : Option (Grid 12) := box11412_2_gram14_run0Rows.map Grid.ofRows
private theorem box11412_2_gram14_run0_eq : (box11412_2_gram13_left.bind (run row11412Orientation.signs 5 0xa1835183817263a882a6)) = box11412_2_gram14_run0 := by decide +kernel

private theorem box11412_2_gram14_run : box11412_2_gram13_left.bind (run row11412Orientation.signs 5 0xa1835183817263a882a6) = box11412_2_gram14_run0 :=
  box11412_2_gram14_run0_eq

private def box11412_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram14_run0 0 0 6 7 (35019080030489) false).map Grid.toRows)
private def box11412_2_gram14_left : Option (Grid 12) := box11412_2_gram14_leftRows.map Grid.ofRows
private theorem box11412_2_gram14_left_eq : splitChild? row11412Orientation.signs box11412_2_gram14_run0 0 0 6 7 (35019080030489) false = box11412_2_gram14_left := by decide +kernel

private def box11412_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_2_gram14_run0 0 0 6 7 (35019080030489) true).map Grid.toRows)
private def box11412_2_gram14_right : Option (Grid 12) := box11412_2_gram14_rightRows.map Grid.ofRows
private theorem box11412_2_gram14_right_eq : splitChild? row11412Orientation.signs box11412_2_gram14_run0 0 0 6 7 (35019080030489) true = box11412_2_gram14_right := by decide +kernel

private def box11412_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram14_left.bind (run row11412Orientation.signs 29 0x63212130321061a861b781a7a1b421b3b13232b1b231b321b130b1a4b0a4b154a073706360324031213043bab576b376b2763276a17651766172))).map Grid.toRows)
private def box11412_2_gram15_run0 : Option (Grid 12) := box11412_2_gram15_run0Rows.map Grid.ofRows
private theorem box11412_2_gram15_run0_eq : (box11412_2_gram14_left.bind (run row11412Orientation.signs 29 0x63212130321061a861b781a7a1b421b3b13232b1b231b321b130b1a4b0a4b154a073706360324031213043bab576b376b2763276a17651766172)) = box11412_2_gram15_run0 := by decide +kernel

private theorem box11412_2_gram15_run : box11412_2_gram14_left.bind (run row11412Orientation.signs 29 0x63212130321061a861b781a7a1b421b3b13232b1b231b321b130b1a4b0a4b154a073706360324031213043bab576b376b2763276a17651766172) = box11412_2_gram15_run0 :=
  box11412_2_gram15_run0_eq

def box11412_2_gram15 : Tree 12 := .close 29 0x63212130321061a861b781a7a1b421b3b13232b1b231b321b130b1a4b0a4b154a073706360324031213043bab576b376b2763276a17651766172
private theorem box11412_2_gram15_checked : box11412_2_gram15.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box11412_2_gram15_run (by decide +kernel)

private def box11412_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram14_right.bind (run row11412Orientation.signs 16 0x70b670a6a0b4b0a4a073b063706360324031432043ba42bab376a376b2763276))).map Grid.toRows)
private def box11412_2_gram16_run0 : Option (Grid 12) := box11412_2_gram16_run0Rows.map Grid.ofRows
private theorem box11412_2_gram16_run0_eq : (box11412_2_gram14_right.bind (run row11412Orientation.signs 16 0x70b670a6a0b4b0a4a073b063706360324031432043ba42bab376a376b2763276)) = box11412_2_gram16_run0 := by decide +kernel

private theorem box11412_2_gram16_run : box11412_2_gram14_right.bind (run row11412Orientation.signs 16 0x70b670a6a0b4b0a4a073b063706360324031432043ba42bab376a376b2763276) = box11412_2_gram16_run0 :=
  box11412_2_gram16_run0_eq

def box11412_2_gram16 : Tree 12 := .close 16 0x70b670a6a0b4b0a4a073b063706360324031432043ba42bab376a376b2763276
private theorem box11412_2_gram16_checked : box11412_2_gram16.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box11412_2_gram16_run (by decide +kernel)

def box11412_2_gram14 : Tree 12 := .split 5 0xa1835183817263a882a6 6 7 (35019080030489) box11412_2_gram15 box11412_2_gram16
private theorem box11412_2_gram14_checked : box11412_2_gram14.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box11412_2_gram14_run box11412_2_gram14_left_eq box11412_2_gram14_right_eq box11412_2_gram15_checked box11412_2_gram16_checked

private def box11412_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram13_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_2_gram17_run0 : Option (Grid 12) := box11412_2_gram17_run0Rows.map Grid.ofRows
private theorem box11412_2_gram17_run0_eq : (box11412_2_gram13_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_2_gram17_run0 := by decide +kernel

private theorem box11412_2_gram17_run : box11412_2_gram13_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_2_gram17_run0 :=
  box11412_2_gram17_run0_eq

def box11412_2_gram17 : Tree 12 := .close 1 0xa076
private theorem box11412_2_gram17_checked : box11412_2_gram17.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box11412_2_gram17_run (by decide +kernel)

def box11412_2_gram13 : Tree 12 := .split 12 0xb07287a5a083708385a787a5a3755376213065a8a2763276 6 10 (181844881671515) box11412_2_gram14 box11412_2_gram17
private theorem box11412_2_gram13_checked : box11412_2_gram13.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box11412_2_gram13_run box11412_2_gram13_left_eq box11412_2_gram13_right_eq box11412_2_gram14_checked box11412_2_gram17_checked

private def box11412_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_2_gram12_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_2_gram18_run0 : Option (Grid 12) := box11412_2_gram18_run0Rows.map Grid.ofRows
private theorem box11412_2_gram18_run0_eq : (box11412_2_gram12_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_2_gram18_run0 := by decide +kernel

private theorem box11412_2_gram18_run : box11412_2_gram12_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_2_gram18_run0 :=
  box11412_2_gram18_run0_eq

def box11412_2_gram18 : Tree 12 := .close 1 0xa076
private theorem box11412_2_gram18_checked : box11412_2_gram18.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box11412_2_gram18_run (by decide +kernel)

def box11412_2_gram12 : Tree 12 := .split 2 0xa3766130 6 7 (54284630137093) box11412_2_gram13 box11412_2_gram18
private theorem box11412_2_gram12_checked : box11412_2_gram12.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11412_2_gram12_run box11412_2_gram12_left_eq box11412_2_gram12_right_eq box11412_2_gram13_checked box11412_2_gram18_checked

def box11412_2_gram2 : Tree 12 := .split 0 0x0 6 10 (158793572483719) box11412_2_gram3 box11412_2_gram12
private theorem box11412_2_gram2_checked : box11412_2_gram2.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11412_2_gram2_run box11412_2_gram2_left_eq box11412_2_gram2_right_eq box11412_2_gram3_checked box11412_2_gram12_checked

def box11412_2_gram0 : Tree 12 := .split 17 0x85a787a585a787a585a787a58753706264526032b4a985a753766573875340313270 6 10 (112690954108126) box11412_2_gram1 box11412_2_gram2
private theorem box11412_2_gram0_checked : box11412_2_gram0.checkToFrom row11412Orientation.signs (fun _ => false) box11412_2_start = true :=
  Tree.checkToFrom_split_eq box11412_2_gram0_run box11412_2_gram0_left_eq box11412_2_gram0_right_eq box11412_2_gram1_checked box11412_2_gram2_checked

def box11412_2 : CoherenceTree 12 := .box box11412_2_gram0

theorem box11412_2_checked : box11412_2.withAngles row11412Pattern row11412Orientation.signs row11412Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11412Pattern) (s := row11412Orientation.signs) (cuts := row11412Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11412_2_gram0)
    box11412_2_start_eq box11412_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
