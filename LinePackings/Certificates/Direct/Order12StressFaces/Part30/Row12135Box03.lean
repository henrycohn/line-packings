module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12135 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12135_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12135Pattern row12135Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12135_3_start : Option (Grid 12) := box12135_3_startRows.map Grid.ofRows
private theorem box12135_3_start_eq : (some (angleStart row12135Pattern row12135Cuts (204896190859312, 205265626766245))) = box12135_3_start := by decide +kernel

private def box12135_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_3_start.bind (run row12135Orientation.signs 16 0x2130321065b8b865a6b865b86497928696b5b385b8659174a853658221303210))).map Grid.toRows)
private def box12135_3_gram0_run0 : Option (Grid 12) := box12135_3_gram0_run0Rows.map Grid.ofRows
private theorem box12135_3_gram0_run0_eq : (box12135_3_start.bind (run row12135Orientation.signs 16 0x2130321065b8b865a6b865b86497928696b5b385b8659174a853658221303210)) = box12135_3_gram0_run0 := by decide +kernel

private theorem box12135_3_gram0_run : box12135_3_start.bind (run row12135Orientation.signs 16 0x2130321065b8b865a6b865b86497928696b5b385b8659174a853658221303210) = box12135_3_gram0_run0 :=
  box12135_3_gram0_run0_eq

private def box12135_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_3_gram0_run0 0 0 7 11 (119356450983370) false).map Grid.toRows)
private def box12135_3_gram0_left : Option (Grid 12) := box12135_3_gram0_leftRows.map Grid.ofRows
private theorem box12135_3_gram0_left_eq : splitChild? row12135Orientation.signs box12135_3_gram0_run0 0 0 7 11 (119356450983370) false = box12135_3_gram0_left := by decide +kernel

private def box12135_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_3_gram0_run0 0 0 7 11 (119356450983370) true).map Grid.toRows)
private def box12135_3_gram0_right : Option (Grid 12) := box12135_3_gram0_rightRows.map Grid.ofRows
private theorem box12135_3_gram0_right_eq : splitChild? row12135Orientation.signs box12135_3_gram0_run0 0 0 7 11 (119356450983370) true = box12135_3_gram0_right := by decide +kernel

private def box12135_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_3_gram0_left.bind (run row12135Orientation.signs 32 0x40314310408643a58465608480644031648084608640431064ba5486b47643a584656084403164808460431064ba548643a5b4758465608440316480431054868465648084534031431064ba43a54031a6b754b743a5b76575ba54b7b4a775b6))).map Grid.toRows)
private def box12135_3_gram1_run0 : Option (Grid 12) := box12135_3_gram1_run0Rows.map Grid.ofRows
private theorem box12135_3_gram1_run0_eq : (box12135_3_gram0_left.bind (run row12135Orientation.signs 32 0x40314310408643a58465608480644031648084608640431064ba5486b47643a584656084403164808460431064ba548643a5b4758465608440316480431054868465648084534031431064ba43a54031a6b754b743a5b76575ba54b7b4a775b6)) = box12135_3_gram1_run0 := by decide +kernel

private def box12135_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_3_gram1_run0.bind (run row12135Orientation.signs 16 0x40314310408643a58465608480644031648084608640431064ba5486b47643a5))).map Grid.toRows)
private def box12135_3_gram1_run32 : Option (Grid 12) := box12135_3_gram1_run32Rows.map Grid.ofRows
private theorem box12135_3_gram1_run32_eq : (box12135_3_gram1_run0.bind (run row12135Orientation.signs 16 0x40314310408643a58465608480644031648084608640431064ba5486b47643a5)) = box12135_3_gram1_run32 := by decide +kernel

private theorem box12135_3_gram1_run : box12135_3_gram0_left.bind (run row12135Orientation.signs 48 0x40314310408643a58465608480644031648084608640431064ba5486b47643a584656084403164808460431064ba548643a5b4758465608440316480431054868465648084534031431064ba43a54031a6b754b743a5b76575ba54b7b4a775b6) = box12135_3_gram1_run32 :=
  run_from_eq row12135Orientation.signs 32 16 0x40314310408643a58465608480644031648084608640431064ba5486b47643a584656084403164808460431064ba548643a5b4758465608440316480431054868465648084534031431064ba43a54031a6b754b743a5b76575ba54b7b4a775b6 box12135_3_gram1_run0_eq (box12135_3_gram1_run32_eq)

def box12135_3_gram1 : Tree 12 := .close 48 0x40314310408643a58465608480644031648084608640431064ba5486b47643a584656084403164808460431064ba548643a5b4758465608440316480431054868465648084534031431064ba43a54031a6b754b743a5b76575ba54b7b4a775b6
private theorem box12135_3_gram1_checked : box12135_3_gram1.checkToFrom row12135Orientation.signs (fun _ => false) box12135_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box12135_3_gram1_run (by decide +kernel)

private theorem box12135_3_gram2_run : box12135_3_gram0_right.bind (run row12135Orientation.signs 0 0x0) = box12135_3_gram0_right :=
  run_from_zero row12135Orientation.signs 0 box12135_3_gram0_right

private def box12135_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_3_gram0_right 0 0 8 11 (-67663347165130) false).map Grid.toRows)
private def box12135_3_gram2_left : Option (Grid 12) := box12135_3_gram2_leftRows.map Grid.ofRows
private theorem box12135_3_gram2_left_eq : splitChild? row12135Orientation.signs box12135_3_gram0_right 0 0 8 11 (-67663347165130) false = box12135_3_gram2_left := by decide +kernel

private def box12135_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_3_gram0_right 0 0 8 11 (-67663347165130) true).map Grid.toRows)
private def box12135_3_gram2_right : Option (Grid 12) := box12135_3_gram2_rightRows.map Grid.ofRows
private theorem box12135_3_gram2_right_eq : splitChild? row12135Orientation.signs box12135_3_gram0_right 0 0 8 11 (-67663347165130) true = box12135_3_gram2_right := by decide +kernel

private def box12135_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_3_gram2_left.bind (run row12135Orientation.signs 15 0x82b9b29882959285b2658265927195b865b872b6b786b586b28686b582b5))).map Grid.toRows)
private def box12135_3_gram3_run0 : Option (Grid 12) := box12135_3_gram3_run0Rows.map Grid.ofRows
private theorem box12135_3_gram3_run0_eq : (box12135_3_gram2_left.bind (run row12135Orientation.signs 15 0x82b9b29882959285b2658265927195b865b872b6b786b586b28686b582b5)) = box12135_3_gram3_run0 := by decide +kernel

private theorem box12135_3_gram3_run : box12135_3_gram2_left.bind (run row12135Orientation.signs 15 0x82b9b29882959285b2658265927195b865b872b6b786b586b28686b582b5) = box12135_3_gram3_run0 :=
  box12135_3_gram3_run0_eq

def box12135_3_gram3 : Tree 12 := .close 15 0x82b9b29882959285b2658265927195b865b872b6b786b586b28686b582b5
private theorem box12135_3_gram3_checked : box12135_3_gram3.checkToFrom row12135Orientation.signs (fun _ => false) box12135_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box12135_3_gram3_run (by decide +kernel)

private theorem box12135_3_gram4_run : box12135_3_gram2_right.bind (run row12135Orientation.signs 0 0x0) = box12135_3_gram2_right :=
  run_from_zero row12135Orientation.signs 0 box12135_3_gram2_right

private def box12135_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_3_gram2_right 0 0 7 11 (162311038874807) false).map Grid.toRows)
private def box12135_3_gram4_left : Option (Grid 12) := box12135_3_gram4_leftRows.map Grid.ofRows
private theorem box12135_3_gram4_left_eq : splitChild? row12135Orientation.signs box12135_3_gram2_right 0 0 7 11 (162311038874807) false = box12135_3_gram4_left := by decide +kernel

private def box12135_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_3_gram2_right 0 0 7 11 (162311038874807) true).map Grid.toRows)
private def box12135_3_gram4_right : Option (Grid 12) := box12135_3_gram4_rightRows.map Grid.ofRows
private theorem box12135_3_gram4_right_eq : splitChild? row12135Orientation.signs box12135_3_gram2_right 0 0 7 11 (162311038874807) true = box12135_3_gram4_right := by decide +kernel

private def box12135_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_3_gram4_left.bind (run row12135Orientation.signs 2 0x63a7a6b7))).map Grid.toRows)
private def box12135_3_gram5_run0 : Option (Grid 12) := box12135_3_gram5_run0Rows.map Grid.ofRows
private theorem box12135_3_gram5_run0_eq : (box12135_3_gram4_left.bind (run row12135Orientation.signs 2 0x63a7a6b7)) = box12135_3_gram5_run0 := by decide +kernel

private theorem box12135_3_gram5_run : box12135_3_gram4_left.bind (run row12135Orientation.signs 2 0x63a7a6b7) = box12135_3_gram5_run0 :=
  box12135_3_gram5_run0_eq

private def box12135_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_3_gram5_run0 0 0 8 11 (-42245806160886) false).map Grid.toRows)
private def box12135_3_gram5_left : Option (Grid 12) := box12135_3_gram5_leftRows.map Grid.ofRows
private theorem box12135_3_gram5_left_eq : splitChild? row12135Orientation.signs box12135_3_gram5_run0 0 0 8 11 (-42245806160886) false = box12135_3_gram5_left := by decide +kernel

private def box12135_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_3_gram5_run0 0 0 8 11 (-42245806160886) true).map Grid.toRows)
private def box12135_3_gram5_right : Option (Grid 12) := box12135_3_gram5_rightRows.map Grid.ofRows
private theorem box12135_3_gram5_right_eq : splitChild? row12135Orientation.signs box12135_3_gram5_run0 0 0 8 11 (-42245806160886) true = box12135_3_gram5_right := by decide +kernel

private def box12135_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_3_gram5_left.bind (run row12135Orientation.signs 14 0x9652927121303210219772b6b29692858265927196b895b872b6b286))).map Grid.toRows)
private def box12135_3_gram6_run0 : Option (Grid 12) := box12135_3_gram6_run0Rows.map Grid.ofRows
private theorem box12135_3_gram6_run0_eq : (box12135_3_gram5_left.bind (run row12135Orientation.signs 14 0x9652927121303210219772b6b29692858265927196b895b872b6b286)) = box12135_3_gram6_run0 := by decide +kernel

private theorem box12135_3_gram6_run : box12135_3_gram5_left.bind (run row12135Orientation.signs 14 0x9652927121303210219772b6b29692858265927196b895b872b6b286) = box12135_3_gram6_run0 :=
  box12135_3_gram6_run0_eq

def box12135_3_gram6 : Tree 12 := .close 14 0x9652927121303210219772b6b29692858265927196b895b872b6b286
private theorem box12135_3_gram6_checked : box12135_3_gram6.checkToFrom row12135Orientation.signs (fun _ => false) box12135_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box12135_3_gram6_run (by decide +kernel)

private def box12135_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_3_gram5_right.bind (run row12135Orientation.signs 3 0x938596b895b8))).map Grid.toRows)
private def box12135_3_gram7_run0 : Option (Grid 12) := box12135_3_gram7_run0Rows.map Grid.ofRows
private theorem box12135_3_gram7_run0_eq : (box12135_3_gram5_right.bind (run row12135Orientation.signs 3 0x938596b895b8)) = box12135_3_gram7_run0 := by decide +kernel

private theorem box12135_3_gram7_run : box12135_3_gram5_right.bind (run row12135Orientation.signs 3 0x938596b895b8) = box12135_3_gram7_run0 :=
  box12135_3_gram7_run0_eq

private def box12135_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_3_gram7_run0 0 0 7 11 (140833744929088) false).map Grid.toRows)
private def box12135_3_gram7_left : Option (Grid 12) := box12135_3_gram7_leftRows.map Grid.ofRows
private theorem box12135_3_gram7_left_eq : splitChild? row12135Orientation.signs box12135_3_gram7_run0 0 0 7 11 (140833744929088) false = box12135_3_gram7_left := by decide +kernel

private def box12135_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_3_gram7_run0 0 0 7 11 (140833744929088) true).map Grid.toRows)
private def box12135_3_gram7_right : Option (Grid 12) := box12135_3_gram7_rightRows.map Grid.ofRows
private theorem box12135_3_gram7_right_eq : splitChild? row12135Orientation.signs box12135_3_gram7_run0 0 0 7 11 (140833744929088) true = box12135_3_gram7_right := by decide +kernel

private def box12135_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_3_gram7_left.bind (run row12135Orientation.signs 16 0x431043b84387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7b387b376))).map Grid.toRows)
private def box12135_3_gram8_run0 : Option (Grid 12) := box12135_3_gram8_run0Rows.map Grid.ofRows
private theorem box12135_3_gram8_run0_eq : (box12135_3_gram7_left.bind (run row12135Orientation.signs 16 0x431043b84387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7b387b376)) = box12135_3_gram8_run0 := by decide +kernel

private theorem box12135_3_gram8_run : box12135_3_gram7_left.bind (run row12135Orientation.signs 16 0x431043b84387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7b387b376) = box12135_3_gram8_run0 :=
  box12135_3_gram8_run0_eq

def box12135_3_gram8 : Tree 12 := .close 16 0x431043b84387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7b387b376
private theorem box12135_3_gram8_checked : box12135_3_gram8.checkToFrom row12135Orientation.signs (fun _ => false) box12135_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box12135_3_gram8_run (by decide +kernel)

private def box12135_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_3_gram7_right.bind (run row12135Orientation.signs 8 0x439163a7b194917474ba64baa6b7b497))).map Grid.toRows)
private def box12135_3_gram9_run0 : Option (Grid 12) := box12135_3_gram9_run0Rows.map Grid.ofRows
private theorem box12135_3_gram9_run0_eq : (box12135_3_gram7_right.bind (run row12135Orientation.signs 8 0x439163a7b194917474ba64baa6b7b497)) = box12135_3_gram9_run0 := by decide +kernel

private theorem box12135_3_gram9_run : box12135_3_gram7_right.bind (run row12135Orientation.signs 8 0x439163a7b194917474ba64baa6b7b497) = box12135_3_gram9_run0 :=
  box12135_3_gram9_run0_eq

private def box12135_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_3_gram9_run0 0 0 8 11 (-29537035658764) false).map Grid.toRows)
private def box12135_3_gram9_left : Option (Grid 12) := box12135_3_gram9_leftRows.map Grid.ofRows
private theorem box12135_3_gram9_left_eq : splitChild? row12135Orientation.signs box12135_3_gram9_run0 0 0 8 11 (-29537035658764) false = box12135_3_gram9_left := by decide +kernel

private def box12135_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_3_gram9_run0 0 0 8 11 (-29537035658764) true).map Grid.toRows)
private def box12135_3_gram9_right : Option (Grid 12) := box12135_3_gram9_rightRows.map Grid.ofRows
private theorem box12135_3_gram9_right_eq : splitChild? row12135Orientation.signs box12135_3_gram9_run0 0 0 8 11 (-29537035658764) true = box12135_3_gram9_right := by decide +kernel

private def box12135_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_3_gram9_left.bind (run row12135Orientation.signs 16 0x40b88496b086b476b0766084806440316480431043ba84b996b8b387b3764031))).map Grid.toRows)
private def box12135_3_gram10_run0 : Option (Grid 12) := box12135_3_gram10_run0Rows.map Grid.ofRows
private theorem box12135_3_gram10_run0_eq : (box12135_3_gram9_left.bind (run row12135Orientation.signs 16 0x40b88496b086b476b0766084806440316480431043ba84b996b8b387b3764031)) = box12135_3_gram10_run0 := by decide +kernel

private theorem box12135_3_gram10_run : box12135_3_gram9_left.bind (run row12135Orientation.signs 16 0x40b88496b086b476b0766084806440316480431043ba84b996b8b387b3764031) = box12135_3_gram10_run0 :=
  box12135_3_gram10_run0_eq

def box12135_3_gram10 : Tree 12 := .close 16 0x40b88496b086b476b0766084806440316480431043ba84b996b8b387b3764031
private theorem box12135_3_gram10_checked : box12135_3_gram10.checkToFrom row12135Orientation.signs (fun _ => false) box12135_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box12135_3_gram10_run (by decide +kernel)

private def box12135_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_3_gram9_right.bind (run row12135Orientation.signs 14 0x861061b8608481b3b173403161204310619884a7b387a8b6b3764031))).map Grid.toRows)
private def box12135_3_gram11_run0 : Option (Grid 12) := box12135_3_gram11_run0Rows.map Grid.ofRows
private theorem box12135_3_gram11_run0_eq : (box12135_3_gram9_right.bind (run row12135Orientation.signs 14 0x861061b8608481b3b173403161204310619884a7b387a8b6b3764031)) = box12135_3_gram11_run0 := by decide +kernel

private theorem box12135_3_gram11_run : box12135_3_gram9_right.bind (run row12135Orientation.signs 14 0x861061b8608481b3b173403161204310619884a7b387a8b6b3764031) = box12135_3_gram11_run0 :=
  box12135_3_gram11_run0_eq

def box12135_3_gram11 : Tree 12 := .close 14 0x861061b8608481b3b173403161204310619884a7b387a8b6b3764031
private theorem box12135_3_gram11_checked : box12135_3_gram11.checkToFrom row12135Orientation.signs (fun _ => false) box12135_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box12135_3_gram11_run (by decide +kernel)

def box12135_3_gram9 : Tree 12 := .split 8 0x439163a7b194917474ba64baa6b7b497 8 11 (-29537035658764) box12135_3_gram10 box12135_3_gram11
private theorem box12135_3_gram9_checked : box12135_3_gram9.checkToFrom row12135Orientation.signs (fun _ => false) box12135_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box12135_3_gram9_run box12135_3_gram9_left_eq box12135_3_gram9_right_eq box12135_3_gram10_checked box12135_3_gram11_checked

def box12135_3_gram7 : Tree 12 := .split 3 0x938596b895b8 7 11 (140833744929088) box12135_3_gram8 box12135_3_gram9
private theorem box12135_3_gram7_checked : box12135_3_gram7.checkToFrom row12135Orientation.signs (fun _ => false) box12135_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box12135_3_gram7_run box12135_3_gram7_left_eq box12135_3_gram7_right_eq box12135_3_gram8_checked box12135_3_gram9_checked

def box12135_3_gram5 : Tree 12 := .split 2 0x63a7a6b7 8 11 (-42245806160886) box12135_3_gram6 box12135_3_gram7
private theorem box12135_3_gram5_checked : box12135_3_gram5.checkToFrom row12135Orientation.signs (fun _ => false) box12135_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box12135_3_gram5_run box12135_3_gram5_left_eq box12135_3_gram5_right_eq box12135_3_gram6_checked box12135_3_gram7_checked

private def box12135_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_3_gram4_right.bind (run row12135Orientation.signs 32 0x64ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b476a674648064ba84b9b476a67440316480431064baa674403164804310403143104031431040314310403164ba43ba84b9a6b7b497b387))).map Grid.toRows)
private def box12135_3_gram12_run0 : Option (Grid 12) := box12135_3_gram12_run0Rows.map Grid.ofRows
private theorem box12135_3_gram12_run0_eq : (box12135_3_gram4_right.bind (run row12135Orientation.signs 32 0x64ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b476a674648064ba84b9b476a67440316480431064baa674403164804310403143104031431040314310403164ba43ba84b9a6b7b497b387)) = box12135_3_gram12_run0 := by decide +kernel

private def box12135_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_3_gram12_run0.bind (run row12135Orientation.signs 22 0x64ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084))).map Grid.toRows)
private def box12135_3_gram12_run32 : Option (Grid 12) := box12135_3_gram12_run32Rows.map Grid.ofRows
private theorem box12135_3_gram12_run32_eq : (box12135_3_gram12_run0.bind (run row12135Orientation.signs 22 0x64ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084)) = box12135_3_gram12_run32 := by decide +kernel

private theorem box12135_3_gram12_run : box12135_3_gram4_right.bind (run row12135Orientation.signs 54 0x64ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b476a674648064ba84b9b476a67440316480431064baa674403164804310403143104031431040314310403164ba43ba84b9a6b7b497b387) = box12135_3_gram12_run32 :=
  run_from_eq row12135Orientation.signs 32 22 0x64ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b476a674648064ba84b9b476a67440316480431064baa674403164804310403143104031431040314310403164ba43ba84b9a6b7b497b387 box12135_3_gram12_run0_eq (box12135_3_gram12_run32_eq)

private def box12135_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_3_gram12_run32 0 0 8 11 (-42245806160886) false).map Grid.toRows)
private def box12135_3_gram12_left : Option (Grid 12) := box12135_3_gram12_leftRows.map Grid.ofRows
private theorem box12135_3_gram12_left_eq : splitChild? row12135Orientation.signs box12135_3_gram12_run32 0 0 8 11 (-42245806160886) false = box12135_3_gram12_left := by decide +kernel

private def box12135_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_3_gram12_run32 0 0 8 11 (-42245806160886) true).map Grid.toRows)
private def box12135_3_gram12_right : Option (Grid 12) := box12135_3_gram12_rightRows.map Grid.ofRows
private theorem box12135_3_gram12_right_eq : splitChild? row12135Orientation.signs box12135_3_gram12_run32 0 0 8 11 (-42245806160886) true = box12135_3_gram12_right := by decide +kernel

private def box12135_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_3_gram12_left.bind (run row12135Orientation.signs 1 0xb087))).map Grid.toRows)
private def box12135_3_gram13_run0 : Option (Grid 12) := box12135_3_gram13_run0Rows.map Grid.ofRows
private theorem box12135_3_gram13_run0_eq : (box12135_3_gram12_left.bind (run row12135Orientation.signs 1 0xb087)) = box12135_3_gram13_run0 := by decide +kernel

private theorem box12135_3_gram13_run : box12135_3_gram12_left.bind (run row12135Orientation.signs 1 0xb087) = box12135_3_gram13_run0 :=
  box12135_3_gram13_run0_eq

def box12135_3_gram13 : Tree 12 := .close 1 0xb087
private theorem box12135_3_gram13_checked : box12135_3_gram13.checkToFrom row12135Orientation.signs (fun _ => false) box12135_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box12135_3_gram13_run (by decide +kernel)

private def box12135_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_3_gram12_right.bind (run row12135Orientation.signs 16 0x80b6b076b0846084806440318460431084b964b8b0974086b476608490416480))).map Grid.toRows)
private def box12135_3_gram14_run0 : Option (Grid 12) := box12135_3_gram14_run0Rows.map Grid.ofRows
private theorem box12135_3_gram14_run0_eq : (box12135_3_gram12_right.bind (run row12135Orientation.signs 16 0x80b6b076b0846084806440318460431084b964b8b0974086b476608490416480)) = box12135_3_gram14_run0 := by decide +kernel

private theorem box12135_3_gram14_run : box12135_3_gram12_right.bind (run row12135Orientation.signs 16 0x80b6b076b0846084806440318460431084b964b8b0974086b476608490416480) = box12135_3_gram14_run0 :=
  box12135_3_gram14_run0_eq

def box12135_3_gram14 : Tree 12 := .close 16 0x80b6b076b0846084806440318460431084b964b8b0974086b476608490416480
private theorem box12135_3_gram14_checked : box12135_3_gram14.checkToFrom row12135Orientation.signs (fun _ => false) box12135_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box12135_3_gram14_run (by decide +kernel)

def box12135_3_gram12 : Tree 12 := .split 54 0x64ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674648064ba84b9b476a674648064ba84b9b476a67440316480431064baa674403164804310403143104031431040314310403164ba43ba84b9a6b7b497b387 8 11 (-42245806160886) box12135_3_gram13 box12135_3_gram14
private theorem box12135_3_gram12_checked : box12135_3_gram12.checkToFrom row12135Orientation.signs (fun _ => false) box12135_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box12135_3_gram12_run box12135_3_gram12_left_eq box12135_3_gram12_right_eq box12135_3_gram13_checked box12135_3_gram14_checked

def box12135_3_gram4 : Tree 12 := .split 0 0x0 7 11 (162311038874807) box12135_3_gram5 box12135_3_gram12
private theorem box12135_3_gram4_checked : box12135_3_gram4.checkToFrom row12135Orientation.signs (fun _ => false) box12135_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box12135_3_gram4_run box12135_3_gram4_left_eq box12135_3_gram4_right_eq box12135_3_gram5_checked box12135_3_gram12_checked

def box12135_3_gram2 : Tree 12 := .split 0 0x0 8 11 (-67663347165130) box12135_3_gram3 box12135_3_gram4
private theorem box12135_3_gram2_checked : box12135_3_gram2.checkToFrom row12135Orientation.signs (fun _ => false) box12135_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12135_3_gram2_run box12135_3_gram2_left_eq box12135_3_gram2_right_eq box12135_3_gram3_checked box12135_3_gram4_checked

def box12135_3_gram0 : Tree 12 := .split 16 0x2130321065b8b865a6b865b86497928696b5b385b8659174a853658221303210 7 11 (119356450983370) box12135_3_gram1 box12135_3_gram2
private theorem box12135_3_gram0_checked : box12135_3_gram0.checkToFrom row12135Orientation.signs (fun _ => false) box12135_3_start = true :=
  Tree.checkToFrom_split_eq box12135_3_gram0_run box12135_3_gram0_left_eq box12135_3_gram0_right_eq box12135_3_gram1_checked box12135_3_gram2_checked

def box12135_3 : CoherenceTree 12 := .box box12135_3_gram0

theorem box12135_3_checked : box12135_3.withAngles row12135Pattern row12135Orientation.signs row12135Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12135Pattern) (s := row12135Orientation.signs) (cuts := row12135Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12135_3_gram0)
    box12135_3_start_eq box12135_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
