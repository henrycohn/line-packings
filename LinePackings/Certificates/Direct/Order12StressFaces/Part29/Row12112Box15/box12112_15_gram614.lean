module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_15_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram576_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_15_gram614_run0 : Option (Grid 12) := box12112_15_gram614_run0Rows.map Grid.ofRows
private theorem box12112_15_gram614_run0_eq : (box12112_15_gram576_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_15_gram614_run0 := by decide +kernel

private theorem box12112_15_gram614_run : box12112_15_gram576_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_15_gram614_run0 :=
  box12112_15_gram614_run0_eq

private def box12112_15_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram614_run0 0 0 2 8 (-67952274218334) false).map Grid.toRows)
private def box12112_15_gram614_left : Option (Grid 12) := box12112_15_gram614_leftRows.map Grid.ofRows
private theorem box12112_15_gram614_left_eq : splitChild? row12112Orientation.signs box12112_15_gram614_run0 0 0 2 8 (-67952274218334) false = box12112_15_gram614_left := by decide +kernel

private def box12112_15_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram614_run0 0 0 2 8 (-67952274218334) true).map Grid.toRows)
private def box12112_15_gram614_right : Option (Grid 12) := box12112_15_gram614_rightRows.map Grid.ofRows
private theorem box12112_15_gram614_right_eq : splitChild? row12112Orientation.signs box12112_15_gram614_run0 0 0 2 8 (-67952274218334) true = box12112_15_gram614_right := by decide +kernel

private def box12112_15_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram614_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_15_gram615_run0 : Option (Grid 12) := box12112_15_gram615_run0Rows.map Grid.ofRows
private theorem box12112_15_gram615_run0_eq : (box12112_15_gram614_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_15_gram615_run0 := by decide +kernel

private theorem box12112_15_gram615_run : box12112_15_gram614_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_15_gram615_run0 :=
  box12112_15_gram615_run0_eq

private def box12112_15_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram615_run0 0 0 2 3 (54279916150565) false).map Grid.toRows)
private def box12112_15_gram615_left : Option (Grid 12) := box12112_15_gram615_leftRows.map Grid.ofRows
private theorem box12112_15_gram615_left_eq : splitChild? row12112Orientation.signs box12112_15_gram615_run0 0 0 2 3 (54279916150565) false = box12112_15_gram615_left := by decide +kernel

private def box12112_15_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram615_run0 0 0 2 3 (54279916150565) true).map Grid.toRows)
private def box12112_15_gram615_right : Option (Grid 12) := box12112_15_gram615_rightRows.map Grid.ofRows
private theorem box12112_15_gram615_right_eq : splitChild? row12112Orientation.signs box12112_15_gram615_run0 0 0 2 3 (54279916150565) true = box12112_15_gram615_right := by decide +kernel

private def box12112_15_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram615_left.bind (run row12112Orientation.signs 19 0x32b6b273b372b3627283b2637263b38772857683b8737563b362863282657683b26386326532))).map Grid.toRows)
private def box12112_15_gram616_run0 : Option (Grid 12) := box12112_15_gram616_run0Rows.map Grid.ofRows
private theorem box12112_15_gram616_run0_eq : (box12112_15_gram615_left.bind (run row12112Orientation.signs 19 0x32b6b273b372b3627283b2637263b38772857683b8737563b362863282657683b26386326532)) = box12112_15_gram616_run0 := by decide +kernel

private theorem box12112_15_gram616_run : box12112_15_gram615_left.bind (run row12112Orientation.signs 19 0x32b6b273b372b3627283b2637263b38772857683b8737563b362863282657683b26386326532) = box12112_15_gram616_run0 :=
  box12112_15_gram616_run0_eq

def box12112_15_gram616 : Tree 12 := .close 19 0x32b6b273b372b3627283b2637263b38772857683b8737563b362863282657683b26386326532
private theorem box12112_15_gram616_checked : box12112_15_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram615_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram616_run (by decide +kernel)

private def box12112_15_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram615_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_15_gram617_run0 : Option (Grid 12) := box12112_15_gram617_run0Rows.map Grid.ofRows
private theorem box12112_15_gram617_run0_eq : (box12112_15_gram615_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_15_gram617_run0 := by decide +kernel

private theorem box12112_15_gram617_run : box12112_15_gram615_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_15_gram617_run0 :=
  box12112_15_gram617_run0_eq

private def box12112_15_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram617_run0 0 0 3 6 (87226717654262) false).map Grid.toRows)
private def box12112_15_gram617_left : Option (Grid 12) := box12112_15_gram617_leftRows.map Grid.ofRows
private theorem box12112_15_gram617_left_eq : splitChild? row12112Orientation.signs box12112_15_gram617_run0 0 0 3 6 (87226717654262) false = box12112_15_gram617_left := by decide +kernel

private def box12112_15_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram617_run0 0 0 3 6 (87226717654262) true).map Grid.toRows)
private def box12112_15_gram617_right : Option (Grid 12) := box12112_15_gram617_rightRows.map Grid.ofRows
private theorem box12112_15_gram617_right_eq : splitChild? row12112Orientation.signs box12112_15_gram617_run0 0 0 3 6 (87226717654262) true = box12112_15_gram617_right := by decide +kernel

private def box12112_15_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram617_left.bind (run row12112Orientation.signs 5 0x72637683516265326132))).map Grid.toRows)
private def box12112_15_gram618_run0 : Option (Grid 12) := box12112_15_gram618_run0Rows.map Grid.ofRows
private theorem box12112_15_gram618_run0_eq : (box12112_15_gram617_left.bind (run row12112Orientation.signs 5 0x72637683516265326132)) = box12112_15_gram618_run0 := by decide +kernel

private theorem box12112_15_gram618_run : box12112_15_gram617_left.bind (run row12112Orientation.signs 5 0x72637683516265326132) = box12112_15_gram618_run0 :=
  box12112_15_gram618_run0_eq

private def box12112_15_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram618_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram618_left : Option (Grid 12) := box12112_15_gram618_leftRows.map Grid.ofRows
private theorem box12112_15_gram618_left_eq : splitChild? row12112Orientation.signs box12112_15_gram618_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram618_left := by decide +kernel

private def box12112_15_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram618_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram618_right : Option (Grid 12) := box12112_15_gram618_rightRows.map Grid.ofRows
private theorem box12112_15_gram618_right_eq : splitChild? row12112Orientation.signs box12112_15_gram618_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram618_right := by decide +kernel

private def box12112_15_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram618_left.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_15_gram619_run0 : Option (Grid 12) := box12112_15_gram619_run0Rows.map Grid.ofRows
private theorem box12112_15_gram619_run0_eq : (box12112_15_gram618_left.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_15_gram619_run0 := by decide +kernel

private theorem box12112_15_gram619_run : box12112_15_gram618_left.bind (run row12112Orientation.signs 2 0x91727285) = box12112_15_gram619_run0 :=
  box12112_15_gram619_run0_eq

private def box12112_15_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram619_run0 0 0 2 3 (70575586479287) false).map Grid.toRows)
private def box12112_15_gram619_left : Option (Grid 12) := box12112_15_gram619_leftRows.map Grid.ofRows
private theorem box12112_15_gram619_left_eq : splitChild? row12112Orientation.signs box12112_15_gram619_run0 0 0 2 3 (70575586479287) false = box12112_15_gram619_left := by decide +kernel

private def box12112_15_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram619_run0 0 0 2 3 (70575586479287) true).map Grid.toRows)
private def box12112_15_gram619_right : Option (Grid 12) := box12112_15_gram619_rightRows.map Grid.ofRows
private theorem box12112_15_gram619_right_eq : splitChild? row12112Orientation.signs box12112_15_gram619_run0 0 0 2 3 (70575586479287) true = box12112_15_gram619_right := by decide +kernel

private def box12112_15_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram619_left.bind (run row12112Orientation.signs 4 0x8362865286326532))).map Grid.toRows)
private def box12112_15_gram620_run0 : Option (Grid 12) := box12112_15_gram620_run0Rows.map Grid.ofRows
private theorem box12112_15_gram620_run0_eq : (box12112_15_gram619_left.bind (run row12112Orientation.signs 4 0x8362865286326532)) = box12112_15_gram620_run0 := by decide +kernel

private theorem box12112_15_gram620_run : box12112_15_gram619_left.bind (run row12112Orientation.signs 4 0x8362865286326532) = box12112_15_gram620_run0 :=
  box12112_15_gram620_run0_eq

def box12112_15_gram620 : Tree 12 := .close 4 0x8362865286326532
private theorem box12112_15_gram620_checked : box12112_15_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram619_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram620_run (by decide +kernel)

private def box12112_15_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram619_right.bind (run row12112Orientation.signs 10 0x42109271b16072857563b0639162603292712130))).map Grid.toRows)
private def box12112_15_gram621_run0 : Option (Grid 12) := box12112_15_gram621_run0Rows.map Grid.ofRows
private theorem box12112_15_gram621_run0_eq : (box12112_15_gram619_right.bind (run row12112Orientation.signs 10 0x42109271b16072857563b0639162603292712130)) = box12112_15_gram621_run0 := by decide +kernel

private theorem box12112_15_gram621_run : box12112_15_gram619_right.bind (run row12112Orientation.signs 10 0x42109271b16072857563b0639162603292712130) = box12112_15_gram621_run0 :=
  box12112_15_gram621_run0_eq

private def box12112_15_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram621_run0 0 0 3 6 (75275052380290) false).map Grid.toRows)
private def box12112_15_gram621_left : Option (Grid 12) := box12112_15_gram621_leftRows.map Grid.ofRows
private theorem box12112_15_gram621_left_eq : splitChild? row12112Orientation.signs box12112_15_gram621_run0 0 0 3 6 (75275052380290) false = box12112_15_gram621_left := by decide +kernel

private def box12112_15_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram621_run0 0 0 3 6 (75275052380290) true).map Grid.toRows)
private def box12112_15_gram621_right : Option (Grid 12) := box12112_15_gram621_rightRows.map Grid.ofRows
private theorem box12112_15_gram621_right_eq : splitChild? row12112Orientation.signs box12112_15_gram621_run0 0 0 3 6 (75275052380290) true = box12112_15_gram621_right := by decide +kernel

private def box12112_15_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram621_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372421040317285756372634391a1947683b26381639362916265326132))).map Grid.toRows)
private def box12112_15_gram622_run0 : Option (Grid 12) := box12112_15_gram622_run0Rows.map Grid.ofRows
private theorem box12112_15_gram622_run0_eq : (box12112_15_gram621_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372421040317285756372634391a1947683b26381639362916265326132)) = box12112_15_gram622_run0 := by decide +kernel

private theorem box12112_15_gram622_run : box12112_15_gram621_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372421040317285756372634391a1947683b26381639362916265326132) = box12112_15_gram622_run0 :=
  box12112_15_gram622_run0_eq

private def box12112_15_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram622_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram622_left : Option (Grid 12) := box12112_15_gram622_leftRows.map Grid.ofRows
private theorem box12112_15_gram622_left_eq : splitChild? row12112Orientation.signs box12112_15_gram622_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram622_left := by decide +kernel

private def box12112_15_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram622_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram622_right : Option (Grid 12) := box12112_15_gram622_rightRows.map Grid.ofRows
private theorem box12112_15_gram622_right_eq : splitChild? row12112Orientation.signs box12112_15_gram622_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram622_right := by decide +kernel

private def box12112_15_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram622_left.bind (run row12112Orientation.signs 26 0x21b7b1a4b263b372a152b432a2b14391b321b1a5b563b263b372b17293627132927172837183b263b37281526532513272855382))).map Grid.toRows)
private def box12112_15_gram623_run0 : Option (Grid 12) := box12112_15_gram623_run0Rows.map Grid.ofRows
private theorem box12112_15_gram623_run0_eq : (box12112_15_gram622_left.bind (run row12112Orientation.signs 26 0x21b7b1a4b263b372a152b432a2b14391b321b1a5b563b263b372b17293627132927172837183b263b37281526532513272855382)) = box12112_15_gram623_run0 := by decide +kernel

private theorem box12112_15_gram623_run : box12112_15_gram622_left.bind (run row12112Orientation.signs 26 0x21b7b1a4b263b372a152b432a2b14391b321b1a5b563b263b372b17293627132927172837183b263b37281526532513272855382) = box12112_15_gram623_run0 :=
  box12112_15_gram623_run0_eq

def box12112_15_gram623 : Tree 12 := .close 26 0x21b7b1a4b263b372a152b432a2b14391b321b1a5b563b263b372b17293627132927172837183b263b37281526532513272855382
private theorem box12112_15_gram623_checked : box12112_15_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram622_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram623_run (by decide +kernel)

private def box12112_15_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram622_right.bind (run row12112Orientation.signs 15 0x71b6b1a5768371836183b56381636382538261825182b372b17286528132))).map Grid.toRows)
private def box12112_15_gram624_run0 : Option (Grid 12) := box12112_15_gram624_run0Rows.map Grid.ofRows
private theorem box12112_15_gram624_run0_eq : (box12112_15_gram622_right.bind (run row12112Orientation.signs 15 0x71b6b1a5768371836183b56381636382538261825182b372b17286528132)) = box12112_15_gram624_run0 := by decide +kernel

private theorem box12112_15_gram624_run : box12112_15_gram622_right.bind (run row12112Orientation.signs 15 0x71b6b1a5768371836183b56381636382538261825182b372b17286528132) = box12112_15_gram624_run0 :=
  box12112_15_gram624_run0_eq

def box12112_15_gram624 : Tree 12 := .close 15 0x71b6b1a5768371836183b56381636382538261825182b372b17286528132
private theorem box12112_15_gram624_checked : box12112_15_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram622_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram624_run (by decide +kernel)

def box12112_15_gram622 : Tree 12 := .split 18 0xb263b372b263b372421040317285756372634391a1947683b26381639362916265326132 2 8 (-102650048262245) box12112_15_gram623 box12112_15_gram624
private theorem box12112_15_gram622_checked : box12112_15_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram621_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram622_run box12112_15_gram622_left_eq box12112_15_gram622_right_eq box12112_15_gram623_checked box12112_15_gram624_checked

private def box12112_15_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram621_right.bind (run row12112Orientation.signs 32 0xb241b42142304296b1a4b172b432432164304296b263b3724031432164304210b263b3724031432172857563b2637263b37243917285a19476837563b263726393629162653261326032))).map Grid.toRows)
private def box12112_15_gram625_run0 : Option (Grid 12) := box12112_15_gram625_run0Rows.map Grid.ofRows
private theorem box12112_15_gram625_run0_eq : (box12112_15_gram621_right.bind (run row12112Orientation.signs 32 0xb241b42142304296b1a4b172b432432164304296b263b3724031432164304210b263b3724031432172857563b2637263b37243917285a19476837563b263726393629162653261326032)) = box12112_15_gram625_run0 := by decide +kernel

private def box12112_15_gram625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram625_run0.bind (run row12112Orientation.signs 5 0xb241b42142304296b1a4))).map Grid.toRows)
private def box12112_15_gram625_run32 : Option (Grid 12) := box12112_15_gram625_run32Rows.map Grid.ofRows
private theorem box12112_15_gram625_run32_eq : (box12112_15_gram625_run0.bind (run row12112Orientation.signs 5 0xb241b42142304296b1a4)) = box12112_15_gram625_run32 := by decide +kernel

private theorem box12112_15_gram625_run : box12112_15_gram621_right.bind (run row12112Orientation.signs 37 0xb241b42142304296b1a4b172b432432164304296b263b3724031432164304210b263b3724031432172857563b2637263b37243917285a19476837563b263726393629162653261326032) = box12112_15_gram625_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb241b42142304296b1a4b172b432432164304296b263b3724031432164304210b263b3724031432172857563b2637263b37243917285a19476837563b263726393629162653261326032 box12112_15_gram625_run0_eq (box12112_15_gram625_run32_eq)

def box12112_15_gram625 : Tree 12 := .close 37 0xb241b42142304296b1a4b172b432432164304296b263b3724031432164304210b263b3724031432172857563b2637263b37243917285a19476837563b263726393629162653261326032
private theorem box12112_15_gram625_checked : box12112_15_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram621_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram625_run (by decide +kernel)

def box12112_15_gram621 : Tree 12 := .split 10 0x42109271b16072857563b0639162603292712130 3 6 (75275052380290) box12112_15_gram622 box12112_15_gram625
private theorem box12112_15_gram621_checked : box12112_15_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram619_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram621_run box12112_15_gram621_left_eq box12112_15_gram621_right_eq box12112_15_gram622_checked box12112_15_gram625_checked

def box12112_15_gram619 : Tree 12 := .split 2 0x91727285 2 3 (70575586479287) box12112_15_gram620 box12112_15_gram621
private theorem box12112_15_gram619_checked : box12112_15_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram618_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram619_run box12112_15_gram619_left_eq box12112_15_gram619_right_eq box12112_15_gram620_checked box12112_15_gram621_checked

private def box12112_15_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram618_right.bind (run row12112Orientation.signs 3 0x836286528632))).map Grid.toRows)
private def box12112_15_gram626_run0 : Option (Grid 12) := box12112_15_gram626_run0Rows.map Grid.ofRows
private theorem box12112_15_gram626_run0_eq : (box12112_15_gram618_right.bind (run row12112Orientation.signs 3 0x836286528632)) = box12112_15_gram626_run0 := by decide +kernel

private theorem box12112_15_gram626_run : box12112_15_gram618_right.bind (run row12112Orientation.signs 3 0x836286528632) = box12112_15_gram626_run0 :=
  box12112_15_gram626_run0_eq

def box12112_15_gram626 : Tree 12 := .close 3 0x836286528632
private theorem box12112_15_gram626_checked : box12112_15_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram618_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram626_run (by decide +kernel)

def box12112_15_gram618 : Tree 12 := .split 5 0x72637683516265326132 2 8 (-91084123580941) box12112_15_gram619 box12112_15_gram626
private theorem box12112_15_gram618_checked : box12112_15_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram617_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram618_run box12112_15_gram618_left_eq box12112_15_gram618_right_eq box12112_15_gram619_checked box12112_15_gram626_checked

private def box12112_15_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram617_right.bind (run row12112Orientation.signs 9 0xb12051207683b06350638652653261326032))).map Grid.toRows)
private def box12112_15_gram627_run0 : Option (Grid 12) := box12112_15_gram627_run0Rows.map Grid.ofRows
private theorem box12112_15_gram627_run0_eq : (box12112_15_gram617_right.bind (run row12112Orientation.signs 9 0xb12051207683b06350638652653261326032)) = box12112_15_gram627_run0 := by decide +kernel

private theorem box12112_15_gram627_run : box12112_15_gram617_right.bind (run row12112Orientation.signs 9 0xb12051207683b06350638652653261326032) = box12112_15_gram627_run0 :=
  box12112_15_gram627_run0_eq

private def box12112_15_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram627_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram627_left : Option (Grid 12) := box12112_15_gram627_leftRows.map Grid.ofRows
private theorem box12112_15_gram627_left_eq : splitChild? row12112Orientation.signs box12112_15_gram627_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram627_left := by decide +kernel

private def box12112_15_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram627_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram627_right : Option (Grid 12) := box12112_15_gram627_rightRows.map Grid.ofRows
private theorem box12112_15_gram627_right_eq : splitChild? row12112Orientation.signs box12112_15_gram627_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram627_right := by decide +kernel

private theorem box12112_15_gram628_run : box12112_15_gram627_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram627_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram627_left

private def box12112_15_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram627_left 0 0 2 3 (70575586479287) false).map Grid.toRows)
private def box12112_15_gram628_left : Option (Grid 12) := box12112_15_gram628_leftRows.map Grid.ofRows
private theorem box12112_15_gram628_left_eq : splitChild? row12112Orientation.signs box12112_15_gram627_left 0 0 2 3 (70575586479287) false = box12112_15_gram628_left := by decide +kernel

private def box12112_15_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram627_left 0 0 2 3 (70575586479287) true).map Grid.toRows)
private def box12112_15_gram628_right : Option (Grid 12) := box12112_15_gram628_rightRows.map Grid.ofRows
private theorem box12112_15_gram628_right_eq : splitChild? row12112Orientation.signs box12112_15_gram627_left 0 0 2 3 (70575586479287) true = box12112_15_gram628_right := by decide +kernel

private def box12112_15_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram628_left.bind (run row12112Orientation.signs 7 0x1083816280628152863251326032))).map Grid.toRows)
private def box12112_15_gram629_run0 : Option (Grid 12) := box12112_15_gram629_run0Rows.map Grid.ofRows
private theorem box12112_15_gram629_run0_eq : (box12112_15_gram628_left.bind (run row12112Orientation.signs 7 0x1083816280628152863251326032)) = box12112_15_gram629_run0 := by decide +kernel

private theorem box12112_15_gram629_run : box12112_15_gram628_left.bind (run row12112Orientation.signs 7 0x1083816280628152863251326032) = box12112_15_gram629_run0 :=
  box12112_15_gram629_run0_eq

def box12112_15_gram629 : Tree 12 := .close 7 0x1083816280628152863251326032
private theorem box12112_15_gram629_checked : box12112_15_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram628_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram629_run (by decide +kernel)

private def box12112_15_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram628_right.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b263b372b263b372728592717521421072857563b263726351322130))).map Grid.toRows)
private def box12112_15_gram630_run0 : Option (Grid 12) := box12112_15_gram630_run0Rows.map Grid.ofRows
private theorem box12112_15_gram630_run0_eq : (box12112_15_gram628_right.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b263b372b263b372728592717521421072857563b263726351322130)) = box12112_15_gram630_run0 := by decide +kernel

private theorem box12112_15_gram630_run : box12112_15_gram628_right.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b263b372b263b372728592717521421072857563b263726351322130) = box12112_15_gram630_run0 :=
  box12112_15_gram630_run0_eq

private def box12112_15_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram630_run0 0 0 3 6 (99178382928233) false).map Grid.toRows)
private def box12112_15_gram630_left : Option (Grid 12) := box12112_15_gram630_leftRows.map Grid.ofRows
private theorem box12112_15_gram630_left_eq : splitChild? row12112Orientation.signs box12112_15_gram630_run0 0 0 3 6 (99178382928233) false = box12112_15_gram630_left := by decide +kernel

private def box12112_15_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram630_run0 0 0 3 6 (99178382928233) true).map Grid.toRows)
private def box12112_15_gram630_right : Option (Grid 12) := box12112_15_gram630_rightRows.map Grid.ofRows
private theorem box12112_15_gram630_right_eq : splitChild? row12112Orientation.signs box12112_15_gram630_run0 0 0 3 6 (99178382928233) true = box12112_15_gram630_right := by decide +kernel

private def box12112_15_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram630_left.bind (run row12112Orientation.signs 32 0xb241b4214296b1a4b263b453b372b172a152645142514321421054baa2b8a8b5b873b563b263b372b362b4324031432172857563b2637263b372b3624391728576837563b2637263b372b3629362916265326132))).map Grid.toRows)
private def box12112_15_gram631_run0 : Option (Grid 12) := box12112_15_gram631_run0Rows.map Grid.ofRows
private theorem box12112_15_gram631_run0_eq : (box12112_15_gram630_left.bind (run row12112Orientation.signs 32 0xb241b4214296b1a4b263b453b372b172a152645142514321421054baa2b8a8b5b873b563b263b372b362b4324031432172857563b2637263b372b3624391728576837563b2637263b372b3629362916265326132)) = box12112_15_gram631_run0 := by decide +kernel

private def box12112_15_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram631_run0.bind (run row12112Orientation.signs 10 0xb241b4214296b1a4b263b453b372b172a1526451))).map Grid.toRows)
private def box12112_15_gram631_run32 : Option (Grid 12) := box12112_15_gram631_run32Rows.map Grid.ofRows
private theorem box12112_15_gram631_run32_eq : (box12112_15_gram631_run0.bind (run row12112Orientation.signs 10 0xb241b4214296b1a4b263b453b372b172a1526451)) = box12112_15_gram631_run32 := by decide +kernel

private theorem box12112_15_gram631_run : box12112_15_gram630_left.bind (run row12112Orientation.signs 42 0xb241b4214296b1a4b263b453b372b172a152645142514321421054baa2b8a8b5b873b563b263b372b362b4324031432172857563b2637263b372b3624391728576837563b2637263b372b3629362916265326132) = box12112_15_gram631_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb241b4214296b1a4b263b453b372b172a152645142514321421054baa2b8a8b5b873b563b263b372b362b4324031432172857563b2637263b372b3624391728576837563b2637263b372b3629362916265326132 box12112_15_gram631_run0_eq (box12112_15_gram631_run32_eq)

def box12112_15_gram631 : Tree 12 := .close 42 0xb241b4214296b1a4b263b453b372b172a152645142514321421054baa2b8a8b5b873b563b263b372b362b4324031432172857563b2637263b372b3624391728576837563b2637263b372b3629362916265326132
private theorem box12112_15_gram631_checked : box12112_15_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram630_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram631_run (by decide +kernel)

private def box12112_15_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram630_right.bind (run row12112Orientation.signs 27 0xb1a4a194a982b172a152b43292714321a2b8a8b572b3b873b563b263b372b362439172857563b2637263b372b3629362916265326132))).map Grid.toRows)
private def box12112_15_gram632_run0 : Option (Grid 12) := box12112_15_gram632_run0Rows.map Grid.ofRows
private theorem box12112_15_gram632_run0_eq : (box12112_15_gram630_right.bind (run row12112Orientation.signs 27 0xb1a4a194a982b172a152b43292714321a2b8a8b572b3b873b563b263b372b362439172857563b2637263b372b3629362916265326132)) = box12112_15_gram632_run0 := by decide +kernel

private theorem box12112_15_gram632_run : box12112_15_gram630_right.bind (run row12112Orientation.signs 27 0xb1a4a194a982b172a152b43292714321a2b8a8b572b3b873b563b263b372b362439172857563b2637263b372b3629362916265326132) = box12112_15_gram632_run0 :=
  box12112_15_gram632_run0_eq

def box12112_15_gram632 : Tree 12 := .close 27 0xb1a4a194a982b172a152b43292714321a2b8a8b572b3b873b563b263b372b362439172857563b2637263b372b3629362916265326132
private theorem box12112_15_gram632_checked : box12112_15_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram630_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram632_run (by decide +kernel)

def box12112_15_gram630 : Tree 12 := .split 19 0xb263b372b362b263b372b263b372b263b372728592717521421072857563b263726351322130 3 6 (99178382928233) box12112_15_gram631 box12112_15_gram632
private theorem box12112_15_gram630_checked : box12112_15_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram628_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram630_run box12112_15_gram630_left_eq box12112_15_gram630_right_eq box12112_15_gram631_checked box12112_15_gram632_checked

def box12112_15_gram628 : Tree 12 := .split 0 0x0 2 3 (70575586479287) box12112_15_gram629 box12112_15_gram630
private theorem box12112_15_gram628_checked : box12112_15_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram627_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram628_run box12112_15_gram628_left_eq box12112_15_gram628_right_eq box12112_15_gram629_checked box12112_15_gram630_checked

private def box12112_15_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram627_right.bind (run row12112Orientation.signs 3 0x218381628632))).map Grid.toRows)
private def box12112_15_gram633_run0 : Option (Grid 12) := box12112_15_gram633_run0Rows.map Grid.ofRows
private theorem box12112_15_gram633_run0_eq : (box12112_15_gram627_right.bind (run row12112Orientation.signs 3 0x218381628632)) = box12112_15_gram633_run0 := by decide +kernel

private theorem box12112_15_gram633_run : box12112_15_gram627_right.bind (run row12112Orientation.signs 3 0x218381628632) = box12112_15_gram633_run0 :=
  box12112_15_gram633_run0_eq

def box12112_15_gram633 : Tree 12 := .close 3 0x218381628632
private theorem box12112_15_gram633_checked : box12112_15_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram627_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram633_run (by decide +kernel)

def box12112_15_gram627 : Tree 12 := .split 9 0xb12051207683b06350638652653261326032 2 8 (-91084123580941) box12112_15_gram628 box12112_15_gram633
private theorem box12112_15_gram627_checked : box12112_15_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram617_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram627_run box12112_15_gram627_left_eq box12112_15_gram627_right_eq box12112_15_gram628_checked box12112_15_gram633_checked

def box12112_15_gram617 : Tree 12 := .split 1 0x2130 3 6 (87226717654262) box12112_15_gram618 box12112_15_gram627
private theorem box12112_15_gram617_checked : box12112_15_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram615_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram617_run box12112_15_gram617_left_eq box12112_15_gram617_right_eq box12112_15_gram618_checked box12112_15_gram627_checked

def box12112_15_gram615 : Tree 12 := .split 1 0x6582 2 3 (54279916150565) box12112_15_gram616 box12112_15_gram617
private theorem box12112_15_gram615_checked : box12112_15_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram614_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram615_run box12112_15_gram615_left_eq box12112_15_gram615_right_eq box12112_15_gram616_checked box12112_15_gram617_checked

private def box12112_15_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram614_right.bind (run row12112Orientation.signs 2 0x72856582))).map Grid.toRows)
private def box12112_15_gram634_run0 : Option (Grid 12) := box12112_15_gram634_run0Rows.map Grid.ofRows
private theorem box12112_15_gram634_run0_eq : (box12112_15_gram614_right.bind (run row12112Orientation.signs 2 0x72856582)) = box12112_15_gram634_run0 := by decide +kernel

private theorem box12112_15_gram634_run : box12112_15_gram614_right.bind (run row12112Orientation.signs 2 0x72856582) = box12112_15_gram634_run0 :=
  box12112_15_gram634_run0_eq

private def box12112_15_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram634_run0 0 0 2 3 (54279916150565) false).map Grid.toRows)
private def box12112_15_gram634_left : Option (Grid 12) := box12112_15_gram634_leftRows.map Grid.ofRows
private theorem box12112_15_gram634_left_eq : splitChild? row12112Orientation.signs box12112_15_gram634_run0 0 0 2 3 (54279916150565) false = box12112_15_gram634_left := by decide +kernel

private def box12112_15_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram634_run0 0 0 2 3 (54279916150565) true).map Grid.toRows)
private def box12112_15_gram634_right : Option (Grid 12) := box12112_15_gram634_rightRows.map Grid.ofRows
private theorem box12112_15_gram634_right_eq : splitChild? row12112Orientation.signs box12112_15_gram634_run0 0 0 2 3 (54279916150565) true = box12112_15_gram634_right := by decide +kernel

private def box12112_15_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram634_left.bind (run row12112Orientation.signs 11 0x72838273726376826352862072636582635286326032))).map Grid.toRows)
private def box12112_15_gram635_run0 : Option (Grid 12) := box12112_15_gram635_run0Rows.map Grid.ofRows
private theorem box12112_15_gram635_run0_eq : (box12112_15_gram634_left.bind (run row12112Orientation.signs 11 0x72838273726376826352862072636582635286326032)) = box12112_15_gram635_run0 := by decide +kernel

private theorem box12112_15_gram635_run : box12112_15_gram634_left.bind (run row12112Orientation.signs 11 0x72838273726376826352862072636582635286326032) = box12112_15_gram635_run0 :=
  box12112_15_gram635_run0_eq

def box12112_15_gram635 : Tree 12 := .close 11 0x72838273726376826352862072636582635286326032
private theorem box12112_15_gram635_checked : box12112_15_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram634_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram635_run (by decide +kernel)

private def box12112_15_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram634_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130))).map Grid.toRows)
private def box12112_15_gram636_run0 : Option (Grid 12) := box12112_15_gram636_run0Rows.map Grid.ofRows
private theorem box12112_15_gram636_run0_eq : (box12112_15_gram634_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130)) = box12112_15_gram636_run0 := by decide +kernel

private theorem box12112_15_gram636_run : box12112_15_gram634_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130) = box12112_15_gram636_run0 :=
  box12112_15_gram636_run0_eq

def box12112_15_gram636 : Tree 12 := .close 8 0x10838163618280628132613260322130
private theorem box12112_15_gram636_checked : box12112_15_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram634_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram636_run (by decide +kernel)

def box12112_15_gram634 : Tree 12 := .split 2 0x72856582 2 3 (54279916150565) box12112_15_gram635 box12112_15_gram636
private theorem box12112_15_gram634_checked : box12112_15_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram614_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram634_run box12112_15_gram634_left_eq box12112_15_gram634_right_eq box12112_15_gram635_checked box12112_15_gram636_checked

def box12112_15_gram614 : Tree 12 := .split 2 0x61308673 2 8 (-67952274218334) box12112_15_gram615 box12112_15_gram634
theorem box12112_15_gram614_checked : box12112_15_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram576_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram614_run box12112_15_gram614_left_eq box12112_15_gram614_right_eq box12112_15_gram615_checked box12112_15_gram634_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
