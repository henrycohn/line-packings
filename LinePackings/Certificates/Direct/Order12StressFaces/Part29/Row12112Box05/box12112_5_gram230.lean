module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_5_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram190_right.bind (run row12112Orientation.signs 2 0x65326130))).map Grid.toRows)
private def box12112_5_gram230_run0 : Option (Grid 12) := box12112_5_gram230_run0Rows.map Grid.ofRows
private theorem box12112_5_gram230_run0_eq : (box12112_5_gram190_right.bind (run row12112Orientation.signs 2 0x65326130)) = box12112_5_gram230_run0 := by decide +kernel

private theorem box12112_5_gram230_run : box12112_5_gram190_right.bind (run row12112Orientation.signs 2 0x65326130) = box12112_5_gram230_run0 :=
  box12112_5_gram230_run0_eq

private def box12112_5_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram230_run0 0 0 2 8 (-63442039038289) false).map Grid.toRows)
private def box12112_5_gram230_left : Option (Grid 12) := box12112_5_gram230_leftRows.map Grid.ofRows
private theorem box12112_5_gram230_left_eq : splitChild? row12112Orientation.signs box12112_5_gram230_run0 0 0 2 8 (-63442039038289) false = box12112_5_gram230_left := by decide +kernel

private def box12112_5_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram230_run0 0 0 2 8 (-63442039038289) true).map Grid.toRows)
private def box12112_5_gram230_right : Option (Grid 12) := box12112_5_gram230_rightRows.map Grid.ofRows
private theorem box12112_5_gram230_right_eq : splitChild? row12112Orientation.signs box12112_5_gram230_run0 0 0 2 8 (-63442039038289) true = box12112_5_gram230_right := by decide +kernel

private theorem box12112_5_gram231_run : box12112_5_gram230_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram230_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram230_left

private def box12112_5_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram230_left 0 0 2 3 (49472263744079) false).map Grid.toRows)
private def box12112_5_gram231_left : Option (Grid 12) := box12112_5_gram231_leftRows.map Grid.ofRows
private theorem box12112_5_gram231_left_eq : splitChild? row12112Orientation.signs box12112_5_gram230_left 0 0 2 3 (49472263744079) false = box12112_5_gram231_left := by decide +kernel

private def box12112_5_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram230_left 0 0 2 3 (49472263744079) true).map Grid.toRows)
private def box12112_5_gram231_right : Option (Grid 12) := box12112_5_gram231_rightRows.map Grid.ofRows
private theorem box12112_5_gram231_right_eq : splitChild? row12112Orientation.signs box12112_5_gram230_left 0 0 2 3 (49472263744079) true = box12112_5_gram231_right := by decide +kernel

private def box12112_5_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram231_left.bind (run row12112Orientation.signs 3 0x863286526532))).map Grid.toRows)
private def box12112_5_gram232_run0 : Option (Grid 12) := box12112_5_gram232_run0Rows.map Grid.ofRows
private theorem box12112_5_gram232_run0_eq : (box12112_5_gram231_left.bind (run row12112Orientation.signs 3 0x863286526532)) = box12112_5_gram232_run0 := by decide +kernel

private theorem box12112_5_gram232_run : box12112_5_gram231_left.bind (run row12112Orientation.signs 3 0x863286526532) = box12112_5_gram232_run0 :=
  box12112_5_gram232_run0_eq

private def box12112_5_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram232_run0 0 0 3 6 (-12724333488769) false).map Grid.toRows)
private def box12112_5_gram232_left : Option (Grid 12) := box12112_5_gram232_leftRows.map Grid.ofRows
private theorem box12112_5_gram232_left_eq : splitChild? row12112Orientation.signs box12112_5_gram232_run0 0 0 3 6 (-12724333488769) false = box12112_5_gram232_left := by decide +kernel

private def box12112_5_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram232_run0 0 0 3 6 (-12724333488769) true).map Grid.toRows)
private def box12112_5_gram232_right : Option (Grid 12) := box12112_5_gram232_rightRows.map Grid.ofRows
private theorem box12112_5_gram232_right_eq : splitChild? row12112Orientation.signs box12112_5_gram232_run0 0 0 3 6 (-12724333488769) true = box12112_5_gram232_right := by decide +kernel

private def box12112_5_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram232_left.bind (run row12112Orientation.signs 10 0x63b77683863263b7768363b77683863263b77683))).map Grid.toRows)
private def box12112_5_gram233_run0 : Option (Grid 12) := box12112_5_gram233_run0Rows.map Grid.ofRows
private theorem box12112_5_gram233_run0_eq : (box12112_5_gram232_left.bind (run row12112Orientation.signs 10 0x63b77683863263b7768363b77683863263b77683)) = box12112_5_gram233_run0 := by decide +kernel

private theorem box12112_5_gram233_run : box12112_5_gram232_left.bind (run row12112Orientation.signs 10 0x63b77683863263b7768363b77683863263b77683) = box12112_5_gram233_run0 :=
  box12112_5_gram233_run0_eq

def box12112_5_gram233 : Tree 12 := .close 10 0x63b77683863263b7768363b77683863263b77683
private theorem box12112_5_gram233_checked : box12112_5_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram232_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram233_run (by decide +kernel)

private def box12112_5_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram232_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632))).map Grid.toRows)
private def box12112_5_gram234_run0 : Option (Grid 12) := box12112_5_gram234_run0Rows.map Grid.ofRows
private theorem box12112_5_gram234_run0_eq : (box12112_5_gram232_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632)) = box12112_5_gram234_run0 := by decide +kernel

private theorem box12112_5_gram234_run : box12112_5_gram232_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632) = box12112_5_gram234_run0 :=
  box12112_5_gram234_run0_eq

def box12112_5_gram234 : Tree 12 := .close 6 0x63b77683863263b776838632
private theorem box12112_5_gram234_checked : box12112_5_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram232_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram234_run (by decide +kernel)

def box12112_5_gram232 : Tree 12 := .split 3 0x863286526532 3 6 (-12724333488769) box12112_5_gram233 box12112_5_gram234
private theorem box12112_5_gram232_checked : box12112_5_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram231_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram232_run box12112_5_gram232_left_eq box12112_5_gram232_right_eq box12112_5_gram233_checked box12112_5_gram234_checked

private def box12112_5_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram231_right.bind (run row12112Orientation.signs 4 0x5120506360322130))).map Grid.toRows)
private def box12112_5_gram235_run0 : Option (Grid 12) := box12112_5_gram235_run0Rows.map Grid.ofRows
private theorem box12112_5_gram235_run0_eq : (box12112_5_gram231_right.bind (run row12112Orientation.signs 4 0x5120506360322130)) = box12112_5_gram235_run0 := by decide +kernel

private theorem box12112_5_gram235_run : box12112_5_gram231_right.bind (run row12112Orientation.signs 4 0x5120506360322130) = box12112_5_gram235_run0 :=
  box12112_5_gram235_run0_eq

private def box12112_5_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram235_run0 0 0 3 6 (-12724333488769) false).map Grid.toRows)
private def box12112_5_gram235_left : Option (Grid 12) := box12112_5_gram235_leftRows.map Grid.ofRows
private theorem box12112_5_gram235_left_eq : splitChild? row12112Orientation.signs box12112_5_gram235_run0 0 0 3 6 (-12724333488769) false = box12112_5_gram235_left := by decide +kernel

private def box12112_5_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram235_run0 0 0 3 6 (-12724333488769) true).map Grid.toRows)
private def box12112_5_gram235_right : Option (Grid 12) := box12112_5_gram235_rightRows.map Grid.ofRows
private theorem box12112_5_gram235_right_eq : splitChild? row12112Orientation.signs box12112_5_gram235_run0 0 0 3 6 (-12724333488769) true = box12112_5_gram235_right := by decide +kernel

private def box12112_5_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram235_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_5_gram236_run0 : Option (Grid 12) := box12112_5_gram236_run0Rows.map Grid.ofRows
private theorem box12112_5_gram236_run0_eq : (box12112_5_gram235_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_5_gram236_run0 := by decide +kernel

private theorem box12112_5_gram236_run : box12112_5_gram235_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_5_gram236_run0 :=
  box12112_5_gram236_run0_eq

private def box12112_5_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram236_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram236_left : Option (Grid 12) := box12112_5_gram236_leftRows.map Grid.ofRows
private theorem box12112_5_gram236_left_eq : splitChild? row12112Orientation.signs box12112_5_gram236_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram236_left := by decide +kernel

private def box12112_5_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram236_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram236_right : Option (Grid 12) := box12112_5_gram236_rightRows.map Grid.ofRows
private theorem box12112_5_gram236_right_eq : splitChild? row12112Orientation.signs box12112_5_gram236_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram236_right := by decide +kernel

private theorem box12112_5_gram237_run : box12112_5_gram236_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram236_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram236_left

private def box12112_5_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram236_left 0 0 2 3 (66063068067145) false).map Grid.toRows)
private def box12112_5_gram237_left : Option (Grid 12) := box12112_5_gram237_leftRows.map Grid.ofRows
private theorem box12112_5_gram237_left_eq : splitChild? row12112Orientation.signs box12112_5_gram236_left 0 0 2 3 (66063068067145) false = box12112_5_gram237_left := by decide +kernel

private def box12112_5_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram236_left 0 0 2 3 (66063068067145) true).map Grid.toRows)
private def box12112_5_gram237_right : Option (Grid 12) := box12112_5_gram237_rightRows.map Grid.ofRows
private theorem box12112_5_gram237_right_eq : splitChild? row12112Orientation.signs box12112_5_gram236_left 0 0 2 3 (66063068067145) true = box12112_5_gram237_right := by decide +kernel

private def box12112_5_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram237_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5639182a152928686b3b873a2b8b387a8b5b873b563b832b132b387b873b263b832b387b873b263b832b387b873b863b263b372b263b372b276b165768386326532728353825182865265328132613251322130))).map Grid.toRows)
private def box12112_5_gram238_run0 : Option (Grid 12) := box12112_5_gram238_run0Rows.map Grid.ofRows
private theorem box12112_5_gram238_run0_eq : (box12112_5_gram237_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5639182a152928686b3b873a2b8b387a8b5b873b563b832b132b387b873b263b832b387b873b263b832b387b873b863b263b372b263b372b276b165768386326532728353825182865265328132613251322130)) = box12112_5_gram238_run0 := by decide +kernel

private def box12112_5_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram238_run0.bind (run row12112Orientation.signs 12 0xb1a5a194b5639182a152928686b3b873a2b8b387a8b5b873))).map Grid.toRows)
private def box12112_5_gram238_run32 : Option (Grid 12) := box12112_5_gram238_run32Rows.map Grid.ofRows
private theorem box12112_5_gram238_run32_eq : (box12112_5_gram238_run0.bind (run row12112Orientation.signs 12 0xb1a5a194b5639182a152928686b3b873a2b8b387a8b5b873)) = box12112_5_gram238_run32 := by decide +kernel

private theorem box12112_5_gram238_run : box12112_5_gram237_left.bind (run row12112Orientation.signs 44 0xb1a5a194b5639182a152928686b3b873a2b8b387a8b5b873b563b832b132b387b873b263b832b387b873b263b832b387b873b863b263b372b263b372b276b165768386326532728353825182865265328132613251322130) = box12112_5_gram238_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb1a5a194b5639182a152928686b3b873a2b8b387a8b5b873b563b832b132b387b873b263b832b387b873b263b832b387b873b863b263b372b263b372b276b165768386326532728353825182865265328132613251322130 box12112_5_gram238_run0_eq (box12112_5_gram238_run32_eq)

def box12112_5_gram238 : Tree 12 := .close 44 0xb1a5a194b5639182a152928686b3b873a2b8b387a8b5b873b563b832b132b387b873b263b832b387b873b263b832b387b873b863b263b372b263b372b276b165768386326532728353825182865265328132613251322130
private theorem box12112_5_gram238_checked : box12112_5_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram237_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram238_run (by decide +kernel)

private def box12112_5_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram237_right.bind (run row12112Orientation.signs 16 0x90719021b1658673918276328132713270329271728372638152613251322130))).map Grid.toRows)
private def box12112_5_gram239_run0 : Option (Grid 12) := box12112_5_gram239_run0Rows.map Grid.ofRows
private theorem box12112_5_gram239_run0_eq : (box12112_5_gram237_right.bind (run row12112Orientation.signs 16 0x90719021b1658673918276328132713270329271728372638152613251322130)) = box12112_5_gram239_run0 := by decide +kernel

private theorem box12112_5_gram239_run : box12112_5_gram237_right.bind (run row12112Orientation.signs 16 0x90719021b1658673918276328132713270329271728372638152613251322130) = box12112_5_gram239_run0 :=
  box12112_5_gram239_run0_eq

private def box12112_5_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram239_run0 0 0 3 6 (-24814362619218) false).map Grid.toRows)
private def box12112_5_gram239_left : Option (Grid 12) := box12112_5_gram239_leftRows.map Grid.ofRows
private theorem box12112_5_gram239_left_eq : splitChild? row12112Orientation.signs box12112_5_gram239_run0 0 0 3 6 (-24814362619218) false = box12112_5_gram239_left := by decide +kernel

private def box12112_5_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram239_run0 0 0 3 6 (-24814362619218) true).map Grid.toRows)
private def box12112_5_gram239_right : Option (Grid 12) := box12112_5_gram239_rightRows.map Grid.ofRows
private theorem box12112_5_gram239_right_eq : splitChild? row12112Orientation.signs box12112_5_gram239_run0 0 0 3 6 (-24814362619218) true = box12112_5_gram239_right := by decide +kernel

private def box12112_5_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram239_left.bind (run row12112Orientation.signs 25 0x6194918484618690816380639062907160319286619491828690648092868063869080638690906380639362863261326032))).map Grid.toRows)
private def box12112_5_gram240_run0 : Option (Grid 12) := box12112_5_gram240_run0Rows.map Grid.ofRows
private theorem box12112_5_gram240_run0_eq : (box12112_5_gram239_left.bind (run row12112Orientation.signs 25 0x6194918484618690816380639062907160319286619491828690648092868063869080638690906380639362863261326032)) = box12112_5_gram240_run0 := by decide +kernel

private theorem box12112_5_gram240_run : box12112_5_gram239_left.bind (run row12112Orientation.signs 25 0x6194918484618690816380639062907160319286619491828690648092868063869080638690906380639362863261326032) = box12112_5_gram240_run0 :=
  box12112_5_gram240_run0_eq

def box12112_5_gram240 : Tree 12 := .close 25 0x6194918484618690816380639062907160319286619491828690648092868063869080638690906380639362863261326032
private theorem box12112_5_gram240_checked : box12112_5_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram239_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram240_run (by decide +kernel)

private def box12112_5_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram239_right.bind (run row12112Orientation.signs 32 0xb387b873b8638690b387b873b863b26380638690907180637063869076b3b3729071b26380637063b372869076b3b263b372b263b372b2638063b372b263b372b2638690b3767683906393628632763265326032))).map Grid.toRows)
private def box12112_5_gram241_run0 : Option (Grid 12) := box12112_5_gram241_run0Rows.map Grid.ofRows
private theorem box12112_5_gram241_run0_eq : (box12112_5_gram239_right.bind (run row12112Orientation.signs 32 0xb387b873b8638690b387b873b863b26380638690907180637063869076b3b3729071b26380637063b372869076b3b263b372b263b372b2638063b372b263b372b2638690b3767683906393628632763265326032)) = box12112_5_gram241_run0 := by decide +kernel

private def box12112_5_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram241_run0.bind (run row12112Orientation.signs 10 0xb387b873b8638690b387b873b863b26380638690))).map Grid.toRows)
private def box12112_5_gram241_run32 : Option (Grid 12) := box12112_5_gram241_run32Rows.map Grid.ofRows
private theorem box12112_5_gram241_run32_eq : (box12112_5_gram241_run0.bind (run row12112Orientation.signs 10 0xb387b873b8638690b387b873b863b26380638690)) = box12112_5_gram241_run32 := by decide +kernel

private theorem box12112_5_gram241_run : box12112_5_gram239_right.bind (run row12112Orientation.signs 42 0xb387b873b8638690b387b873b863b26380638690907180637063869076b3b3729071b26380637063b372869076b3b263b372b263b372b2638063b372b263b372b2638690b3767683906393628632763265326032) = box12112_5_gram241_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb387b873b8638690b387b873b863b26380638690907180637063869076b3b3729071b26380637063b372869076b3b263b372b263b372b2638063b372b263b372b2638690b3767683906393628632763265326032 box12112_5_gram241_run0_eq (box12112_5_gram241_run32_eq)

private def box12112_5_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram241_run32 0 0 2 8 (-98805576993545) false).map Grid.toRows)
private def box12112_5_gram241_left : Option (Grid 12) := box12112_5_gram241_leftRows.map Grid.ofRows
private theorem box12112_5_gram241_left_eq : splitChild? row12112Orientation.signs box12112_5_gram241_run32 0 0 2 8 (-98805576993545) false = box12112_5_gram241_left := by decide +kernel

private def box12112_5_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram241_run32 0 0 2 8 (-98805576993545) true).map Grid.toRows)
private def box12112_5_gram241_right : Option (Grid 12) := box12112_5_gram241_rightRows.map Grid.ofRows
private theorem box12112_5_gram241_right_eq : splitChild? row12112Orientation.signs box12112_5_gram241_run32 0 0 2 8 (-98805576993545) true = box12112_5_gram241_right := by decide +kernel

private def box12112_5_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram241_left.bind (run row12112Orientation.signs 10 0xb1a5a194b56365825382918251828632b1328132))).map Grid.toRows)
private def box12112_5_gram242_run0 : Option (Grid 12) := box12112_5_gram242_run0Rows.map Grid.ofRows
private theorem box12112_5_gram242_run0_eq : (box12112_5_gram241_left.bind (run row12112Orientation.signs 10 0xb1a5a194b56365825382918251828632b1328132)) = box12112_5_gram242_run0 := by decide +kernel

private theorem box12112_5_gram242_run : box12112_5_gram241_left.bind (run row12112Orientation.signs 10 0xb1a5a194b56365825382918251828632b1328132) = box12112_5_gram242_run0 :=
  box12112_5_gram242_run0_eq

def box12112_5_gram242 : Tree 12 := .close 10 0xb1a5a194b56365825382918251828632b1328132
private theorem box12112_5_gram242_checked : box12112_5_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram241_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram242_run (by decide +kernel)

private def box12112_5_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram241_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56365825382918251828632b1328132))).map Grid.toRows)
private def box12112_5_gram243_run0 : Option (Grid 12) := box12112_5_gram243_run0Rows.map Grid.ofRows
private theorem box12112_5_gram243_run0_eq : (box12112_5_gram241_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56365825382918251828632b1328132)) = box12112_5_gram243_run0 := by decide +kernel

private theorem box12112_5_gram243_run : box12112_5_gram241_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56365825382918251828632b1328132) = box12112_5_gram243_run0 :=
  box12112_5_gram243_run0_eq

def box12112_5_gram243 : Tree 12 := .close 10 0xb1a5a194b56365825382918251828632b1328132
private theorem box12112_5_gram243_checked : box12112_5_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram241_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram243_run (by decide +kernel)

def box12112_5_gram241 : Tree 12 := .split 42 0xb387b873b8638690b387b873b863b26380638690907180637063869076b3b3729071b26380637063b372869076b3b263b372b263b372b2638063b372b263b372b2638690b3767683906393628632763265326032 2 8 (-98805576993545) box12112_5_gram242 box12112_5_gram243
private theorem box12112_5_gram241_checked : box12112_5_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram239_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram241_run box12112_5_gram241_left_eq box12112_5_gram241_right_eq box12112_5_gram242_checked box12112_5_gram243_checked

def box12112_5_gram239 : Tree 12 := .split 16 0x90719021b1658673918276328132713270329271728372638152613251322130 3 6 (-24814362619218) box12112_5_gram240 box12112_5_gram241
private theorem box12112_5_gram239_checked : box12112_5_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram237_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram239_run box12112_5_gram239_left_eq box12112_5_gram239_right_eq box12112_5_gram240_checked box12112_5_gram241_checked

def box12112_5_gram237 : Tree 12 := .split 0 0x0 2 3 (66063068067145) box12112_5_gram238 box12112_5_gram239
private theorem box12112_5_gram237_checked : box12112_5_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram236_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram237_run box12112_5_gram237_left_eq box12112_5_gram237_right_eq box12112_5_gram238_checked box12112_5_gram239_checked

private def box12112_5_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram236_right.bind (run row12112Orientation.signs 2 0x86328652))).map Grid.toRows)
private def box12112_5_gram244_run0 : Option (Grid 12) := box12112_5_gram244_run0Rows.map Grid.ofRows
private theorem box12112_5_gram244_run0_eq : (box12112_5_gram236_right.bind (run row12112Orientation.signs 2 0x86328652)) = box12112_5_gram244_run0 := by decide +kernel

private theorem box12112_5_gram244_run : box12112_5_gram236_right.bind (run row12112Orientation.signs 2 0x86328652) = box12112_5_gram244_run0 :=
  box12112_5_gram244_run0_eq

private def box12112_5_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram244_run0 0 0 2 3 (66063068067145) false).map Grid.toRows)
private def box12112_5_gram244_left : Option (Grid 12) := box12112_5_gram244_leftRows.map Grid.ofRows
private theorem box12112_5_gram244_left_eq : splitChild? row12112Orientation.signs box12112_5_gram244_run0 0 0 2 3 (66063068067145) false = box12112_5_gram244_left := by decide +kernel

private def box12112_5_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram244_run0 0 0 2 3 (66063068067145) true).map Grid.toRows)
private def box12112_5_gram244_right : Option (Grid 12) := box12112_5_gram244_rightRows.map Grid.ofRows
private theorem box12112_5_gram244_right_eq : splitChild? row12112Orientation.signs box12112_5_gram244_run0 0 0 2 3 (66063068067145) true = box12112_5_gram244_right := by decide +kernel

private def box12112_5_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram244_left.bind (run row12112Orientation.signs 12 0x619491849182846164808063618286328132613260322130))).map Grid.toRows)
private def box12112_5_gram245_run0 : Option (Grid 12) := box12112_5_gram245_run0Rows.map Grid.ofRows
private theorem box12112_5_gram245_run0_eq : (box12112_5_gram244_left.bind (run row12112Orientation.signs 12 0x619491849182846164808063618286328132613260322130)) = box12112_5_gram245_run0 := by decide +kernel

private theorem box12112_5_gram245_run : box12112_5_gram244_left.bind (run row12112Orientation.signs 12 0x619491849182846164808063618286328132613260322130) = box12112_5_gram245_run0 :=
  box12112_5_gram245_run0_eq

def box12112_5_gram245 : Tree 12 := .close 12 0x619491849182846164808063618286328132613260322130
private theorem box12112_5_gram245_checked : box12112_5_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram244_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram245_run (by decide +kernel)

private def box12112_5_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram244_right.bind (run row12112Orientation.signs 11 0x61949184846161946480806391828132613260322130))).map Grid.toRows)
private def box12112_5_gram246_run0 : Option (Grid 12) := box12112_5_gram246_run0Rows.map Grid.ofRows
private theorem box12112_5_gram246_run0_eq : (box12112_5_gram244_right.bind (run row12112Orientation.signs 11 0x61949184846161946480806391828132613260322130)) = box12112_5_gram246_run0 := by decide +kernel

private theorem box12112_5_gram246_run : box12112_5_gram244_right.bind (run row12112Orientation.signs 11 0x61949184846161946480806391828132613260322130) = box12112_5_gram246_run0 :=
  box12112_5_gram246_run0_eq

def box12112_5_gram246 : Tree 12 := .close 11 0x61949184846161946480806391828132613260322130
private theorem box12112_5_gram246_checked : box12112_5_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram244_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram246_run (by decide +kernel)

def box12112_5_gram244 : Tree 12 := .split 2 0x86328652 2 3 (66063068067145) box12112_5_gram245 box12112_5_gram246
private theorem box12112_5_gram244_checked : box12112_5_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram236_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram244_run box12112_5_gram244_left_eq box12112_5_gram244_right_eq box12112_5_gram245_checked box12112_5_gram246_checked

def box12112_5_gram236 : Tree 12 := .split 1 0x7263 2 8 (-87017731008460) box12112_5_gram237 box12112_5_gram244
private theorem box12112_5_gram236_checked : box12112_5_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram235_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram236_run box12112_5_gram236_left_eq box12112_5_gram236_right_eq box12112_5_gram237_checked box12112_5_gram244_checked

private def box12112_5_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram235_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_5_gram247_run0 : Option (Grid 12) := box12112_5_gram247_run0Rows.map Grid.ofRows
private theorem box12112_5_gram247_run0_eq : (box12112_5_gram235_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_5_gram247_run0 := by decide +kernel

private theorem box12112_5_gram247_run : box12112_5_gram235_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_5_gram247_run0 :=
  box12112_5_gram247_run0_eq

private def box12112_5_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram247_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram247_left : Option (Grid 12) := box12112_5_gram247_leftRows.map Grid.ofRows
private theorem box12112_5_gram247_left_eq : splitChild? row12112Orientation.signs box12112_5_gram247_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram247_left := by decide +kernel

private def box12112_5_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram247_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram247_right : Option (Grid 12) := box12112_5_gram247_rightRows.map Grid.ofRows
private theorem box12112_5_gram247_right_eq : splitChild? row12112Orientation.signs box12112_5_gram247_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram247_right := by decide +kernel

private def box12112_5_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram247_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_5_gram248_run0 : Option (Grid 12) := box12112_5_gram248_run0Rows.map Grid.ofRows
private theorem box12112_5_gram248_run0_eq : (box12112_5_gram247_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_5_gram248_run0 := by decide +kernel

private theorem box12112_5_gram248_run : box12112_5_gram247_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_5_gram248_run0 :=
  box12112_5_gram248_run0_eq

private def box12112_5_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram248_run0 0 0 2 3 (66063068067145) false).map Grid.toRows)
private def box12112_5_gram248_left : Option (Grid 12) := box12112_5_gram248_leftRows.map Grid.ofRows
private theorem box12112_5_gram248_left_eq : splitChild? row12112Orientation.signs box12112_5_gram248_run0 0 0 2 3 (66063068067145) false = box12112_5_gram248_left := by decide +kernel

private def box12112_5_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram248_run0 0 0 2 3 (66063068067145) true).map Grid.toRows)
private def box12112_5_gram248_right : Option (Grid 12) := box12112_5_gram248_rightRows.map Grid.ofRows
private theorem box12112_5_gram248_right_eq : splitChild? row12112Orientation.signs box12112_5_gram248_run0 0 0 2 3 (66063068067145) true = box12112_5_gram248_right := by decide +kernel

private def box12112_5_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram248_left.bind (run row12112Orientation.signs 21 0xb273b321b1a5b563b26365325132b3875386b873b863b372b16286327283b26372638652653261322130))).map Grid.toRows)
private def box12112_5_gram249_run0 : Option (Grid 12) := box12112_5_gram249_run0Rows.map Grid.ofRows
private theorem box12112_5_gram249_run0_eq : (box12112_5_gram248_left.bind (run row12112Orientation.signs 21 0xb273b321b1a5b563b26365325132b3875386b873b863b372b16286327283b26372638652653261322130)) = box12112_5_gram249_run0 := by decide +kernel

private theorem box12112_5_gram249_run : box12112_5_gram248_left.bind (run row12112Orientation.signs 21 0xb273b321b1a5b563b26365325132b3875386b873b863b372b16286327283b26372638652653261322130) = box12112_5_gram249_run0 :=
  box12112_5_gram249_run0_eq

def box12112_5_gram249 : Tree 12 := .close 21 0xb273b321b1a5b563b26365325132b3875386b873b863b372b16286327283b26372638652653261322130
private theorem box12112_5_gram249_checked : box12112_5_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram248_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram249_run (by decide +kernel)

private def box12112_5_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram248_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b37286328690b263b3727132907190217283b263b37270327281a19491825182865281327283b263b162906281526132513280326032927172302130))).map Grid.toRows)
private def box12112_5_gram250_run0 : Option (Grid 12) := box12112_5_gram250_run0Rows.map Grid.ofRows
private theorem box12112_5_gram250_run0_eq : (box12112_5_gram248_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b37286328690b263b3727132907190217283b263b37270327281a19491825182865281327283b263b162906281526132513280326032927172302130)) = box12112_5_gram250_run0 := by decide +kernel

private def box12112_5_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram250_run0.bind (run row12112Orientation.signs 3 0xb263b372b263))).map Grid.toRows)
private def box12112_5_gram250_run32 : Option (Grid 12) := box12112_5_gram250_run32Rows.map Grid.ofRows
private theorem box12112_5_gram250_run32_eq : (box12112_5_gram250_run0.bind (run row12112Orientation.signs 3 0xb263b372b263)) = box12112_5_gram250_run32 := by decide +kernel

private theorem box12112_5_gram250_run : box12112_5_gram248_right.bind (run row12112Orientation.signs 35 0xb263b372b263b372b263b37286328690b263b3727132907190217283b263b37270327281a19491825182865281327283b263b162906281526132513280326032927172302130) = box12112_5_gram250_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb263b372b263b372b263b37286328690b263b3727132907190217283b263b37270327281a19491825182865281327283b263b162906281526132513280326032927172302130 box12112_5_gram250_run0_eq (box12112_5_gram250_run32_eq)

private def box12112_5_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram250_run32 0 0 3 6 (-634304358320) false).map Grid.toRows)
private def box12112_5_gram250_left : Option (Grid 12) := box12112_5_gram250_leftRows.map Grid.ofRows
private theorem box12112_5_gram250_left_eq : splitChild? row12112Orientation.signs box12112_5_gram250_run32 0 0 3 6 (-634304358320) false = box12112_5_gram250_left := by decide +kernel

private def box12112_5_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram250_run32 0 0 3 6 (-634304358320) true).map Grid.toRows)
private def box12112_5_gram250_right : Option (Grid 12) := box12112_5_gram250_rightRows.map Grid.ofRows
private theorem box12112_5_gram250_right_eq : splitChild? row12112Orientation.signs box12112_5_gram250_run32 0 0 3 6 (-634304358320) true = box12112_5_gram250_right := by decide +kernel

private def box12112_5_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram250_left.bind (run row12112Orientation.signs 32 0x21a551a4a1949183a15281525132a2b15461a251a94151ba5386b1a561948673b563b263a1526532b1325132a2b186906480b3875386b1a576b3b8738673b863b563b2638063a1826532b1329071a2518690b3875386a8b5a28576b3b8738673b863b563b26380637063a18265329071a2518690b3875386a8b576b3b8738673b863b563806370636532713290718690b387538676b3b8738673b8637263806370636532713290718690b387538676b3b8738673b863726380637063b37271329071869076b38673b263726380637063b3727132907176b38673b26372637063b37276b3b2639063b372936261326032))).map Grid.toRows)
private def box12112_5_gram251_run0 : Option (Grid 12) := box12112_5_gram251_run0Rows.map Grid.ofRows
private theorem box12112_5_gram251_run0_eq : (box12112_5_gram250_left.bind (run row12112Orientation.signs 32 0x21a551a4a1949183a15281525132a2b15461a251a94151ba5386b1a561948673b563b263a1526532b1325132a2b186906480b3875386b1a576b3b8738673b863b563b2638063a1826532b1329071a2518690b3875386a8b5a28576b3b8738673b863b563b26380637063a18265329071a2518690b3875386a8b576b3b8738673b863b563806370636532713290718690b387538676b3b8738673b8637263806370636532713290718690b387538676b3b8738673b863726380637063b37271329071869076b38673b263726380637063b3727132907176b38673b26372637063b37276b3b2639063b372936261326032)) = box12112_5_gram251_run0 := by decide +kernel

private def box12112_5_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram251_run0.bind (run row12112Orientation.signs 32 0x21a551a4a1949183a15281525132a2b15461a251a94151ba5386b1a561948673b563b263a1526532b1325132a2b186906480b3875386b1a576b3b8738673b863b563b2638063a1826532b1329071a2518690b3875386a8b5a28576b3b8738673b863b563b26380637063a18265329071a2518690b3875386a8b576b3b8738673b863b563806370636532713290718690b387538676b3b8738673b8637263806370636532713290718690b387538676b3))).map Grid.toRows)
private def box12112_5_gram251_run32 : Option (Grid 12) := box12112_5_gram251_run32Rows.map Grid.ofRows
private theorem box12112_5_gram251_run32_eq : (box12112_5_gram251_run0.bind (run row12112Orientation.signs 32 0x21a551a4a1949183a15281525132a2b15461a251a94151ba5386b1a561948673b563b263a1526532b1325132a2b186906480b3875386b1a576b3b8738673b863b563b2638063a1826532b1329071a2518690b3875386a8b5a28576b3b8738673b863b563b26380637063a18265329071a2518690b3875386a8b576b3b8738673b863b563806370636532713290718690b387538676b3b8738673b8637263806370636532713290718690b387538676b3)) = box12112_5_gram251_run32 := by decide +kernel

private def box12112_5_gram251_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram251_run32.bind (run row12112Orientation.signs 32 0x21a551a4a1949183a15281525132a2b15461a251a94151ba5386b1a561948673b563b263a1526532b1325132a2b186906480b3875386b1a576b3b8738673b863b563b2638063a1826532b1329071a2518690b3875386a8b5a28576b3b8738673b863b563b26380637063a18265329071))).map Grid.toRows)
private def box12112_5_gram251_run64 : Option (Grid 12) := box12112_5_gram251_run64Rows.map Grid.ofRows
private theorem box12112_5_gram251_run64_eq : (box12112_5_gram251_run32.bind (run row12112Orientation.signs 32 0x21a551a4a1949183a15281525132a2b15461a251a94151ba5386b1a561948673b563b263a1526532b1325132a2b186906480b3875386b1a576b3b8738673b863b563b2638063a1826532b1329071a2518690b3875386a8b5a28576b3b8738673b863b563b26380637063a18265329071)) = box12112_5_gram251_run64 := by decide +kernel

private def box12112_5_gram251_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram251_run64.bind (run row12112Orientation.signs 24 0x21a551a4a1949183a15281525132a2b15461a251a94151ba5386b1a561948673b563b263a1526532b1325132a2b18690))).map Grid.toRows)
private def box12112_5_gram251_run96 : Option (Grid 12) := box12112_5_gram251_run96Rows.map Grid.ofRows
private theorem box12112_5_gram251_run96_eq : (box12112_5_gram251_run64.bind (run row12112Orientation.signs 24 0x21a551a4a1949183a15281525132a2b15461a251a94151ba5386b1a561948673b563b263a1526532b1325132a2b18690)) = box12112_5_gram251_run96 := by decide +kernel

private theorem box12112_5_gram251_run : box12112_5_gram250_left.bind (run row12112Orientation.signs 120 0x21a551a4a1949183a15281525132a2b15461a251a94151ba5386b1a561948673b563b263a1526532b1325132a2b186906480b3875386b1a576b3b8738673b863b563b2638063a1826532b1329071a2518690b3875386a8b5a28576b3b8738673b863b563b26380637063a18265329071a2518690b3875386a8b576b3b8738673b863b563806370636532713290718690b387538676b3b8738673b8637263806370636532713290718690b387538676b3b8738673b863726380637063b37271329071869076b38673b263726380637063b3727132907176b38673b26372637063b37276b3b2639063b372936261326032) = box12112_5_gram251_run96 :=
  run_from_eq row12112Orientation.signs 32 88 0x21a551a4a1949183a15281525132a2b15461a251a94151ba5386b1a561948673b563b263a1526532b1325132a2b186906480b3875386b1a576b3b8738673b863b563b2638063a1826532b1329071a2518690b3875386a8b5a28576b3b8738673b863b563b26380637063a18265329071a2518690b3875386a8b576b3b8738673b863b563806370636532713290718690b387538676b3b8738673b8637263806370636532713290718690b387538676b3b8738673b863726380637063b37271329071869076b38673b263726380637063b3727132907176b38673b26372637063b37276b3b2639063b372936261326032 box12112_5_gram251_run0_eq (run_from_eq row12112Orientation.signs 32 56 0x21a551a4a1949183a15281525132a2b15461a251a94151ba5386b1a561948673b563b263a1526532b1325132a2b186906480b3875386b1a576b3b8738673b863b563b2638063a1826532b1329071a2518690b3875386a8b5a28576b3b8738673b863b563b26380637063a18265329071a2518690b3875386a8b576b3b8738673b863b563806370636532713290718690b387538676b3b8738673b8637263806370636532713290718690b387538676b3 box12112_5_gram251_run32_eq (run_from_eq row12112Orientation.signs 32 24 0x21a551a4a1949183a15281525132a2b15461a251a94151ba5386b1a561948673b563b263a1526532b1325132a2b186906480b3875386b1a576b3b8738673b863b563b2638063a1826532b1329071a2518690b3875386a8b5a28576b3b8738673b863b563b26380637063a18265329071 box12112_5_gram251_run64_eq (box12112_5_gram251_run96_eq)))

def box12112_5_gram251 : Tree 12 := .close 120 0x21a551a4a1949183a15281525132a2b15461a251a94151ba5386b1a561948673b563b263a1526532b1325132a2b186906480b3875386b1a576b3b8738673b863b563b2638063a1826532b1329071a2518690b3875386a8b5a28576b3b8738673b863b563b26380637063a18265329071a2518690b3875386a8b576b3b8738673b863b563806370636532713290718690b387538676b3b8738673b8637263806370636532713290718690b387538676b3b8738673b863726380637063b37271329071869076b38673b263726380637063b3727132907176b38673b26372637063b37276b3b2639063b372936261326032
private theorem box12112_5_gram251_checked : box12112_5_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram250_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram251_run (by decide +kernel)

private def box12112_5_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram250_right.bind (run row12112Orientation.signs 31 0xb1a5a1949183815251bab1a5b563a1526532b132a2b1b3875386b1a5b8738673b863b563b2636532b132b387538676b3b873b863b263b372936286326532))).map Grid.toRows)
private def box12112_5_gram252_run0 : Option (Grid 12) := box12112_5_gram252_run0Rows.map Grid.ofRows
private theorem box12112_5_gram252_run0_eq : (box12112_5_gram250_right.bind (run row12112Orientation.signs 31 0xb1a5a1949183815251bab1a5b563a1526532b132a2b1b3875386b1a5b8738673b863b563b2636532b132b387538676b3b873b863b263b372936286326532)) = box12112_5_gram252_run0 := by decide +kernel

private theorem box12112_5_gram252_run : box12112_5_gram250_right.bind (run row12112Orientation.signs 31 0xb1a5a1949183815251bab1a5b563a1526532b132a2b1b3875386b1a5b8738673b863b563b2636532b132b387538676b3b873b863b263b372936286326532) = box12112_5_gram252_run0 :=
  box12112_5_gram252_run0_eq

def box12112_5_gram252 : Tree 12 := .close 31 0xb1a5a1949183815251bab1a5b563a1526532b132a2b1b3875386b1a5b8738673b863b563b2636532b132b387538676b3b873b863b263b372936286326532
private theorem box12112_5_gram252_checked : box12112_5_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram250_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram252_run (by decide +kernel)

def box12112_5_gram250 : Tree 12 := .split 35 0xb263b372b263b372b263b37286328690b263b3727132907190217283b263b37270327281a19491825182865281327283b263b162906281526132513280326032927172302130 3 6 (-634304358320) box12112_5_gram251 box12112_5_gram252
private theorem box12112_5_gram250_checked : box12112_5_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram248_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram250_run box12112_5_gram250_left_eq box12112_5_gram250_right_eq box12112_5_gram251_checked box12112_5_gram252_checked

def box12112_5_gram248 : Tree 12 := .split 1 0x7283 2 3 (66063068067145) box12112_5_gram249 box12112_5_gram250
private theorem box12112_5_gram248_checked : box12112_5_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram247_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram248_run box12112_5_gram248_left_eq box12112_5_gram248_right_eq box12112_5_gram249_checked box12112_5_gram250_checked

private def box12112_5_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram247_right.bind (run row12112Orientation.signs 32 0x8210218681946194918486b3b8739182846164806130b3876194b873b86381638063608264806130b387b873b8638063918260829286b3767683816380636182608286328063608286528132))).map Grid.toRows)
private def box12112_5_gram253_run0 : Option (Grid 12) := box12112_5_gram253_run0Rows.map Grid.ofRows
private theorem box12112_5_gram253_run0_eq : (box12112_5_gram247_right.bind (run row12112Orientation.signs 32 0x8210218681946194918486b3b8739182846164806130b3876194b873b86381638063608264806130b387b873b8638063918260829286b3767683816380636182608286328063608286528132)) = box12112_5_gram253_run0 := by decide +kernel

private def box12112_5_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram253_run0.bind (run row12112Orientation.signs 6 0x8210218681946194918486b3))).map Grid.toRows)
private def box12112_5_gram253_run32 : Option (Grid 12) := box12112_5_gram253_run32Rows.map Grid.ofRows
private theorem box12112_5_gram253_run32_eq : (box12112_5_gram253_run0.bind (run row12112Orientation.signs 6 0x8210218681946194918486b3)) = box12112_5_gram253_run32 := by decide +kernel

private theorem box12112_5_gram253_run : box12112_5_gram247_right.bind (run row12112Orientation.signs 38 0x8210218681946194918486b3b8739182846164806130b3876194b873b86381638063608264806130b387b873b8638063918260829286b3767683816380636182608286328063608286528132) = box12112_5_gram253_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x8210218681946194918486b3b8739182846164806130b3876194b873b86381638063608264806130b387b873b8638063918260829286b3767683816380636182608286328063608286528132 box12112_5_gram253_run0_eq (box12112_5_gram253_run32_eq)

def box12112_5_gram253 : Tree 12 := .close 38 0x8210218681946194918486b3b8739182846164806130b3876194b873b86381638063608264806130b387b873b8638063918260829286b3767683816380636182608286328063608286528132
private theorem box12112_5_gram253_checked : box12112_5_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram247_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram253_run (by decide +kernel)

def box12112_5_gram247 : Tree 12 := .split 1 0x6532 2 8 (-87017731008460) box12112_5_gram248 box12112_5_gram253
private theorem box12112_5_gram247_checked : box12112_5_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram235_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram247_run box12112_5_gram247_left_eq box12112_5_gram247_right_eq box12112_5_gram248_checked box12112_5_gram253_checked

def box12112_5_gram235 : Tree 12 := .split 4 0x5120506360322130 3 6 (-12724333488769) box12112_5_gram236 box12112_5_gram247
private theorem box12112_5_gram235_checked : box12112_5_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram231_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram235_run box12112_5_gram235_left_eq box12112_5_gram235_right_eq box12112_5_gram236_checked box12112_5_gram247_checked

def box12112_5_gram231 : Tree 12 := .split 0 0x0 2 3 (49472263744079) box12112_5_gram232 box12112_5_gram235
private theorem box12112_5_gram231_checked : box12112_5_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram230_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram231_run box12112_5_gram231_left_eq box12112_5_gram231_right_eq box12112_5_gram232_checked box12112_5_gram235_checked

private def box12112_5_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram230_right.bind (run row12112Orientation.signs 21 0x619491849182618284216480213042989286328682638063863281322130328642858263638260828652))).map Grid.toRows)
private def box12112_5_gram254_run0 : Option (Grid 12) := box12112_5_gram254_run0Rows.map Grid.ofRows
private theorem box12112_5_gram254_run0_eq : (box12112_5_gram230_right.bind (run row12112Orientation.signs 21 0x619491849182618284216480213042989286328682638063863281322130328642858263638260828652)) = box12112_5_gram254_run0 := by decide +kernel

private theorem box12112_5_gram254_run : box12112_5_gram230_right.bind (run row12112Orientation.signs 21 0x619491849182618284216480213042989286328682638063863281322130328642858263638260828652) = box12112_5_gram254_run0 :=
  box12112_5_gram254_run0_eq

def box12112_5_gram254 : Tree 12 := .close 21 0x619491849182618284216480213042989286328682638063863281322130328642858263638260828652
private theorem box12112_5_gram254_checked : box12112_5_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram230_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram254_run (by decide +kernel)

def box12112_5_gram230 : Tree 12 := .split 2 0x65326130 2 8 (-63442039038289) box12112_5_gram231 box12112_5_gram254
theorem box12112_5_gram230_checked : box12112_5_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram190_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram230_run box12112_5_gram230_left_eq box12112_5_gram230_right_eq box12112_5_gram231_checked box12112_5_gram254_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
