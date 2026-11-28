module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram347_left.bind (run row12112Orientation.signs 4 0x5120726350636532))).map Grid.toRows)
private def box12112_16_gram348_run0 : Option (Grid 12) := box12112_16_gram348_run0Rows.map Grid.ofRows
private theorem box12112_16_gram348_run0_eq : (box12112_16_gram347_left.bind (run row12112Orientation.signs 4 0x5120726350636532)) = box12112_16_gram348_run0 := by decide +kernel

private theorem box12112_16_gram348_run : box12112_16_gram347_left.bind (run row12112Orientation.signs 4 0x5120726350636532) = box12112_16_gram348_run0 :=
  box12112_16_gram348_run0_eq

private def box12112_16_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram348_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram348_left : Option (Grid 12) := box12112_16_gram348_leftRows.map Grid.ofRows
private theorem box12112_16_gram348_left_eq : splitChild? row12112Orientation.signs box12112_16_gram348_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram348_left := by decide +kernel

private def box12112_16_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram348_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram348_right : Option (Grid 12) := box12112_16_gram348_rightRows.map Grid.ofRows
private theorem box12112_16_gram348_right_eq : splitChild? row12112Orientation.signs box12112_16_gram348_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram348_right := by decide +kernel

private theorem box12112_16_gram349_run : box12112_16_gram348_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram348_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram348_left

private def box12112_16_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram348_left 0 0 2 3 (70890125179713) false).map Grid.toRows)
private def box12112_16_gram349_left : Option (Grid 12) := box12112_16_gram349_leftRows.map Grid.ofRows
private theorem box12112_16_gram349_left_eq : splitChild? row12112Orientation.signs box12112_16_gram348_left 0 0 2 3 (70890125179713) false = box12112_16_gram349_left := by decide +kernel

private def box12112_16_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram348_left 0 0 2 3 (70890125179713) true).map Grid.toRows)
private def box12112_16_gram349_right : Option (Grid 12) := box12112_16_gram349_rightRows.map Grid.ofRows
private theorem box12112_16_gram349_right_eq : splitChild? row12112Orientation.signs box12112_16_gram348_left 0 0 2 3 (70890125179713) true = box12112_16_gram349_right := by decide +kernel

private def box12112_16_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram349_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b27676838632b1658673763281327283815251322130))).map Grid.toRows)
private def box12112_16_gram350_run0 : Option (Grid 12) := box12112_16_gram350_run0Rows.map Grid.ofRows
private theorem box12112_16_gram350_run0_eq : (box12112_16_gram349_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b27676838632b1658673763281327283815251322130)) = box12112_16_gram350_run0 := by decide +kernel

private theorem box12112_16_gram350_run : box12112_16_gram349_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b27676838632b1658673763281327283815251322130) = box12112_16_gram350_run0 :=
  box12112_16_gram350_run0_eq

private def box12112_16_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram350_run0 0 0 3 6 (-19883711533846) false).map Grid.toRows)
private def box12112_16_gram350_left : Option (Grid 12) := box12112_16_gram350_leftRows.map Grid.ofRows
private theorem box12112_16_gram350_left_eq : splitChild? row12112Orientation.signs box12112_16_gram350_run0 0 0 3 6 (-19883711533846) false = box12112_16_gram350_left := by decide +kernel

private def box12112_16_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram350_run0 0 0 3 6 (-19883711533846) true).map Grid.toRows)
private def box12112_16_gram350_right : Option (Grid 12) := box12112_16_gram350_rightRows.map Grid.ofRows
private theorem box12112_16_gram350_right_eq : splitChild? row12112Orientation.signs box12112_16_gram350_run0 0 0 3 6 (-19883711533846) true = box12112_16_gram350_right := by decide +kernel

private def box12112_16_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram350_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_16_gram351_run0 : Option (Grid 12) := box12112_16_gram351_run0Rows.map Grid.ofRows
private theorem box12112_16_gram351_run0_eq : (box12112_16_gram350_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b263b372)) = box12112_16_gram351_run0 := by decide +kernel

private theorem box12112_16_gram351_run : box12112_16_gram350_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b263b372) = box12112_16_gram351_run0 :=
  box12112_16_gram351_run0_eq

private def box12112_16_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram351_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram351_left : Option (Grid 12) := box12112_16_gram351_leftRows.map Grid.ofRows
private theorem box12112_16_gram351_left_eq : splitChild? row12112Orientation.signs box12112_16_gram351_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram351_left := by decide +kernel

private def box12112_16_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram351_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram351_right : Option (Grid 12) := box12112_16_gram351_rightRows.map Grid.ofRows
private theorem box12112_16_gram351_right_eq : splitChild? row12112Orientation.signs box12112_16_gram351_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram351_right := by decide +kernel

private def box12112_16_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram351_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2639182b37271329286728365825382518286328132))).map Grid.toRows)
private def box12112_16_gram352_run0 : Option (Grid 12) := box12112_16_gram352_run0Rows.map Grid.ofRows
private theorem box12112_16_gram352_run0_eq : (box12112_16_gram351_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2639182b37271329286728365825382518286328132)) = box12112_16_gram352_run0 := by decide +kernel

private theorem box12112_16_gram352_run : box12112_16_gram351_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2639182b37271329286728365825382518286328132) = box12112_16_gram352_run0 :=
  box12112_16_gram352_run0_eq

def box12112_16_gram352 : Tree 12 := .close 15 0x21b7b1a5a194b563b2639182b37271329286728365825382518286328132
private theorem box12112_16_gram352_checked : box12112_16_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram351_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram352_run (by decide +kernel)

private def box12112_16_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram351_right.bind (run row12112Orientation.signs 24 0x825151bab1a5b563a182b132a251b387a8b5b873b863b563b263b387a194b873b8636582538291825182b37286328132))).map Grid.toRows)
private def box12112_16_gram353_run0 : Option (Grid 12) := box12112_16_gram353_run0Rows.map Grid.ofRows
private theorem box12112_16_gram353_run0_eq : (box12112_16_gram351_right.bind (run row12112Orientation.signs 24 0x825151bab1a5b563a182b132a251b387a8b5b873b863b563b263b387a194b873b8636582538291825182b37286328132)) = box12112_16_gram353_run0 := by decide +kernel

private theorem box12112_16_gram353_run : box12112_16_gram351_right.bind (run row12112Orientation.signs 24 0x825151bab1a5b563a182b132a251b387a8b5b873b863b563b263b387a194b873b8636582538291825182b37286328132) = box12112_16_gram353_run0 :=
  box12112_16_gram353_run0_eq

def box12112_16_gram353 : Tree 12 := .close 24 0x825151bab1a5b563a182b132a251b387a8b5b873b863b563b263b387a194b873b8636582538291825182b37286328132
private theorem box12112_16_gram353_checked : box12112_16_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram351_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram353_run (by decide +kernel)

def box12112_16_gram351 : Tree 12 := .split 10 0xb263b372b263b372b263b372b263b372b263b372 2 8 (-103035995500933) box12112_16_gram352 box12112_16_gram353
private theorem box12112_16_gram351_checked : box12112_16_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram350_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram351_run box12112_16_gram351_left_eq box12112_16_gram351_right_eq box12112_16_gram352_checked box12112_16_gram353_checked

private def box12112_16_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram350_right.bind (run row12112Orientation.signs 32 0x8673b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b263b372b263b372b263b372b263b3726132))).map Grid.toRows)
private def box12112_16_gram354_run0 : Option (Grid 12) := box12112_16_gram354_run0Rows.map Grid.ofRows
private theorem box12112_16_gram354_run0_eq : (box12112_16_gram350_right.bind (run row12112Orientation.signs 32 0x8673b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b263b372b263b372b263b372b263b3726132)) = box12112_16_gram354_run0 := by decide +kernel

private def box12112_16_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram354_run0.bind (run row12112Orientation.signs 10 0x8673b2637263b37276b3b2637263b37276b3b263))).map Grid.toRows)
private def box12112_16_gram354_run32 : Option (Grid 12) := box12112_16_gram354_run32Rows.map Grid.ofRows
private theorem box12112_16_gram354_run32_eq : (box12112_16_gram354_run0.bind (run row12112Orientation.signs 10 0x8673b2637263b37276b3b2637263b37276b3b263)) = box12112_16_gram354_run32 := by decide +kernel

private theorem box12112_16_gram354_run : box12112_16_gram350_right.bind (run row12112Orientation.signs 42 0x8673b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b263b372b263b372b263b372b263b3726132) = box12112_16_gram354_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x8673b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b263b372b263b372b263b372b263b3726132 box12112_16_gram354_run0_eq (box12112_16_gram354_run32_eq)

private def box12112_16_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram354_run32 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram354_left : Option (Grid 12) := box12112_16_gram354_leftRows.map Grid.ofRows
private theorem box12112_16_gram354_left_eq : splitChild? row12112Orientation.signs box12112_16_gram354_run32 0 0 2 8 (-103035995500933) false = box12112_16_gram354_left := by decide +kernel

private def box12112_16_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram354_run32 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram354_right : Option (Grid 12) := box12112_16_gram354_rightRows.map Grid.ofRows
private theorem box12112_16_gram354_right_eq : splitChild? row12112Orientation.signs box12112_16_gram354_run32 0 0 2 8 (-103035995500933) true = box12112_16_gram354_right := by decide +kernel

private def box12112_16_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram354_left.bind (run row12112Orientation.signs 26 0x219772969286918686b376b3b873b37271329271b321b1a5a1947283b563b2636582538291825182b37286326532b13281327132))).map Grid.toRows)
private def box12112_16_gram355_run0 : Option (Grid 12) := box12112_16_gram355_run0Rows.map Grid.ofRows
private theorem box12112_16_gram355_run0_eq : (box12112_16_gram354_left.bind (run row12112Orientation.signs 26 0x219772969286918686b376b3b873b37271329271b321b1a5a1947283b563b2636582538291825182b37286326532b13281327132)) = box12112_16_gram355_run0 := by decide +kernel

private theorem box12112_16_gram355_run : box12112_16_gram354_left.bind (run row12112Orientation.signs 26 0x219772969286918686b376b3b873b37271329271b321b1a5a1947283b563b2636582538291825182b37286326532b13281327132) = box12112_16_gram355_run0 :=
  box12112_16_gram355_run0_eq

def box12112_16_gram355 : Tree 12 := .close 26 0x219772969286918686b376b3b873b37271329271b321b1a5a1947283b563b2636582538291825182b37286326532b13281327132
private theorem box12112_16_gram355_checked : box12112_16_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram354_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram355_run (by decide +kernel)

private def box12112_16_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram354_right.bind (run row12112Orientation.signs 21 0xb36232b1b231b321b387b1a5a194b873b863b563b2636582538291825182b37286326532b13281327281))).map Grid.toRows)
private def box12112_16_gram356_run0 : Option (Grid 12) := box12112_16_gram356_run0Rows.map Grid.ofRows
private theorem box12112_16_gram356_run0_eq : (box12112_16_gram354_right.bind (run row12112Orientation.signs 21 0xb36232b1b231b321b387b1a5a194b873b863b563b2636582538291825182b37286326532b13281327281)) = box12112_16_gram356_run0 := by decide +kernel

private theorem box12112_16_gram356_run : box12112_16_gram354_right.bind (run row12112Orientation.signs 21 0xb36232b1b231b321b387b1a5a194b873b863b563b2636582538291825182b37286326532b13281327281) = box12112_16_gram356_run0 :=
  box12112_16_gram356_run0_eq

def box12112_16_gram356 : Tree 12 := .close 21 0xb36232b1b231b321b387b1a5a194b873b863b563b2636582538291825182b37286326532b13281327281
private theorem box12112_16_gram356_checked : box12112_16_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram354_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram356_run (by decide +kernel)

def box12112_16_gram354 : Tree 12 := .split 42 0x8673b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b263b372b263b372b263b372b263b3726132 2 8 (-103035995500933) box12112_16_gram355 box12112_16_gram356
private theorem box12112_16_gram354_checked : box12112_16_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram350_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram354_run box12112_16_gram354_left_eq box12112_16_gram354_right_eq box12112_16_gram355_checked box12112_16_gram356_checked

def box12112_16_gram350 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b27676838632b1658673763281327283815251322130 3 6 (-19883711533846) box12112_16_gram351 box12112_16_gram354
private theorem box12112_16_gram350_checked : box12112_16_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram349_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram350_run box12112_16_gram350_left_eq box12112_16_gram350_right_eq box12112_16_gram351_checked box12112_16_gram354_checked

private def box12112_16_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram349_right.bind (run row12112Orientation.signs 4 0x9271728351322130))).map Grid.toRows)
private def box12112_16_gram357_run0 : Option (Grid 12) := box12112_16_gram357_run0Rows.map Grid.ofRows
private theorem box12112_16_gram357_run0_eq : (box12112_16_gram349_right.bind (run row12112Orientation.signs 4 0x9271728351322130)) = box12112_16_gram357_run0 := by decide +kernel

private theorem box12112_16_gram357_run : box12112_16_gram349_right.bind (run row12112Orientation.signs 4 0x9271728351322130) = box12112_16_gram357_run0 :=
  box12112_16_gram357_run0_eq

private def box12112_16_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram357_run0 0 0 3 6 (-19883711533846) false).map Grid.toRows)
private def box12112_16_gram357_left : Option (Grid 12) := box12112_16_gram357_leftRows.map Grid.ofRows
private theorem box12112_16_gram357_left_eq : splitChild? row12112Orientation.signs box12112_16_gram357_run0 0 0 3 6 (-19883711533846) false = box12112_16_gram357_left := by decide +kernel

private def box12112_16_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram357_run0 0 0 3 6 (-19883711533846) true).map Grid.toRows)
private def box12112_16_gram357_right : Option (Grid 12) := box12112_16_gram357_rightRows.map Grid.ofRows
private theorem box12112_16_gram357_right_eq : splitChild? row12112Orientation.signs box12112_16_gram357_run0 0 0 3 6 (-19883711533846) true = box12112_16_gram357_right := by decide +kernel

private def box12112_16_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram357_left.bind (run row12112Orientation.signs 8 0x90218673b26372639362653261326032))).map Grid.toRows)
private def box12112_16_gram358_run0 : Option (Grid 12) := box12112_16_gram358_run0Rows.map Grid.ofRows
private theorem box12112_16_gram358_run0_eq : (box12112_16_gram357_left.bind (run row12112Orientation.signs 8 0x90218673b26372639362653261326032)) = box12112_16_gram358_run0 := by decide +kernel

private theorem box12112_16_gram358_run : box12112_16_gram357_left.bind (run row12112Orientation.signs 8 0x90218673b26372639362653261326032) = box12112_16_gram358_run0 :=
  box12112_16_gram358_run0_eq

private def box12112_16_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram358_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram358_left : Option (Grid 12) := box12112_16_gram358_leftRows.map Grid.ofRows
private theorem box12112_16_gram358_left_eq : splitChild? row12112Orientation.signs box12112_16_gram358_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram358_left := by decide +kernel

private def box12112_16_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram358_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram358_right : Option (Grid 12) := box12112_16_gram358_rightRows.map Grid.ofRows
private theorem box12112_16_gram358_right_eq : splitChild? row12112Orientation.signs box12112_16_gram358_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram358_right := by decide +kernel

private def box12112_16_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram358_left.bind (run row12112Orientation.signs 9 0x829692868632829692717283918386328132))).map Grid.toRows)
private def box12112_16_gram359_run0 : Option (Grid 12) := box12112_16_gram359_run0Rows.map Grid.ofRows
private theorem box12112_16_gram359_run0_eq : (box12112_16_gram358_left.bind (run row12112Orientation.signs 9 0x829692868632829692717283918386328132)) = box12112_16_gram359_run0 := by decide +kernel

private theorem box12112_16_gram359_run : box12112_16_gram358_left.bind (run row12112Orientation.signs 9 0x829692868632829692717283918386328132) = box12112_16_gram359_run0 :=
  box12112_16_gram359_run0_eq

def box12112_16_gram359 : Tree 12 := .close 9 0x829692868632829692717283918386328132
private theorem box12112_16_gram359_checked : box12112_16_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram358_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram359_run (by decide +kernel)

private def box12112_16_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram358_right.bind (run row12112Orientation.signs 32 0x61b771b6b176b1a5a194619476836483b563a9826582b372b17284914391a251a82186909086a194b263869291829082b372905292719071a2519286b276b165a19476839182518286328132713270327283958253825082865281528032))).map Grid.toRows)
private def box12112_16_gram360_run0 : Option (Grid 12) := box12112_16_gram360_run0Rows.map Grid.ofRows
private theorem box12112_16_gram360_run0_eq : (box12112_16_gram358_right.bind (run row12112Orientation.signs 32 0x61b771b6b176b1a5a194619476836483b563a9826582b372b17284914391a251a82186909086a194b263869291829082b372905292719071a2519286b276b165a19476839182518286328132713270327283958253825082865281528032)) = box12112_16_gram360_run0 := by decide +kernel

private def box12112_16_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram360_run0.bind (run row12112Orientation.signs 15 0x61b771b6b176b1a5a194619476836483b563a9826582b372b17284914391))).map Grid.toRows)
private def box12112_16_gram360_run32 : Option (Grid 12) := box12112_16_gram360_run32Rows.map Grid.ofRows
private theorem box12112_16_gram360_run32_eq : (box12112_16_gram360_run0.bind (run row12112Orientation.signs 15 0x61b771b6b176b1a5a194619476836483b563a9826582b372b17284914391)) = box12112_16_gram360_run32 := by decide +kernel

private theorem box12112_16_gram360_run : box12112_16_gram358_right.bind (run row12112Orientation.signs 47 0x61b771b6b176b1a5a194619476836483b563a9826582b372b17284914391a251a82186909086a194b263869291829082b372905292719071a2519286b276b165a19476839182518286328132713270327283958253825082865281528032) = box12112_16_gram360_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x61b771b6b176b1a5a194619476836483b563a9826582b372b17284914391a251a82186909086a194b263869291829082b372905292719071a2519286b276b165a19476839182518286328132713270327283958253825082865281528032 box12112_16_gram360_run0_eq (box12112_16_gram360_run32_eq)

def box12112_16_gram360 : Tree 12 := .close 47 0x61b771b6b176b1a5a194619476836483b563a9826582b372b17284914391a251a82186909086a194b263869291829082b372905292719071a2519286b276b165a19476839182518286328132713270327283958253825082865281528032
private theorem box12112_16_gram360_checked : box12112_16_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram358_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram360_run (by decide +kernel)

def box12112_16_gram358 : Tree 12 := .split 8 0x90218673b26372639362653261326032 2 8 (-103035995500933) box12112_16_gram359 box12112_16_gram360
private theorem box12112_16_gram358_checked : box12112_16_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram357_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram358_run box12112_16_gram358_left_eq box12112_16_gram358_right_eq box12112_16_gram359_checked box12112_16_gram360_checked

private def box12112_16_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram357_right.bind (run row12112Orientation.signs 4 0x9021726393626032))).map Grid.toRows)
private def box12112_16_gram361_run0 : Option (Grid 12) := box12112_16_gram361_run0Rows.map Grid.ofRows
private theorem box12112_16_gram361_run0_eq : (box12112_16_gram357_right.bind (run row12112Orientation.signs 4 0x9021726393626032)) = box12112_16_gram361_run0 := by decide +kernel

private theorem box12112_16_gram361_run : box12112_16_gram357_right.bind (run row12112Orientation.signs 4 0x9021726393626032) = box12112_16_gram361_run0 :=
  box12112_16_gram361_run0_eq

private def box12112_16_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram361_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram361_left : Option (Grid 12) := box12112_16_gram361_leftRows.map Grid.ofRows
private theorem box12112_16_gram361_left_eq : splitChild? row12112Orientation.signs box12112_16_gram361_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram361_left := by decide +kernel

private def box12112_16_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram361_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram361_right : Option (Grid 12) := box12112_16_gram361_rightRows.map Grid.ofRows
private theorem box12112_16_gram361_right_eq : splitChild? row12112Orientation.signs box12112_16_gram361_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram361_right := by decide +kernel

private def box12112_16_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram361_left.bind (run row12112Orientation.signs 7 0x9071706376837283918381528632))).map Grid.toRows)
private def box12112_16_gram362_run0 : Option (Grid 12) := box12112_16_gram362_run0Rows.map Grid.ofRows
private theorem box12112_16_gram362_run0_eq : (box12112_16_gram361_left.bind (run row12112Orientation.signs 7 0x9071706376837283918381528632)) = box12112_16_gram362_run0 := by decide +kernel

private theorem box12112_16_gram362_run : box12112_16_gram361_left.bind (run row12112Orientation.signs 7 0x9071706376837283918381528632) = box12112_16_gram362_run0 :=
  box12112_16_gram362_run0_eq

private def box12112_16_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram362_run0 0 0 2 3 (78999973643317) false).map Grid.toRows)
private def box12112_16_gram362_left : Option (Grid 12) := box12112_16_gram362_leftRows.map Grid.ofRows
private theorem box12112_16_gram362_left_eq : splitChild? row12112Orientation.signs box12112_16_gram362_run0 0 0 2 3 (78999973643317) false = box12112_16_gram362_left := by decide +kernel

private def box12112_16_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram362_run0 0 0 2 3 (78999973643317) true).map Grid.toRows)
private def box12112_16_gram362_right : Option (Grid 12) := box12112_16_gram362_rightRows.map Grid.ofRows
private theorem box12112_16_gram362_right_eq : splitChild? row12112Orientation.signs box12112_16_gram362_run0 0 0 2 3 (78999973643317) true = box12112_16_gram362_right := by decide +kernel

private def box12112_16_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram362_left.bind (run row12112Orientation.signs 11 0x63216198918386909062865281326132803260322130))).map Grid.toRows)
private def box12112_16_gram363_run0 : Option (Grid 12) := box12112_16_gram363_run0Rows.map Grid.ofRows
private theorem box12112_16_gram363_run0_eq : (box12112_16_gram362_left.bind (run row12112Orientation.signs 11 0x63216198918386909062865281326132803260322130)) = box12112_16_gram363_run0 := by decide +kernel

private theorem box12112_16_gram363_run : box12112_16_gram362_left.bind (run row12112Orientation.signs 11 0x63216198918386909062865281326132803260322130) = box12112_16_gram363_run0 :=
  box12112_16_gram363_run0_eq

def box12112_16_gram363 : Tree 12 := .close 11 0x63216198918386909062865281326132803260322130
private theorem box12112_16_gram363_checked : box12112_16_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram362_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram363_run (by decide +kernel)

private def box12112_16_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram362_right.bind (run row12112Orientation.signs 6 0x829692868652863265329271))).map Grid.toRows)
private def box12112_16_gram364_run0 : Option (Grid 12) := box12112_16_gram364_run0Rows.map Grid.ofRows
private theorem box12112_16_gram364_run0_eq : (box12112_16_gram362_right.bind (run row12112Orientation.signs 6 0x829692868652863265329271)) = box12112_16_gram364_run0 := by decide +kernel

private theorem box12112_16_gram364_run : box12112_16_gram362_right.bind (run row12112Orientation.signs 6 0x829692868652863265329271) = box12112_16_gram364_run0 :=
  box12112_16_gram364_run0_eq

def box12112_16_gram364 : Tree 12 := .close 6 0x829692868652863265329271
private theorem box12112_16_gram364_checked : box12112_16_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram362_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram364_run (by decide +kernel)

def box12112_16_gram362 : Tree 12 := .split 7 0x9071706376837283918381528632 2 3 (78999973643317) box12112_16_gram363 box12112_16_gram364
private theorem box12112_16_gram362_checked : box12112_16_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram361_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram362_run box12112_16_gram362_left_eq box12112_16_gram362_right_eq box12112_16_gram363_checked box12112_16_gram364_checked

private def box12112_16_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram361_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b276b165768386327632653272835382))).map Grid.toRows)
private def box12112_16_gram365_run0 : Option (Grid 12) := box12112_16_gram365_run0Rows.map Grid.ofRows
private theorem box12112_16_gram365_run0_eq : (box12112_16_gram361_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b276b165768386327632653272835382)) = box12112_16_gram365_run0 := by decide +kernel

private theorem box12112_16_gram365_run : box12112_16_gram361_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b276b165768386327632653272835382) = box12112_16_gram365_run0 :=
  box12112_16_gram365_run0_eq

private def box12112_16_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram365_run0 0 0 2 3 (78999973643317) false).map Grid.toRows)
private def box12112_16_gram365_left : Option (Grid 12) := box12112_16_gram365_leftRows.map Grid.ofRows
private theorem box12112_16_gram365_left_eq : splitChild? row12112Orientation.signs box12112_16_gram365_run0 0 0 2 3 (78999973643317) false = box12112_16_gram365_left := by decide +kernel

private def box12112_16_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram365_run0 0 0 2 3 (78999973643317) true).map Grid.toRows)
private def box12112_16_gram365_right : Option (Grid 12) := box12112_16_gram365_rightRows.map Grid.ofRows
private theorem box12112_16_gram365_right_eq : splitChild? row12112Orientation.signs box12112_16_gram365_run0 0 0 2 3 (78999973643317) true = box12112_16_gram365_right := by decide +kernel

private def box12112_16_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram365_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563538291825182b372b17265328132713251322130))).map Grid.toRows)
private def box12112_16_gram366_run0 : Option (Grid 12) := box12112_16_gram366_run0Rows.map Grid.ofRows
private theorem box12112_16_gram366_run0_eq : (box12112_16_gram365_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563538291825182b372b17265328132713251322130)) = box12112_16_gram366_run0 := by decide +kernel

private theorem box12112_16_gram366_run : box12112_16_gram365_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563538291825182b372b17265328132713251322130) = box12112_16_gram366_run0 :=
  box12112_16_gram366_run0_eq

def box12112_16_gram366 : Tree 12 := .close 13 0xb1a5a194b563538291825182b372b17265328132713251322130
private theorem box12112_16_gram366_checked : box12112_16_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram365_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram366_run (by decide +kernel)

private def box12112_16_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram365_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b26391825182b372653281322130))).map Grid.toRows)
private def box12112_16_gram367_run0 : Option (Grid 12) := box12112_16_gram367_run0Rows.map Grid.ofRows
private theorem box12112_16_gram367_run0_eq : (box12112_16_gram365_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b26391825182b372653281322130)) = box12112_16_gram367_run0 := by decide +kernel

private theorem box12112_16_gram367_run : box12112_16_gram365_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b26391825182b372653281322130) = box12112_16_gram367_run0 :=
  box12112_16_gram367_run0_eq

def box12112_16_gram367 : Tree 12 := .close 13 0x21b7b1a5a19472837183b563b26391825182b372653281322130
private theorem box12112_16_gram367_checked : box12112_16_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram365_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram367_run (by decide +kernel)

def box12112_16_gram365 : Tree 12 := .split 14 0xb263b372b263b372b263b372b276b165768386327632653272835382 2 3 (78999973643317) box12112_16_gram366 box12112_16_gram367
private theorem box12112_16_gram365_checked : box12112_16_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram361_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram365_run box12112_16_gram365_left_eq box12112_16_gram365_right_eq box12112_16_gram366_checked box12112_16_gram367_checked

def box12112_16_gram361 : Tree 12 := .split 4 0x9021726393626032 2 8 (-103035995500933) box12112_16_gram362 box12112_16_gram365
private theorem box12112_16_gram361_checked : box12112_16_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram357_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram361_run box12112_16_gram361_left_eq box12112_16_gram361_right_eq box12112_16_gram362_checked box12112_16_gram365_checked

def box12112_16_gram357 : Tree 12 := .split 4 0x9271728351322130 3 6 (-19883711533846) box12112_16_gram358 box12112_16_gram361
private theorem box12112_16_gram357_checked : box12112_16_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram349_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram357_run box12112_16_gram357_left_eq box12112_16_gram357_right_eq box12112_16_gram358_checked box12112_16_gram361_checked

def box12112_16_gram349 : Tree 12 := .split 0 0x0 2 3 (70890125179713) box12112_16_gram350 box12112_16_gram357
private theorem box12112_16_gram349_checked : box12112_16_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram348_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram349_run box12112_16_gram349_left_eq box12112_16_gram349_right_eq box12112_16_gram350_checked box12112_16_gram357_checked

private def box12112_16_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram348_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_16_gram368_run0 : Option (Grid 12) := box12112_16_gram368_run0Rows.map Grid.ofRows
private theorem box12112_16_gram368_run0_eq : (box12112_16_gram348_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_16_gram368_run0 := by decide +kernel

private theorem box12112_16_gram368_run : box12112_16_gram348_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_16_gram368_run0 :=
  box12112_16_gram368_run0_eq

private def box12112_16_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram368_run0 0 0 2 3 (70890125179713) false).map Grid.toRows)
private def box12112_16_gram368_left : Option (Grid 12) := box12112_16_gram368_leftRows.map Grid.ofRows
private theorem box12112_16_gram368_left_eq : splitChild? row12112Orientation.signs box12112_16_gram368_run0 0 0 2 3 (70890125179713) false = box12112_16_gram368_left := by decide +kernel

private def box12112_16_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram368_run0 0 0 2 3 (70890125179713) true).map Grid.toRows)
private def box12112_16_gram368_right : Option (Grid 12) := box12112_16_gram368_rightRows.map Grid.ofRows
private theorem box12112_16_gram368_right_eq : splitChild? row12112Orientation.signs box12112_16_gram368_run0 0 0 2 3 (70890125179713) true = box12112_16_gram368_right := by decide +kernel

private def box12112_16_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram368_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130))).map Grid.toRows)
private def box12112_16_gram369_run0 : Option (Grid 12) := box12112_16_gram369_run0Rows.map Grid.ofRows
private theorem box12112_16_gram369_run0_eq : (box12112_16_gram368_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130)) = box12112_16_gram369_run0 := by decide +kernel

private theorem box12112_16_gram369_run : box12112_16_gram368_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130) = box12112_16_gram369_run0 :=
  box12112_16_gram369_run0_eq

def box12112_16_gram369 : Tree 12 := .close 11 0x43214398428593628461421092868632813261322130
private theorem box12112_16_gram369_checked : box12112_16_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram368_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram369_run (by decide +kernel)

private def box12112_16_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram368_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b1657683863242107283b2635382518286526532813251322130))).map Grid.toRows)
private def box12112_16_gram370_run0 : Option (Grid 12) := box12112_16_gram370_run0Rows.map Grid.ofRows
private theorem box12112_16_gram370_run0_eq : (box12112_16_gram368_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b1657683863242107283b2635382518286526532813251322130)) = box12112_16_gram370_run0 := by decide +kernel

private def box12112_16_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram370_run0.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_16_gram370_run32 : Option (Grid 12) := box12112_16_gram370_run32Rows.map Grid.ofRows
private theorem box12112_16_gram370_run32_eq : (box12112_16_gram370_run0.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_16_gram370_run32 := by decide +kernel

private theorem box12112_16_gram370_run : box12112_16_gram368_right.bind (run row12112Orientation.signs 34 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b1657683863242107283b2635382518286526532813251322130) = box12112_16_gram370_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b1657683863242107283b2635382518286526532813251322130 box12112_16_gram370_run0_eq (box12112_16_gram370_run32_eq)

private def box12112_16_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram370_run32 0 0 3 6 (-19883711533846) false).map Grid.toRows)
private def box12112_16_gram370_left : Option (Grid 12) := box12112_16_gram370_leftRows.map Grid.ofRows
private theorem box12112_16_gram370_left_eq : splitChild? row12112Orientation.signs box12112_16_gram370_run32 0 0 3 6 (-19883711533846) false = box12112_16_gram370_left := by decide +kernel

private def box12112_16_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram370_run32 0 0 3 6 (-19883711533846) true).map Grid.toRows)
private def box12112_16_gram370_right : Option (Grid 12) := box12112_16_gram370_rightRows.map Grid.ofRows
private theorem box12112_16_gram370_right_eq : splitChild? row12112Orientation.signs box12112_16_gram370_run32 0 0 3 6 (-19883711533846) true = box12112_16_gram370_right := by decide +kernel

private def box12112_16_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram370_left.bind (run row12112Orientation.signs 30 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372653261326032))).map Grid.toRows)
private def box12112_16_gram371_run0 : Option (Grid 12) := box12112_16_gram371_run0Rows.map Grid.ofRows
private theorem box12112_16_gram371_run0_eq : (box12112_16_gram370_left.bind (run row12112Orientation.signs 30 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372653261326032)) = box12112_16_gram371_run0 := by decide +kernel

private theorem box12112_16_gram371_run : box12112_16_gram370_left.bind (run row12112Orientation.signs 30 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372653261326032) = box12112_16_gram371_run0 :=
  box12112_16_gram371_run0_eq

private def box12112_16_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram371_run0 0 0 2 8 (-79948863757265) false).map Grid.toRows)
private def box12112_16_gram371_left : Option (Grid 12) := box12112_16_gram371_leftRows.map Grid.ofRows
private theorem box12112_16_gram371_left_eq : splitChild? row12112Orientation.signs box12112_16_gram371_run0 0 0 2 8 (-79948863757265) false = box12112_16_gram371_left := by decide +kernel

private def box12112_16_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram371_run0 0 0 2 8 (-79948863757265) true).map Grid.toRows)
private def box12112_16_gram371_right : Option (Grid 12) := box12112_16_gram371_rightRows.map Grid.ofRows
private theorem box12112_16_gram371_right_eq : splitChild? row12112Orientation.signs box12112_16_gram371_run0 0 0 2 8 (-79948863757265) true = box12112_16_gram371_right := by decide +kernel

private def box12112_16_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram371_left.bind (run row12112Orientation.signs 32 0x61a4a6b3a132a3b6a653a321a3b7a285a182a352a251a821a8b5b873b563a182b372a251a821a8b5a194b873b563b2639182b372a2519286a1947283b263658253829182518286328132))).map Grid.toRows)
private def box12112_16_gram372_run0 : Option (Grid 12) := box12112_16_gram372_run0Rows.map Grid.ofRows
private theorem box12112_16_gram372_run0_eq : (box12112_16_gram371_left.bind (run row12112Orientation.signs 32 0x61a4a6b3a132a3b6a653a321a3b7a285a182a352a251a821a8b5b873b563a182b372a251a821a8b5a194b873b563b2639182b372a2519286a1947283b263658253829182518286328132)) = box12112_16_gram372_run0 := by decide +kernel

private def box12112_16_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram372_run0.bind (run row12112Orientation.signs 5 0x61a4a6b3a132a3b6a653))).map Grid.toRows)
private def box12112_16_gram372_run32 : Option (Grid 12) := box12112_16_gram372_run32Rows.map Grid.ofRows
private theorem box12112_16_gram372_run32_eq : (box12112_16_gram372_run0.bind (run row12112Orientation.signs 5 0x61a4a6b3a132a3b6a653)) = box12112_16_gram372_run32 := by decide +kernel

private theorem box12112_16_gram372_run : box12112_16_gram371_left.bind (run row12112Orientation.signs 37 0x61a4a6b3a132a3b6a653a321a3b7a285a182a352a251a821a8b5b873b563a182b372a251a821a8b5a194b873b563b2639182b372a2519286a1947283b263658253829182518286328132) = box12112_16_gram372_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x61a4a6b3a132a3b6a653a321a3b7a285a182a352a251a821a8b5b873b563a182b372a251a821a8b5a194b873b563b2639182b372a2519286a1947283b263658253829182518286328132 box12112_16_gram372_run0_eq (box12112_16_gram372_run32_eq)

def box12112_16_gram372 : Tree 12 := .close 37 0x61a4a6b3a132a3b6a653a321a3b7a285a182a352a251a821a8b5b873b563a182b372a251a821a8b5a194b873b563b2639182b372a2519286a1947283b263658253829182518286328132
private theorem box12112_16_gram372_checked : box12112_16_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram371_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram372_run (by decide +kernel)

private def box12112_16_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram371_right.bind (run row12112Orientation.signs 8 0x61949184918284216480428580638132))).map Grid.toRows)
private def box12112_16_gram373_run0 : Option (Grid 12) := box12112_16_gram373_run0Rows.map Grid.ofRows
private theorem box12112_16_gram373_run0_eq : (box12112_16_gram371_right.bind (run row12112Orientation.signs 8 0x61949184918284216480428580638132)) = box12112_16_gram373_run0 := by decide +kernel

private theorem box12112_16_gram373_run : box12112_16_gram371_right.bind (run row12112Orientation.signs 8 0x61949184918284216480428580638132) = box12112_16_gram373_run0 :=
  box12112_16_gram373_run0_eq

def box12112_16_gram373 : Tree 12 := .close 8 0x61949184918284216480428580638132
private theorem box12112_16_gram373_checked : box12112_16_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram371_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram373_run (by decide +kernel)

def box12112_16_gram371 : Tree 12 := .split 30 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372653261326032 2 8 (-79948863757265) box12112_16_gram372 box12112_16_gram373
private theorem box12112_16_gram371_checked : box12112_16_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram370_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram371_run box12112_16_gram371_left_eq box12112_16_gram371_right_eq box12112_16_gram372_checked box12112_16_gram373_checked

private def box12112_16_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram370_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b5a3b5639182a321a310a0b8a3b653869286a8b5a285a194b8738673b563b0638063a18291826532b132a251b38753869286a8b5a19476b3b8738673b863b563b26391826532b3875386928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863a052b387b873b8635082b387b873b8638063b372863265326032))).map Grid.toRows)
private def box12112_16_gram374_run0 : Option (Grid 12) := box12112_16_gram374_run0Rows.map Grid.ofRows
private theorem box12112_16_gram374_run0_eq : (box12112_16_gram370_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b5a3b5639182a321a310a0b8a3b653869286a8b5a285a194b8738673b563b0638063a18291826532b132a251b38753869286a8b5a19476b3b8738673b863b563b26391826532b3875386928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863a052b387b873b8635082b387b873b8638063b372863265326032)) = box12112_16_gram374_run0 := by decide +kernel

private def box12112_16_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram374_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a194b5a3b5639182a321a310a0b8a3b653869286a8b5a285a194b8738673b563b0638063a18291826532b132a251b38753869286a8b5a19476b3b8738673b863b563b263))).map Grid.toRows)
private def box12112_16_gram374_run32 : Option (Grid 12) := box12112_16_gram374_run32Rows.map Grid.ofRows
private theorem box12112_16_gram374_run32_eq : (box12112_16_gram374_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a194b5a3b5639182a321a310a0b8a3b653869286a8b5a285a194b8738673b563b0638063a18291826532b132a251b38753869286a8b5a19476b3b8738673b863b563b263)) = box12112_16_gram374_run32 := by decide +kernel

private def box12112_16_gram374_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram374_run32.bind (run row12112Orientation.signs 4 0x51bab1a5a194b5a3))).map Grid.toRows)
private def box12112_16_gram374_run64 : Option (Grid 12) := box12112_16_gram374_run64Rows.map Grid.ofRows
private theorem box12112_16_gram374_run64_eq : (box12112_16_gram374_run32.bind (run row12112Orientation.signs 4 0x51bab1a5a194b5a3)) = box12112_16_gram374_run64 := by decide +kernel

private theorem box12112_16_gram374_run : box12112_16_gram370_right.bind (run row12112Orientation.signs 68 0x51bab1a5a194b5a3b5639182a321a310a0b8a3b653869286a8b5a285a194b8738673b563b0638063a18291826532b132a251b38753869286a8b5a19476b3b8738673b863b563b26391826532b3875386928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863a052b387b873b8635082b387b873b8638063b372863265326032) = box12112_16_gram374_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0x51bab1a5a194b5a3b5639182a321a310a0b8a3b653869286a8b5a285a194b8738673b563b0638063a18291826532b132a251b38753869286a8b5a19476b3b8738673b863b563b26391826532b3875386928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863a052b387b873b8635082b387b873b8638063b372863265326032 box12112_16_gram374_run0_eq (run_from_eq row12112Orientation.signs 32 4 0x51bab1a5a194b5a3b5639182a321a310a0b8a3b653869286a8b5a285a194b8738673b563b0638063a18291826532b132a251b38753869286a8b5a19476b3b8738673b863b563b263 box12112_16_gram374_run32_eq (box12112_16_gram374_run64_eq))

def box12112_16_gram374 : Tree 12 := .close 68 0x51bab1a5a194b5a3b5639182a321a310a0b8a3b653869286a8b5a285a194b8738673b563b0638063a18291826532b132a251b38753869286a8b5a19476b3b8738673b863b563b26391826532b3875386928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863a052b387b873b8635082b387b873b8638063b372863265326032
private theorem box12112_16_gram374_checked : box12112_16_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram370_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram374_run (by decide +kernel)

def box12112_16_gram370 : Tree 12 := .split 34 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b1657683863242107283b2635382518286526532813251322130 3 6 (-19883711533846) box12112_16_gram371 box12112_16_gram374
private theorem box12112_16_gram370_checked : box12112_16_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram368_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram370_run box12112_16_gram370_left_eq box12112_16_gram370_right_eq box12112_16_gram371_checked box12112_16_gram374_checked

def box12112_16_gram368 : Tree 12 := .split 1 0x8652 2 3 (70890125179713) box12112_16_gram369 box12112_16_gram370
private theorem box12112_16_gram368_checked : box12112_16_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram348_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram368_run box12112_16_gram368_left_eq box12112_16_gram368_right_eq box12112_16_gram369_checked box12112_16_gram370_checked

def box12112_16_gram348 : Tree 12 := .split 4 0x5120726350636532 2 8 (-91492429629099) box12112_16_gram349 box12112_16_gram368
theorem box12112_16_gram348_checked : box12112_16_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram347_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram348_run box12112_16_gram348_left_eq box12112_16_gram348_right_eq box12112_16_gram349_checked box12112_16_gram368_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
