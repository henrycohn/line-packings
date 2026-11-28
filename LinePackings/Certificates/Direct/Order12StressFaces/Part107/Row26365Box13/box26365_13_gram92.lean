module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

/-! # Gram checks for row 26365 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_13_gram92_run : box26365_13_gram56_right.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram56_right :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram56_right

private def box26365_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram56_right 0 0 2 4 (-122399335048425) false).map Grid.toRows)
private def box26365_13_gram92_left : Option (Grid 12) := box26365_13_gram92_leftRows.map Grid.ofRows
private theorem box26365_13_gram92_left_eq : splitChild? row26365Orientation.signs box26365_13_gram56_right 0 0 2 4 (-122399335048425) false = box26365_13_gram92_left := by decide +kernel

private def box26365_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram56_right 0 0 2 4 (-122399335048425) true).map Grid.toRows)
private def box26365_13_gram92_right : Option (Grid 12) := box26365_13_gram92_rightRows.map Grid.ofRows
private theorem box26365_13_gram92_right_eq : splitChild? row26365Orientation.signs box26365_13_gram56_right 0 0 2 4 (-122399335048425) true = box26365_13_gram92_right := by decide +kernel

private def box26365_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram92_left.bind (run row26365Orientation.signs 18 0xa2615321a1865293a821a2615321a1656593634063945293964260428432913232402140))).map Grid.toRows)
private def box26365_13_gram93_run0 : Option (Grid 12) := box26365_13_gram93_run0Rows.map Grid.ofRows
private theorem box26365_13_gram93_run0_eq : (box26365_13_gram92_left.bind (run row26365Orientation.signs 18 0xa2615321a1865293a821a2615321a1656593634063945293964260428432913232402140)) = box26365_13_gram93_run0 := by decide +kernel

private theorem box26365_13_gram93_run : box26365_13_gram92_left.bind (run row26365Orientation.signs 18 0xa2615321a1865293a821a2615321a1656593634063945293964260428432913232402140) = box26365_13_gram93_run0 :=
  box26365_13_gram93_run0_eq

private def box26365_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram93_run0 0 0 2 9 (-129650994827279) false).map Grid.toRows)
private def box26365_13_gram93_left : Option (Grid 12) := box26365_13_gram93_leftRows.map Grid.ofRows
private theorem box26365_13_gram93_left_eq : splitChild? row26365Orientation.signs box26365_13_gram93_run0 0 0 2 9 (-129650994827279) false = box26365_13_gram93_left := by decide +kernel

private def box26365_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram93_run0 0 0 2 9 (-129650994827279) true).map Grid.toRows)
private def box26365_13_gram93_right : Option (Grid 12) := box26365_13_gram93_rightRows.map Grid.ofRows
private theorem box26365_13_gram93_right_eq : splitChild? row26365Orientation.signs box26365_13_gram93_run0 0 0 2 9 (-129650994827279) true = box26365_13_gram93_right := by decide +kernel

private def box26365_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram93_left.bind (run row26365Orientation.signs 32 0x1083804380a1a04181a6a186a195a962a061a251964091406140a29791a5a195219460945293a953a043a96293419041a29791a5a395a953a962a251a3215321a297a386a1865293a953a821a3215321a297a3865293a953a951a251a821a3215321a021a297a386a1865293a253a951a82153219140a297a386a186a16563946593529396429042a821))).map Grid.toRows)
private def box26365_13_gram94_run0 : Option (Grid 12) := box26365_13_gram94_run0Rows.map Grid.ofRows
private theorem box26365_13_gram94_run0_eq : (box26365_13_gram93_left.bind (run row26365Orientation.signs 32 0x1083804380a1a04181a6a186a195a962a061a251964091406140a29791a5a195219460945293a953a043a96293419041a29791a5a395a953a962a251a3215321a297a386a1865293a953a821a3215321a297a3865293a953a951a251a821a3215321a021a297a386a1865293a253a951a82153219140a297a386a186a16563946593529396429042a821)) = box26365_13_gram94_run0 := by decide +kernel

private def box26365_13_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram94_run0.bind (run row26365Orientation.signs 32 0x1083804380a1a04181a6a186a195a962a061a251964091406140a29791a5a195219460945293a953a043a96293419041a29791a5a395a953a962a251a3215321a297a386a1865293a953))).map Grid.toRows)
private def box26365_13_gram94_run32 : Option (Grid 12) := box26365_13_gram94_run32Rows.map Grid.ofRows
private theorem box26365_13_gram94_run32_eq : (box26365_13_gram94_run0.bind (run row26365Orientation.signs 32 0x1083804380a1a04181a6a186a195a962a061a251964091406140a29791a5a195219460945293a953a043a96293419041a29791a5a395a953a962a251a3215321a297a386a1865293a953)) = box26365_13_gram94_run32 := by decide +kernel

private def box26365_13_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram94_run32.bind (run row26365Orientation.signs 5 0x1083804380a1a04181a6))).map Grid.toRows)
private def box26365_13_gram94_run64 : Option (Grid 12) := box26365_13_gram94_run64Rows.map Grid.ofRows
private theorem box26365_13_gram94_run64_eq : (box26365_13_gram94_run32.bind (run row26365Orientation.signs 5 0x1083804380a1a04181a6)) = box26365_13_gram94_run64 := by decide +kernel

private theorem box26365_13_gram94_run : box26365_13_gram93_left.bind (run row26365Orientation.signs 69 0x1083804380a1a04181a6a186a195a962a061a251964091406140a29791a5a195219460945293a953a043a96293419041a29791a5a395a953a962a251a3215321a297a386a1865293a953a821a3215321a297a3865293a953a951a251a821a3215321a021a297a386a1865293a253a951a82153219140a297a386a186a16563946593529396429042a821) = box26365_13_gram94_run64 :=
  run_from_eq row26365Orientation.signs 32 37 0x1083804380a1a04181a6a186a195a962a061a251964091406140a29791a5a195219460945293a953a043a96293419041a29791a5a395a953a962a251a3215321a297a386a1865293a953a821a3215321a297a3865293a953a951a251a821a3215321a021a297a386a1865293a253a951a82153219140a297a386a186a16563946593529396429042a821 box26365_13_gram94_run0_eq (run_from_eq row26365Orientation.signs 32 5 0x1083804380a1a04181a6a186a195a962a061a251964091406140a29791a5a195219460945293a953a043a96293419041a29791a5a395a953a962a251a3215321a297a386a1865293a953 box26365_13_gram94_run32_eq (box26365_13_gram94_run64_eq))

def box26365_13_gram94 : Tree 12 := .close 69 0x1083804380a1a04181a6a186a195a962a061a251964091406140a29791a5a195219460945293a953a043a96293419041a29791a5a395a953a962a251a3215321a297a386a1865293a953a821a3215321a297a3865293a953a951a251a821a3215321a021a297a386a1865293a253a951a82153219140a297a386a186a16563946593529396429042a821
private theorem box26365_13_gram94_checked : box26365_13_gram94.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram93_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram94_run (by decide +kernel)

private def box26365_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram93_right.bind (run row26365Orientation.signs 32 0xa081a041a431a031803181a6a386a186a395a195a953a962a251a821a321a297a386a186a195a953a962a251a821a3215321a297a386a186a16565935293a953a951a251a051a821a321502193409140a386a186a276a165639465935293769296429042a821))).map Grid.toRows)
private def box26365_13_gram95_run0 : Option (Grid 12) := box26365_13_gram95_run0Rows.map Grid.ofRows
private theorem box26365_13_gram95_run0_eq : (box26365_13_gram93_right.bind (run row26365Orientation.signs 32 0xa081a041a431a031803181a6a386a186a395a195a953a962a251a821a321a297a386a186a195a953a962a251a821a3215321a297a386a186a16565935293a953a951a251a051a821a321502193409140a386a186a276a165639465935293769296429042a821)) = box26365_13_gram95_run0 := by decide +kernel

private def box26365_13_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram95_run0.bind (run row26365Orientation.signs 19 0xa081a041a431a031803181a6a386a186a395a195a953a962a251a821a321a297a386a186a195))).map Grid.toRows)
private def box26365_13_gram95_run32 : Option (Grid 12) := box26365_13_gram95_run32Rows.map Grid.ofRows
private theorem box26365_13_gram95_run32_eq : (box26365_13_gram95_run0.bind (run row26365Orientation.signs 19 0xa081a041a431a031803181a6a386a186a395a195a953a962a251a821a321a297a386a186a195)) = box26365_13_gram95_run32 := by decide +kernel

private theorem box26365_13_gram95_run : box26365_13_gram93_right.bind (run row26365Orientation.signs 51 0xa081a041a431a031803181a6a386a186a395a195a953a962a251a821a321a297a386a186a195a953a962a251a821a3215321a297a386a186a16565935293a953a951a251a051a821a321502193409140a386a186a276a165639465935293769296429042a821) = box26365_13_gram95_run32 :=
  run_from_eq row26365Orientation.signs 32 19 0xa081a041a431a031803181a6a386a186a395a195a953a962a251a821a321a297a386a186a195a953a962a251a821a3215321a297a386a186a16565935293a953a951a251a051a821a321502193409140a386a186a276a165639465935293769296429042a821 box26365_13_gram95_run0_eq (box26365_13_gram95_run32_eq)

def box26365_13_gram95 : Tree 12 := .close 51 0xa081a041a431a031803181a6a386a186a395a195a953a962a251a821a321a297a386a186a195a953a962a251a821a3215321a297a386a186a16565935293a953a951a251a051a821a321502193409140a386a186a276a165639465935293769296429042a821
private theorem box26365_13_gram95_checked : box26365_13_gram95.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram95_run (by decide +kernel)

def box26365_13_gram93 : Tree 12 := .split 18 0xa2615321a1865293a821a2615321a1656593634063945293964260428432913232402140 2 9 (-129650994827279) box26365_13_gram94 box26365_13_gram95
private theorem box26365_13_gram93_checked : box26365_13_gram93.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram92_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram93_run box26365_13_gram93_left_eq box26365_13_gram93_right_eq box26365_13_gram94_checked box26365_13_gram95_checked

private def box26365_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram92_right.bind (run row26365Orientation.signs 1 0xa264))).map Grid.toRows)
private def box26365_13_gram96_run0 : Option (Grid 12) := box26365_13_gram96_run0Rows.map Grid.ofRows
private theorem box26365_13_gram96_run0_eq : (box26365_13_gram92_right.bind (run row26365Orientation.signs 1 0xa264)) = box26365_13_gram96_run0 := by decide +kernel

private theorem box26365_13_gram96_run : box26365_13_gram92_right.bind (run row26365Orientation.signs 1 0xa264) = box26365_13_gram96_run0 :=
  box26365_13_gram96_run0_eq

private def box26365_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram96_run0 0 0 2 9 (-129650994827279) false).map Grid.toRows)
private def box26365_13_gram96_left : Option (Grid 12) := box26365_13_gram96_leftRows.map Grid.ofRows
private theorem box26365_13_gram96_left_eq : splitChild? row26365Orientation.signs box26365_13_gram96_run0 0 0 2 9 (-129650994827279) false = box26365_13_gram96_left := by decide +kernel

private def box26365_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram96_run0 0 0 2 9 (-129650994827279) true).map Grid.toRows)
private def box26365_13_gram96_right : Option (Grid 12) := box26365_13_gram96_rightRows.map Grid.ofRows
private theorem box26365_13_gram96_right_eq : splitChild? row26365Orientation.signs box26365_13_gram96_run0 0 0 2 9 (-129650994827279) true = box26365_13_gram96_right := by decide +kernel

private def box26365_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram96_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_13_gram97_run0 : Option (Grid 12) := box26365_13_gram97_run0Rows.map Grid.ofRows
private theorem box26365_13_gram97_run0_eq : (box26365_13_gram96_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_13_gram97_run0 := by decide +kernel

private theorem box26365_13_gram97_run : box26365_13_gram96_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_13_gram97_run0 :=
  box26365_13_gram97_run0_eq

private def box26365_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram97_run0 0 0 2 4 (-114718709138019) false).map Grid.toRows)
private def box26365_13_gram97_left : Option (Grid 12) := box26365_13_gram97_leftRows.map Grid.ofRows
private theorem box26365_13_gram97_left_eq : splitChild? row26365Orientation.signs box26365_13_gram97_run0 0 0 2 4 (-114718709138019) false = box26365_13_gram97_left := by decide +kernel

private def box26365_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram97_run0 0 0 2 4 (-114718709138019) true).map Grid.toRows)
private def box26365_13_gram97_right : Option (Grid 12) := box26365_13_gram97_rightRows.map Grid.ofRows
private theorem box26365_13_gram97_right_eq : splitChild? row26365Orientation.signs box26365_13_gram97_run0 0 0 2 4 (-114718709138019) true = box26365_13_gram97_right := by decide +kernel

private def box26365_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram97_left.bind (run row26365Orientation.signs 32 0xa297a165a95365a1a251a321a386a186a821a297a953a251a3215321a297a386a186a953a821a297a38661945293a953a261a951a821a32153219140a386a186a276a16561946593529376429041a82153219140a276a16563942194a264659352937692749263929072964276427042913232402140))).map Grid.toRows)
private def box26365_13_gram98_run0 : Option (Grid 12) := box26365_13_gram98_run0Rows.map Grid.ofRows
private theorem box26365_13_gram98_run0_eq : (box26365_13_gram97_left.bind (run row26365Orientation.signs 32 0xa297a165a95365a1a251a321a386a186a821a297a953a251a3215321a297a386a186a953a821a297a38661945293a953a261a951a821a32153219140a386a186a276a16561946593529376429041a82153219140a276a16563942194a264659352937692749263929072964276427042913232402140)) = box26365_13_gram98_run0 := by decide +kernel

private def box26365_13_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram98_run0.bind (run row26365Orientation.signs 27 0xa297a165a95365a1a251a321a386a186a821a297a953a251a3215321a297a386a186a953a821a297a38661945293a953a261a951a821))).map Grid.toRows)
private def box26365_13_gram98_run32 : Option (Grid 12) := box26365_13_gram98_run32Rows.map Grid.ofRows
private theorem box26365_13_gram98_run32_eq : (box26365_13_gram98_run0.bind (run row26365Orientation.signs 27 0xa297a165a95365a1a251a321a386a186a821a297a953a251a3215321a297a386a186a953a821a297a38661945293a953a261a951a821)) = box26365_13_gram98_run32 := by decide +kernel

private theorem box26365_13_gram98_run : box26365_13_gram97_left.bind (run row26365Orientation.signs 59 0xa297a165a95365a1a251a321a386a186a821a297a953a251a3215321a297a386a186a953a821a297a38661945293a953a261a951a821a32153219140a386a186a276a16561946593529376429041a82153219140a276a16563942194a264659352937692749263929072964276427042913232402140) = box26365_13_gram98_run32 :=
  run_from_eq row26365Orientation.signs 32 27 0xa297a165a95365a1a251a321a386a186a821a297a953a251a3215321a297a386a186a953a821a297a38661945293a953a261a951a821a32153219140a386a186a276a16561946593529376429041a82153219140a276a16563942194a264659352937692749263929072964276427042913232402140 box26365_13_gram98_run0_eq (box26365_13_gram98_run32_eq)

private def box26365_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram98_run32 0 0 2 9 (-135315922756443) false).map Grid.toRows)
private def box26365_13_gram98_left : Option (Grid 12) := box26365_13_gram98_leftRows.map Grid.ofRows
private theorem box26365_13_gram98_left_eq : splitChild? row26365Orientation.signs box26365_13_gram98_run32 0 0 2 9 (-135315922756443) false = box26365_13_gram98_left := by decide +kernel

private def box26365_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram98_run32 0 0 2 9 (-135315922756443) true).map Grid.toRows)
private def box26365_13_gram98_right : Option (Grid 12) := box26365_13_gram98_rightRows.map Grid.ofRows
private theorem box26365_13_gram98_right_eq : splitChild? row26365Orientation.signs box26365_13_gram98_run32 0 0 2 9 (-135315922756443) true = box26365_13_gram98_right := by decide +kernel

private def box26365_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram98_left.bind (run row26365Orientation.signs 29 0xa195a962a25191402140a18691a5619421945293a9629041a821a29791a5a953a962a2515321a386a18661945293a8219140a297639290729642))).map Grid.toRows)
private def box26365_13_gram99_run0 : Option (Grid 12) := box26365_13_gram99_run0Rows.map Grid.ofRows
private theorem box26365_13_gram99_run0_eq : (box26365_13_gram98_left.bind (run row26365Orientation.signs 29 0xa195a962a25191402140a18691a5619421945293a9629041a821a29791a5a953a962a2515321a386a18661945293a8219140a297639290729642)) = box26365_13_gram99_run0 := by decide +kernel

private theorem box26365_13_gram99_run : box26365_13_gram98_left.bind (run row26365Orientation.signs 29 0xa195a962a25191402140a18691a5619421945293a9629041a821a29791a5a953a962a2515321a386a18661945293a8219140a297639290729642) = box26365_13_gram99_run0 :=
  box26365_13_gram99_run0_eq

def box26365_13_gram99 : Tree 12 := .close 29 0xa195a962a25191402140a18691a5619421945293a9629041a821a29791a5a953a962a2515321a386a18661945293a8219140a297639290729642
private theorem box26365_13_gram99_checked : box26365_13_gram99.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram98_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram99_run (by decide +kernel)

private def box26365_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram98_right.bind (run row26365Orientation.signs 28 0x823132402140321081a6a19561942194a962a251a18691a561945293a962a251a82153219140a186a276619421945293769290729642a821))).map Grid.toRows)
private def box26365_13_gram100_run0 : Option (Grid 12) := box26365_13_gram100_run0Rows.map Grid.ofRows
private theorem box26365_13_gram100_run0_eq : (box26365_13_gram98_right.bind (run row26365Orientation.signs 28 0x823132402140321081a6a19561942194a962a251a18691a561945293a962a251a82153219140a186a276619421945293769290729642a821)) = box26365_13_gram100_run0 := by decide +kernel

private theorem box26365_13_gram100_run : box26365_13_gram98_right.bind (run row26365Orientation.signs 28 0x823132402140321081a6a19561942194a962a251a18691a561945293a962a251a82153219140a186a276619421945293769290729642a821) = box26365_13_gram100_run0 :=
  box26365_13_gram100_run0_eq

def box26365_13_gram100 : Tree 12 := .close 28 0x823132402140321081a6a19561942194a962a251a18691a561945293a962a251a82153219140a186a276619421945293769290729642a821
private theorem box26365_13_gram100_checked : box26365_13_gram100.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram98_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram100_run (by decide +kernel)

def box26365_13_gram98 : Tree 12 := .split 59 0xa297a165a95365a1a251a321a386a186a821a297a953a251a3215321a297a386a186a953a821a297a38661945293a953a261a951a821a32153219140a386a186a276a16561946593529376429041a82153219140a276a16563942194a264659352937692749263929072964276427042913232402140 2 9 (-135315922756443) box26365_13_gram99 box26365_13_gram100
private theorem box26365_13_gram98_checked : box26365_13_gram98.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram97_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram98_run box26365_13_gram98_left_eq box26365_13_gram98_right_eq box26365_13_gram99_checked box26365_13_gram100_checked

private def box26365_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram97_right.bind (run row26365Orientation.signs 24 0xa297a261a951a1866194a82191402194907290419130a276a1656593709290727062764263406394a264749260929642))).map Grid.toRows)
private def box26365_13_gram101_run0 : Option (Grid 12) := box26365_13_gram101_run0Rows.map Grid.ofRows
private theorem box26365_13_gram101_run0_eq : (box26365_13_gram97_right.bind (run row26365Orientation.signs 24 0xa297a261a951a1866194a82191402194907290419130a276a1656593709290727062764263406394a264749260929642)) = box26365_13_gram101_run0 := by decide +kernel

private theorem box26365_13_gram101_run : box26365_13_gram97_right.bind (run row26365Orientation.signs 24 0xa297a261a951a1866194a82191402194907290419130a276a1656593709290727062764263406394a264749260929642) = box26365_13_gram101_run0 :=
  box26365_13_gram101_run0_eq

private def box26365_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram101_run0 0 0 2 9 (-135315922756443) false).map Grid.toRows)
private def box26365_13_gram101_left : Option (Grid 12) := box26365_13_gram101_leftRows.map Grid.ofRows
private theorem box26365_13_gram101_left_eq : splitChild? row26365Orientation.signs box26365_13_gram101_run0 0 0 2 9 (-135315922756443) false = box26365_13_gram101_left := by decide +kernel

private def box26365_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram101_run0 0 0 2 9 (-135315922756443) true).map Grid.toRows)
private def box26365_13_gram101_right : Option (Grid 12) := box26365_13_gram101_rightRows.map Grid.ofRows
private theorem box26365_13_gram101_right_eq : splitChild? row26365Orientation.signs box26365_13_gram101_run0 0 0 2 9 (-135315922756443) true = box26365_13_gram101_right := by decide +kernel

private def box26365_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram101_left.bind (run row26365Orientation.signs 4 0x7240704274927092))).map Grid.toRows)
private def box26365_13_gram102_run0 : Option (Grid 12) := box26365_13_gram102_run0Rows.map Grid.ofRows
private theorem box26365_13_gram102_run0_eq : (box26365_13_gram101_left.bind (run row26365Orientation.signs 4 0x7240704274927092)) = box26365_13_gram102_run0 := by decide +kernel

private theorem box26365_13_gram102_run : box26365_13_gram101_left.bind (run row26365Orientation.signs 4 0x7240704274927092) = box26365_13_gram102_run0 :=
  box26365_13_gram102_run0_eq

def box26365_13_gram102 : Tree 12 := .close 4 0x7240704274927092
private theorem box26365_13_gram102_checked : box26365_13_gram102.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram101_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram102_run (by decide +kernel)

private def box26365_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram101_right.bind (run row26365Orientation.signs 32 0xa06550946574a07475936593a0935093a953769274927392639270926092907296427542a34290425491a39153915291429032909640934073409240914021407420a386a276639421947692639270926092907296429042a061a821))).map Grid.toRows)
private def box26365_13_gram103_run0 : Option (Grid 12) := box26365_13_gram103_run0Rows.map Grid.ofRows
private theorem box26365_13_gram103_run0_eq : (box26365_13_gram101_right.bind (run row26365Orientation.signs 32 0xa06550946574a07475936593a0935093a953769274927392639270926092907296427542a34290425491a39153915291429032909640934073409240914021407420a386a276639421947692639270926092907296429042a061a821)) = box26365_13_gram103_run0 := by decide +kernel

private def box26365_13_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram103_run0.bind (run row26365Orientation.signs 14 0xa06550946574a07475936593a0935093a95376927492739263927092))).map Grid.toRows)
private def box26365_13_gram103_run32 : Option (Grid 12) := box26365_13_gram103_run32Rows.map Grid.ofRows
private theorem box26365_13_gram103_run32_eq : (box26365_13_gram103_run0.bind (run row26365Orientation.signs 14 0xa06550946574a07475936593a0935093a95376927492739263927092)) = box26365_13_gram103_run32 := by decide +kernel

private theorem box26365_13_gram103_run : box26365_13_gram101_right.bind (run row26365Orientation.signs 46 0xa06550946574a07475936593a0935093a953769274927392639270926092907296427542a34290425491a39153915291429032909640934073409240914021407420a386a276639421947692639270926092907296429042a061a821) = box26365_13_gram103_run32 :=
  run_from_eq row26365Orientation.signs 32 14 0xa06550946574a07475936593a0935093a953769274927392639270926092907296427542a34290425491a39153915291429032909640934073409240914021407420a386a276639421947692639270926092907296429042a061a821 box26365_13_gram103_run0_eq (box26365_13_gram103_run32_eq)

def box26365_13_gram103 : Tree 12 := .close 46 0xa06550946574a07475936593a0935093a953769274927392639270926092907296427542a34290425491a39153915291429032909640934073409240914021407420a386a276639421947692639270926092907296429042a061a821
private theorem box26365_13_gram103_checked : box26365_13_gram103.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram101_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram103_run (by decide +kernel)

def box26365_13_gram101 : Tree 12 := .split 24 0xa297a261a951a1866194a82191402194907290419130a276a1656593709290727062764263406394a264749260929642 2 9 (-135315922756443) box26365_13_gram102 box26365_13_gram103
private theorem box26365_13_gram101_checked : box26365_13_gram101.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram97_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram101_run box26365_13_gram101_left_eq box26365_13_gram101_right_eq box26365_13_gram102_checked box26365_13_gram103_checked

def box26365_13_gram97 : Tree 12 := .split 1 0x7492 2 4 (-114718709138019) box26365_13_gram98 box26365_13_gram101
private theorem box26365_13_gram97_checked : box26365_13_gram97.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram96_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram97_run box26365_13_gram97_left_eq box26365_13_gram97_right_eq box26365_13_gram98_checked box26365_13_gram101_checked

private def box26365_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram96_right.bind (run row26365Orientation.signs 18 0xa0619072a165659370926092904163407096a27663942194769274926092964290429132))).map Grid.toRows)
private def box26365_13_gram104_run0 : Option (Grid 12) := box26365_13_gram104_run0Rows.map Grid.ofRows
private theorem box26365_13_gram104_run0_eq : (box26365_13_gram96_right.bind (run row26365Orientation.signs 18 0xa0619072a165659370926092904163407096a27663942194769274926092964290429132)) = box26365_13_gram104_run0 := by decide +kernel

private theorem box26365_13_gram104_run : box26365_13_gram96_right.bind (run row26365Orientation.signs 18 0xa0619072a165659370926092904163407096a27663942194769274926092964290429132) = box26365_13_gram104_run0 :=
  box26365_13_gram104_run0_eq

private def box26365_13_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram104_run0 0 0 2 4 (-114718709138019) false).map Grid.toRows)
private def box26365_13_gram104_left : Option (Grid 12) := box26365_13_gram104_leftRows.map Grid.ofRows
private theorem box26365_13_gram104_left_eq : splitChild? row26365Orientation.signs box26365_13_gram104_run0 0 0 2 4 (-114718709138019) false = box26365_13_gram104_left := by decide +kernel

private def box26365_13_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram104_run0 0 0 2 4 (-114718709138019) true).map Grid.toRows)
private def box26365_13_gram104_right : Option (Grid 12) := box26365_13_gram104_rightRows.map Grid.ofRows
private theorem box26365_13_gram104_right_eq : splitChild? row26365Orientation.signs box26365_13_gram104_run0 0 0 2 4 (-114718709138019) true = box26365_13_gram104_right := by decide +kernel

private def box26365_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram104_left.bind (run row26365Orientation.signs 32 0xa195a962a2512140a297a18621945293a95381435321329084609140614060929042904191a5a962a251a386a186a821a165529365a1a251a3215321a1865293a8215321a251a1865293a8215321a276a165659352937642a26153216340a18663942194529380437492609296428432a82132402140))).map Grid.toRows)
private def box26365_13_gram105_run0 : Option (Grid 12) := box26365_13_gram105_run0Rows.map Grid.ofRows
private theorem box26365_13_gram105_run0_eq : (box26365_13_gram104_left.bind (run row26365Orientation.signs 32 0xa195a962a2512140a297a18621945293a95381435321329084609140614060929042904191a5a962a251a386a186a821a165529365a1a251a3215321a1865293a8215321a251a1865293a8215321a276a165659352937642a26153216340a18663942194529380437492609296428432a82132402140)) = box26365_13_gram105_run0 := by decide +kernel

private def box26365_13_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram105_run0.bind (run row26365Orientation.signs 27 0xa195a962a2512140a297a18621945293a95381435321329084609140614060929042904191a5a962a251a386a186a821a165529365a1))).map Grid.toRows)
private def box26365_13_gram105_run32 : Option (Grid 12) := box26365_13_gram105_run32Rows.map Grid.ofRows
private theorem box26365_13_gram105_run32_eq : (box26365_13_gram105_run0.bind (run row26365Orientation.signs 27 0xa195a962a2512140a297a18621945293a95381435321329084609140614060929042904191a5a962a251a386a186a821a165529365a1)) = box26365_13_gram105_run32 := by decide +kernel

private theorem box26365_13_gram105_run : box26365_13_gram104_left.bind (run row26365Orientation.signs 59 0xa195a962a2512140a297a18621945293a95381435321329084609140614060929042904191a5a962a251a386a186a821a165529365a1a251a3215321a1865293a8215321a251a1865293a8215321a276a165659352937642a26153216340a18663942194529380437492609296428432a82132402140) = box26365_13_gram105_run32 :=
  run_from_eq row26365Orientation.signs 32 27 0xa195a962a2512140a297a18621945293a95381435321329084609140614060929042904191a5a962a251a386a186a821a165529365a1a251a3215321a1865293a8215321a251a1865293a8215321a276a165659352937642a26153216340a18663942194529380437492609296428432a82132402140 box26365_13_gram105_run0_eq (box26365_13_gram105_run32_eq)

def box26365_13_gram105 : Tree 12 := .close 59 0xa195a962a2512140a297a18621945293a95381435321329084609140614060929042904191a5a962a251a386a186a821a165529365a1a251a3215321a1865293a8215321a251a1865293a8215321a276a165659352937642a26153216340a18663942194529380437492609296428432a82132402140
private theorem box26365_13_gram105_checked : box26365_13_gram105.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram104_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram105_run (by decide +kernel)

private def box26365_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram104_right.bind (run row26365Orientation.signs 22 0xa186a1958132a871a76187613290a9609640934091407140614021407120a076219476429042704260427420))).map Grid.toRows)
private def box26365_13_gram106_run0 : Option (Grid 12) := box26365_13_gram106_run0Rows.map Grid.ofRows
private theorem box26365_13_gram106_run0_eq : (box26365_13_gram104_right.bind (run row26365Orientation.signs 22 0xa186a1958132a871a76187613290a9609640934091407140614021407120a076219476429042704260427420)) = box26365_13_gram106_run0 := by decide +kernel

private theorem box26365_13_gram106_run : box26365_13_gram104_right.bind (run row26365Orientation.signs 22 0xa186a1958132a871a76187613290a9609640934091407140614021407120a076219476429042704260427420) = box26365_13_gram106_run0 :=
  box26365_13_gram106_run0_eq

def box26365_13_gram106 : Tree 12 := .close 22 0xa186a1958132a871a76187613290a9609640934091407140614021407120a076219476429042704260427420
private theorem box26365_13_gram106_checked : box26365_13_gram106.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram104_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram106_run (by decide +kernel)

def box26365_13_gram104 : Tree 12 := .split 18 0xa0619072a165659370926092904163407096a27663942194769274926092964290429132 2 4 (-114718709138019) box26365_13_gram105 box26365_13_gram106
private theorem box26365_13_gram104_checked : box26365_13_gram104.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram96_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram104_run box26365_13_gram104_left_eq box26365_13_gram104_right_eq box26365_13_gram105_checked box26365_13_gram106_checked

def box26365_13_gram96 : Tree 12 := .split 1 0xa264 2 9 (-129650994827279) box26365_13_gram97 box26365_13_gram104
private theorem box26365_13_gram96_checked : box26365_13_gram96.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram92_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram96_run box26365_13_gram96_left_eq box26365_13_gram96_right_eq box26365_13_gram97_checked box26365_13_gram104_checked

def box26365_13_gram92 : Tree 12 := .split 0 0x0 2 4 (-122399335048425) box26365_13_gram93 box26365_13_gram96
theorem box26365_13_gram92_checked : box26365_13_gram92.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram92_run box26365_13_gram92_left_eq box26365_13_gram92_right_eq box26365_13_gram93_checked box26365_13_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
