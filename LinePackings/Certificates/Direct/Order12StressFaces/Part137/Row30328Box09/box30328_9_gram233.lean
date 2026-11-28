module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

/-! # Gram checks for row 30328 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_9_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram83_right.bind (run row30328Orientation.signs 5 0xba75605265b775a665a7))).map Grid.toRows)
private def box30328_9_gram233_run0 : Option (Grid 12) := box30328_9_gram233_run0Rows.map Grid.ofRows
private theorem box30328_9_gram233_run0_eq : (box30328_9_gram83_right.bind (run row30328Orientation.signs 5 0xba75605265b775a665a7)) = box30328_9_gram233_run0 := by decide +kernel

private theorem box30328_9_gram233_run : box30328_9_gram83_right.bind (run row30328Orientation.signs 5 0xba75605265b775a665a7) = box30328_9_gram233_run0 :=
  box30328_9_gram233_run0_eq

private def box30328_9_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram233_run0 0 0 0 5 (158837298165003) false).map Grid.toRows)
private def box30328_9_gram233_left : Option (Grid 12) := box30328_9_gram233_leftRows.map Grid.ofRows
private theorem box30328_9_gram233_left_eq : splitChild? row30328Orientation.signs box30328_9_gram233_run0 0 0 0 5 (158837298165003) false = box30328_9_gram233_left := by decide +kernel

private def box30328_9_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram233_run0 0 0 0 5 (158837298165003) true).map Grid.toRows)
private def box30328_9_gram233_right : Option (Grid 12) := box30328_9_gram233_rightRows.map Grid.ofRows
private theorem box30328_9_gram233_right_eq : splitChild? row30328Orientation.signs box30328_9_gram233_run0 0 0 0 5 (158837298165003) true = box30328_9_gram233_right := by decide +kernel

private def box30328_9_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram233_left.bind (run row30328Orientation.signs 27 0x706565727562765272a065707560765072a670a6a0765076a6b5ba756052a05165707560a120a076a6b57065a0626052a05165702150))).map Grid.toRows)
private def box30328_9_gram234_run0 : Option (Grid 12) := box30328_9_gram234_run0Rows.map Grid.ofRows
private theorem box30328_9_gram234_run0_eq : (box30328_9_gram233_left.bind (run row30328Orientation.signs 27 0x706565727562765272a065707560765072a670a6a0765076a6b5ba756052a05165707560a120a076a6b57065a0626052a05165702150)) = box30328_9_gram234_run0 := by decide +kernel

private theorem box30328_9_gram234_run : box30328_9_gram233_left.bind (run row30328Orientation.signs 27 0x706565727562765272a065707560765072a670a6a0765076a6b5ba756052a05165707560a120a076a6b57065a0626052a05165702150) = box30328_9_gram234_run0 :=
  box30328_9_gram234_run0_eq

def box30328_9_gram234 : Tree 12 := .close 27 0x706565727562765272a065707560765072a670a6a0765076a6b5ba756052a05165707560a120a076a6b57065a0626052a05165702150
private theorem box30328_9_gram234_checked : box30328_9_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram233_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram234_run (by decide +kernel)

private def box30328_9_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram233_right.bind (run row30328Orientation.signs 2 0xa0526052))).map Grid.toRows)
private def box30328_9_gram235_run0 : Option (Grid 12) := box30328_9_gram235_run0Rows.map Grid.ofRows
private theorem box30328_9_gram235_run0_eq : (box30328_9_gram233_right.bind (run row30328Orientation.signs 2 0xa0526052)) = box30328_9_gram235_run0 := by decide +kernel

private theorem box30328_9_gram235_run : box30328_9_gram233_right.bind (run row30328Orientation.signs 2 0xa0526052) = box30328_9_gram235_run0 :=
  box30328_9_gram235_run0_eq

private def box30328_9_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram235_run0 0 0 0 7 (65241769148657) false).map Grid.toRows)
private def box30328_9_gram235_left : Option (Grid 12) := box30328_9_gram235_leftRows.map Grid.ofRows
private theorem box30328_9_gram235_left_eq : splitChild? row30328Orientation.signs box30328_9_gram235_run0 0 0 0 7 (65241769148657) false = box30328_9_gram235_left := by decide +kernel

private def box30328_9_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram235_run0 0 0 0 7 (65241769148657) true).map Grid.toRows)
private def box30328_9_gram235_right : Option (Grid 12) := box30328_9_gram235_rightRows.map Grid.ofRows
private theorem box30328_9_gram235_right_eq : splitChild? row30328Orientation.signs box30328_9_gram235_run0 0 0 0 7 (65241769148657) true = box30328_9_gram235_right := by decide +kernel

private def box30328_9_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram235_left.bind (run row30328Orientation.signs 17 0x7650652050626052657075606520506260526570506260526570652075a660526570))).map Grid.toRows)
private def box30328_9_gram236_run0 : Option (Grid 12) := box30328_9_gram236_run0Rows.map Grid.ofRows
private theorem box30328_9_gram236_run0_eq : (box30328_9_gram235_left.bind (run row30328Orientation.signs 17 0x7650652050626052657075606520506260526570506260526570652075a660526570)) = box30328_9_gram236_run0 := by decide +kernel

private theorem box30328_9_gram236_run : box30328_9_gram235_left.bind (run row30328Orientation.signs 17 0x7650652050626052657075606520506260526570506260526570652075a660526570) = box30328_9_gram236_run0 :=
  box30328_9_gram236_run0_eq

def box30328_9_gram236 : Tree 12 := .close 17 0x7650652050626052657075606520506260526570506260526570652075a660526570
private theorem box30328_9_gram236_checked : box30328_9_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram235_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram236_run (by decide +kernel)

private def box30328_9_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram235_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_9_gram237_run0 : Option (Grid 12) := box30328_9_gram237_run0Rows.map Grid.ofRows
private theorem box30328_9_gram237_run0_eq : (box30328_9_gram235_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_9_gram237_run0 := by decide +kernel

private theorem box30328_9_gram237_run : box30328_9_gram235_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_9_gram237_run0 :=
  box30328_9_gram237_run0_eq

private def box30328_9_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram237_run0 0 0 5 7 (-75305738152450) false).map Grid.toRows)
private def box30328_9_gram237_left : Option (Grid 12) := box30328_9_gram237_leftRows.map Grid.ofRows
private theorem box30328_9_gram237_left_eq : splitChild? row30328Orientation.signs box30328_9_gram237_run0 0 0 5 7 (-75305738152450) false = box30328_9_gram237_left := by decide +kernel

private def box30328_9_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram237_run0 0 0 5 7 (-75305738152450) true).map Grid.toRows)
private def box30328_9_gram237_right : Option (Grid 12) := box30328_9_gram237_rightRows.map Grid.ofRows
private theorem box30328_9_gram237_right_eq : splitChild? row30328Orientation.signs box30328_9_gram237_run0 0 0 5 7 (-75305738152450) true = box30328_9_gram237_right := by decide +kernel

private def box30328_9_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram237_left.bind (run row30328Orientation.signs 9 0xb2a672b5a6b765b7b3a7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_9_gram238_run0 : Option (Grid 12) := box30328_9_gram238_run0Rows.map Grid.ofRows
private theorem box30328_9_gram238_run0_eq : (box30328_9_gram237_left.bind (run row30328Orientation.signs 9 0xb2a672b5a6b765b7b3a7b2a687b5a6b5ba75)) = box30328_9_gram238_run0 := by decide +kernel

private theorem box30328_9_gram238_run : box30328_9_gram237_left.bind (run row30328Orientation.signs 9 0xb2a672b5a6b765b7b3a7b2a687b5a6b5ba75) = box30328_9_gram238_run0 :=
  box30328_9_gram238_run0_eq

private def box30328_9_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram238_run0 0 0 0 5 (182236180419090) false).map Grid.toRows)
private def box30328_9_gram238_left : Option (Grid 12) := box30328_9_gram238_leftRows.map Grid.ofRows
private theorem box30328_9_gram238_left_eq : splitChild? row30328Orientation.signs box30328_9_gram238_run0 0 0 0 5 (182236180419090) false = box30328_9_gram238_left := by decide +kernel

private def box30328_9_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram238_run0 0 0 0 5 (182236180419090) true).map Grid.toRows)
private def box30328_9_gram238_right : Option (Grid 12) := box30328_9_gram238_rightRows.map Grid.ofRows
private theorem box30328_9_gram238_right_eq : splitChild? row30328Orientation.signs box30328_9_gram238_run0 0 0 0 5 (182236180419090) true = box30328_9_gram238_right := by decide +kernel

private def box30328_9_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram238_left.bind (run row30328Orientation.signs 5 0x612071a5a15260522150))).map Grid.toRows)
private def box30328_9_gram239_run0 : Option (Grid 12) := box30328_9_gram239_run0Rows.map Grid.ofRows
private theorem box30328_9_gram239_run0_eq : (box30328_9_gram238_left.bind (run row30328Orientation.signs 5 0x612071a5a15260522150)) = box30328_9_gram239_run0 := by decide +kernel

private theorem box30328_9_gram239_run : box30328_9_gram238_left.bind (run row30328Orientation.signs 5 0x612071a5a15260522150) = box30328_9_gram239_run0 :=
  box30328_9_gram239_run0_eq

private def box30328_9_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram239_run0 0 0 0 7 (88640651402743) false).map Grid.toRows)
private def box30328_9_gram239_left : Option (Grid 12) := box30328_9_gram239_leftRows.map Grid.ofRows
private theorem box30328_9_gram239_left_eq : splitChild? row30328Orientation.signs box30328_9_gram239_run0 0 0 0 7 (88640651402743) false = box30328_9_gram239_left := by decide +kernel

private def box30328_9_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram239_run0 0 0 0 7 (88640651402743) true).map Grid.toRows)
private def box30328_9_gram239_right : Option (Grid 12) := box30328_9_gram239_rightRows.map Grid.ofRows
private theorem box30328_9_gram239_right_eq : splitChild? row30328Orientation.signs box30328_9_gram239_run0 0 0 0 7 (88640651402743) true = box30328_9_gram239_right := by decide +kernel

private def box30328_9_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram239_left.bind (run row30328Orientation.signs 12 0x5170756071506520712071a57265a165605272a065706170))).map Grid.toRows)
private def box30328_9_gram240_run0 : Option (Grid 12) := box30328_9_gram240_run0Rows.map Grid.ofRows
private theorem box30328_9_gram240_run0_eq : (box30328_9_gram239_left.bind (run row30328Orientation.signs 12 0x5170756071506520712071a57265a165605272a065706170)) = box30328_9_gram240_run0 := by decide +kernel

private theorem box30328_9_gram240_run : box30328_9_gram239_left.bind (run row30328Orientation.signs 12 0x5170756071506520712071a57265a165605272a065706170) = box30328_9_gram240_run0 :=
  box30328_9_gram240_run0_eq

def box30328_9_gram240 : Tree 12 := .close 12 0x5170756071506520712071a57265a165605272a065706170
private theorem box30328_9_gram240_checked : box30328_9_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram239_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram240_run (by decide +kernel)

private def box30328_9_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram239_right.bind (run row30328Orientation.signs 22 0x706360526570763063b8b376637063b863723270728582b68670873080528230327082b672a08670a0738073))).map Grid.toRows)
private def box30328_9_gram241_run0 : Option (Grid 12) := box30328_9_gram241_run0Rows.map Grid.ofRows
private theorem box30328_9_gram241_run0_eq : (box30328_9_gram239_right.bind (run row30328Orientation.signs 22 0x706360526570763063b8b376637063b863723270728582b68670873080528230327082b672a08670a0738073)) = box30328_9_gram241_run0 := by decide +kernel

private theorem box30328_9_gram241_run : box30328_9_gram239_right.bind (run row30328Orientation.signs 22 0x706360526570763063b8b376637063b863723270728582b68670873080528230327082b672a08670a0738073) = box30328_9_gram241_run0 :=
  box30328_9_gram241_run0_eq

def box30328_9_gram241 : Tree 12 := .close 22 0x706360526570763063b8b376637063b863723270728582b68670873080528230327082b672a08670a0738073
private theorem box30328_9_gram241_checked : box30328_9_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram239_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram241_run (by decide +kernel)

def box30328_9_gram239 : Tree 12 := .split 5 0x612071a5a15260522150 0 7 (88640651402743) box30328_9_gram240 box30328_9_gram241
private theorem box30328_9_gram239_checked : box30328_9_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram238_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram239_run box30328_9_gram239_left_eq box30328_9_gram239_right_eq box30328_9_gram240_checked box30328_9_gram241_checked

private def box30328_9_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram238_right.bind (run row30328Orientation.signs 6 0x60526520a052605221506520))).map Grid.toRows)
private def box30328_9_gram242_run0 : Option (Grid 12) := box30328_9_gram242_run0Rows.map Grid.ofRows
private theorem box30328_9_gram242_run0_eq : (box30328_9_gram238_right.bind (run row30328Orientation.signs 6 0x60526520a052605221506520)) = box30328_9_gram242_run0 := by decide +kernel

private theorem box30328_9_gram242_run : box30328_9_gram238_right.bind (run row30328Orientation.signs 6 0x60526520a052605221506520) = box30328_9_gram242_run0 :=
  box30328_9_gram242_run0_eq

private def box30328_9_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram242_run0 0 0 0 7 (88640651402743) false).map Grid.toRows)
private def box30328_9_gram242_left : Option (Grid 12) := box30328_9_gram242_leftRows.map Grid.ofRows
private theorem box30328_9_gram242_left_eq : splitChild? row30328Orientation.signs box30328_9_gram242_run0 0 0 0 7 (88640651402743) false = box30328_9_gram242_left := by decide +kernel

private def box30328_9_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram242_run0 0 0 0 7 (88640651402743) true).map Grid.toRows)
private def box30328_9_gram242_right : Option (Grid 12) := box30328_9_gram242_rightRows.map Grid.ofRows
private theorem box30328_9_gram242_right_eq : splitChild? row30328Orientation.signs box30328_9_gram242_run0 0 0 0 7 (88640651402743) true = box30328_9_gram242_right := by decide +kernel

private theorem box30328_9_gram243_run : box30328_9_gram242_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram242_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram242_left

private def box30328_9_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram242_left 0 0 5 7 (-95757857792950) false).map Grid.toRows)
private def box30328_9_gram243_left : Option (Grid 12) := box30328_9_gram243_leftRows.map Grid.ofRows
private theorem box30328_9_gram243_left_eq : splitChild? row30328Orientation.signs box30328_9_gram242_left 0 0 5 7 (-95757857792950) false = box30328_9_gram243_left := by decide +kernel

private def box30328_9_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram242_left 0 0 5 7 (-95757857792950) true).map Grid.toRows)
private def box30328_9_gram243_right : Option (Grid 12) := box30328_9_gram243_rightRows.map Grid.ofRows
private theorem box30328_9_gram243_right_eq : splitChild? row30328Orientation.signs box30328_9_gram242_left 0 0 5 7 (-95757857792950) true = box30328_9_gram243_right := by decide +kernel

private def box30328_9_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram243_left.bind (run row30328Orientation.signs 15 0x71303120b1a58765a152605232706520a2b5b2a6605272a0a6b765b7ba75))).map Grid.toRows)
private def box30328_9_gram244_run0 : Option (Grid 12) := box30328_9_gram244_run0Rows.map Grid.ofRows
private theorem box30328_9_gram244_run0_eq : (box30328_9_gram243_left.bind (run row30328Orientation.signs 15 0x71303120b1a58765a152605232706520a2b5b2a6605272a0a6b765b7ba75)) = box30328_9_gram244_run0 := by decide +kernel

private theorem box30328_9_gram244_run : box30328_9_gram243_left.bind (run row30328Orientation.signs 15 0x71303120b1a58765a152605232706520a2b5b2a6605272a0a6b765b7ba75) = box30328_9_gram244_run0 :=
  box30328_9_gram244_run0_eq

private def box30328_9_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram244_run0 0 0 0 5 (193935621546133) false).map Grid.toRows)
private def box30328_9_gram244_left : Option (Grid 12) := box30328_9_gram244_leftRows.map Grid.ofRows
private theorem box30328_9_gram244_left_eq : splitChild? row30328Orientation.signs box30328_9_gram244_run0 0 0 0 5 (193935621546133) false = box30328_9_gram244_left := by decide +kernel

private def box30328_9_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram244_run0 0 0 0 5 (193935621546133) true).map Grid.toRows)
private def box30328_9_gram244_right : Option (Grid 12) := box30328_9_gram244_rightRows.map Grid.ofRows
private theorem box30328_9_gram244_right_eq : splitChild? row30328Orientation.signs box30328_9_gram244_run0 0 0 0 5 (193935621546133) true = box30328_9_gram244_right := by decide +kernel

private def box30328_9_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram244_left.bind (run row30328Orientation.signs 8 0x21707250715071a57265a15265702150))).map Grid.toRows)
private def box30328_9_gram245_run0 : Option (Grid 12) := box30328_9_gram245_run0Rows.map Grid.ofRows
private theorem box30328_9_gram245_run0_eq : (box30328_9_gram244_left.bind (run row30328Orientation.signs 8 0x21707250715071a57265a15265702150)) = box30328_9_gram245_run0 := by decide +kernel

private theorem box30328_9_gram245_run : box30328_9_gram244_left.bind (run row30328Orientation.signs 8 0x21707250715071a57265a15265702150) = box30328_9_gram245_run0 :=
  box30328_9_gram245_run0_eq

def box30328_9_gram245 : Tree 12 := .close 8 0x21707250715071a57265a15265702150
private theorem box30328_9_gram245_checked : box30328_9_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram244_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram245_run (by decide +kernel)

private def box30328_9_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram244_right.bind (run row30328Orientation.signs 32 0x652060b8b0a77083807380a2a0726072b052a832a05182a08670327087608730a8b782b6a2b572b58675b275a175876580736572a37260728052a05182a03270823071207210a8b782b6a2b572b571a5867587658073a152a052b25121506520))).map Grid.toRows)
private def box30328_9_gram246_run0 : Option (Grid 12) := box30328_9_gram246_run0Rows.map Grid.ofRows
private theorem box30328_9_gram246_run0_eq : (box30328_9_gram244_right.bind (run row30328Orientation.signs 32 0x652060b8b0a77083807380a2a0726072b052a832a05182a08670327087608730a8b782b6a2b572b58675b275a175876580736572a37260728052a05182a03270823071207210a8b782b6a2b572b571a5867587658073a152a052b25121506520)) = box30328_9_gram246_run0 := by decide +kernel

private def box30328_9_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram246_run0.bind (run row30328Orientation.signs 16 0x652060b8b0a77083807380a2a0726072b052a832a05182a08670327087608730))).map Grid.toRows)
private def box30328_9_gram246_run32 : Option (Grid 12) := box30328_9_gram246_run32Rows.map Grid.ofRows
private theorem box30328_9_gram246_run32_eq : (box30328_9_gram246_run0.bind (run row30328Orientation.signs 16 0x652060b8b0a77083807380a2a0726072b052a832a05182a08670327087608730)) = box30328_9_gram246_run32 := by decide +kernel

private theorem box30328_9_gram246_run : box30328_9_gram244_right.bind (run row30328Orientation.signs 48 0x652060b8b0a77083807380a2a0726072b052a832a05182a08670327087608730a8b782b6a2b572b58675b275a175876580736572a37260728052a05182a03270823071207210a8b782b6a2b572b571a5867587658073a152a052b25121506520) = box30328_9_gram246_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x652060b8b0a77083807380a2a0726072b052a832a05182a08670327087608730a8b782b6a2b572b58675b275a175876580736572a37260728052a05182a03270823071207210a8b782b6a2b572b571a5867587658073a152a052b25121506520 box30328_9_gram246_run0_eq (box30328_9_gram246_run32_eq)

def box30328_9_gram246 : Tree 12 := .close 48 0x652060b8b0a77083807380a2a0726072b052a832a05182a08670327087608730a8b782b6a2b572b58675b275a175876580736572a37260728052a05182a03270823071207210a8b782b6a2b572b571a5867587658073a152a052b25121506520
private theorem box30328_9_gram246_checked : box30328_9_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram244_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram246_run (by decide +kernel)

def box30328_9_gram244 : Tree 12 := .split 15 0x71303120b1a58765a152605232706520a2b5b2a6605272a0a6b765b7ba75 0 5 (193935621546133) box30328_9_gram245 box30328_9_gram246
private theorem box30328_9_gram244_checked : box30328_9_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram243_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram244_run box30328_9_gram244_left_eq box30328_9_gram244_right_eq box30328_9_gram245_checked box30328_9_gram246_checked

private def box30328_9_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram243_right.bind (run row30328Orientation.signs 7 0x5062657076506520506260526570))).map Grid.toRows)
private def box30328_9_gram247_run0 : Option (Grid 12) := box30328_9_gram247_run0Rows.map Grid.ofRows
private theorem box30328_9_gram247_run0_eq : (box30328_9_gram243_right.bind (run row30328Orientation.signs 7 0x5062657076506520506260526570)) = box30328_9_gram247_run0 := by decide +kernel

private theorem box30328_9_gram247_run : box30328_9_gram243_right.bind (run row30328Orientation.signs 7 0x5062657076506520506260526570) = box30328_9_gram247_run0 :=
  box30328_9_gram247_run0_eq

def box30328_9_gram247 : Tree 12 := .close 7 0x5062657076506520506260526570
private theorem box30328_9_gram247_checked : box30328_9_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram243_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram247_run (by decide +kernel)

def box30328_9_gram243 : Tree 12 := .split 0 0x0 5 7 (-95757857792950) box30328_9_gram244 box30328_9_gram247
private theorem box30328_9_gram243_checked : box30328_9_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram242_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram243_run box30328_9_gram243_left_eq box30328_9_gram243_right_eq box30328_9_gram244_checked box30328_9_gram247_checked

private def box30328_9_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram242_right.bind (run row30328Orientation.signs 10 0x8670823080733270876572a06520a07360526520))).map Grid.toRows)
private def box30328_9_gram248_run0 : Option (Grid 12) := box30328_9_gram248_run0Rows.map Grid.ofRows
private theorem box30328_9_gram248_run0_eq : (box30328_9_gram242_right.bind (run row30328Orientation.signs 10 0x8670823080733270876572a06520a07360526520)) = box30328_9_gram248_run0 := by decide +kernel

private theorem box30328_9_gram248_run : box30328_9_gram242_right.bind (run row30328Orientation.signs 10 0x8670823080733270876572a06520a07360526520) = box30328_9_gram248_run0 :=
  box30328_9_gram248_run0_eq

private def box30328_9_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram248_run0 0 0 5 7 (-95757857792950) false).map Grid.toRows)
private def box30328_9_gram248_left : Option (Grid 12) := box30328_9_gram248_leftRows.map Grid.ofRows
private theorem box30328_9_gram248_left_eq : splitChild? row30328Orientation.signs box30328_9_gram248_run0 0 0 5 7 (-95757857792950) false = box30328_9_gram248_left := by decide +kernel

private def box30328_9_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram248_run0 0 0 5 7 (-95757857792950) true).map Grid.toRows)
private def box30328_9_gram248_right : Option (Grid 12) := box30328_9_gram248_rightRows.map Grid.ofRows
private theorem box30328_9_gram248_right_eq : splitChild? row30328Orientation.signs box30328_9_gram248_run0 0 0 5 7 (-95757857792950) true = box30328_9_gram248_right := by decide +kernel

private def box30328_9_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram248_left.bind (run row30328Orientation.signs 23 0xa860a820a8b782b6a2b58073a052867087608730b2a7a2b580738052605282a0a8b7a6b765b7b2a782b6ba758765))).map Grid.toRows)
private def box30328_9_gram249_run0 : Option (Grid 12) := box30328_9_gram249_run0Rows.map Grid.ofRows
private theorem box30328_9_gram249_run0_eq : (box30328_9_gram248_left.bind (run row30328Orientation.signs 23 0xa860a820a8b782b6a2b58073a052867087608730b2a7a2b580738052605282a0a8b7a6b765b7b2a782b6ba758765)) = box30328_9_gram249_run0 := by decide +kernel

private theorem box30328_9_gram249_run : box30328_9_gram248_left.bind (run row30328Orientation.signs 23 0xa860a820a8b782b6a2b58073a052867087608730b2a7a2b580738052605282a0a8b7a6b765b7b2a782b6ba758765) = box30328_9_gram249_run0 :=
  box30328_9_gram249_run0_eq

def box30328_9_gram249 : Tree 12 := .close 23 0xa860a820a8b782b6a2b58073a052867087608730b2a7a2b580738052605282a0a8b7a6b765b7b2a782b6ba758765
private theorem box30328_9_gram249_checked : box30328_9_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram248_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram249_run (by decide +kernel)

private def box30328_9_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram248_right.bind (run row30328Orientation.signs 19 0x652060b8b0a7708380738652b052805282a0a8b765b782b6b2a6a076a6b5ba75867587656572))).map Grid.toRows)
private def box30328_9_gram250_run0 : Option (Grid 12) := box30328_9_gram250_run0Rows.map Grid.ofRows
private theorem box30328_9_gram250_run0_eq : (box30328_9_gram248_right.bind (run row30328Orientation.signs 19 0x652060b8b0a7708380738652b052805282a0a8b765b782b6b2a6a076a6b5ba75867587656572)) = box30328_9_gram250_run0 := by decide +kernel

private theorem box30328_9_gram250_run : box30328_9_gram248_right.bind (run row30328Orientation.signs 19 0x652060b8b0a7708380738652b052805282a0a8b765b782b6b2a6a076a6b5ba75867587656572) = box30328_9_gram250_run0 :=
  box30328_9_gram250_run0_eq

def box30328_9_gram250 : Tree 12 := .close 19 0x652060b8b0a7708380738652b052805282a0a8b765b782b6b2a6a076a6b5ba75867587656572
private theorem box30328_9_gram250_checked : box30328_9_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram248_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram250_run (by decide +kernel)

def box30328_9_gram248 : Tree 12 := .split 10 0x8670823080733270876572a06520a07360526520 5 7 (-95757857792950) box30328_9_gram249 box30328_9_gram250
private theorem box30328_9_gram248_checked : box30328_9_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram242_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram248_run box30328_9_gram248_left_eq box30328_9_gram248_right_eq box30328_9_gram249_checked box30328_9_gram250_checked

def box30328_9_gram242 : Tree 12 := .split 6 0x60526520a052605221506520 0 7 (88640651402743) box30328_9_gram243 box30328_9_gram248
private theorem box30328_9_gram242_checked : box30328_9_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram238_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram242_run box30328_9_gram242_left_eq box30328_9_gram242_right_eq box30328_9_gram243_checked box30328_9_gram248_checked

def box30328_9_gram238 : Tree 12 := .split 9 0xb2a672b5a6b765b7b3a7b2a687b5a6b5ba75 0 5 (182236180419090) box30328_9_gram239 box30328_9_gram242
private theorem box30328_9_gram238_checked : box30328_9_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram237_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram238_run box30328_9_gram238_left_eq box30328_9_gram238_right_eq box30328_9_gram239_checked box30328_9_gram242_checked

private def box30328_9_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram237_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_9_gram251_run0 : Option (Grid 12) := box30328_9_gram251_run0Rows.map Grid.ofRows
private theorem box30328_9_gram251_run0_eq : (box30328_9_gram237_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_9_gram251_run0 := by decide +kernel

private theorem box30328_9_gram251_run : box30328_9_gram237_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_9_gram251_run0 :=
  box30328_9_gram251_run0_eq

def box30328_9_gram251 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_9_gram251_checked : box30328_9_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram237_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram251_run (by decide +kernel)

def box30328_9_gram237 : Tree 12 := .split 1 0xa073 5 7 (-75305738152450) box30328_9_gram238 box30328_9_gram251
private theorem box30328_9_gram237_checked : box30328_9_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram235_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram237_run box30328_9_gram237_left_eq box30328_9_gram237_right_eq box30328_9_gram238_checked box30328_9_gram251_checked

def box30328_9_gram235 : Tree 12 := .split 2 0xa0526052 0 7 (65241769148657) box30328_9_gram236 box30328_9_gram237
private theorem box30328_9_gram235_checked : box30328_9_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram233_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram235_run box30328_9_gram235_left_eq box30328_9_gram235_right_eq box30328_9_gram236_checked box30328_9_gram237_checked

def box30328_9_gram233 : Tree 12 := .split 5 0xba75605265b775a665a7 0 5 (158837298165003) box30328_9_gram234 box30328_9_gram235
theorem box30328_9_gram233_checked : box30328_9_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram83_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram233_run box30328_9_gram233_left_eq box30328_9_gram233_right_eq box30328_9_gram234_checked box30328_9_gram235_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
