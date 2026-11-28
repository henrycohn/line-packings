module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram814_right.bind (run row17503Orientation.signs 2 0xa371a041))).map Grid.toRows)
private def box17503_0_gram856_run0 : Option (Grid 11) := box17503_0_gram856_run0Rows.map Grid.ofRows
private theorem box17503_0_gram856_run0_eq : (box17503_0_gram814_right.bind (run row17503Orientation.signs 2 0xa371a041)) = box17503_0_gram856_run0 := by decide +kernel

private theorem box17503_0_gram856_run : box17503_0_gram814_right.bind (run row17503Orientation.signs 2 0xa371a041) = box17503_0_gram856_run0 :=
  box17503_0_gram856_run0_eq

private def box17503_0_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram856_run0 0 0 8 10 (-12558258973618) false).map Grid.toRows)
private def box17503_0_gram856_left : Option (Grid 11) := box17503_0_gram856_leftRows.map Grid.ofRows
private theorem box17503_0_gram856_left_eq : splitChild? row17503Orientation.signs box17503_0_gram856_run0 0 0 8 10 (-12558258973618) false = box17503_0_gram856_left := by decide +kernel

private def box17503_0_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram856_run0 0 0 8 10 (-12558258973618) true).map Grid.toRows)
private def box17503_0_gram856_right : Option (Grid 11) := box17503_0_gram856_rightRows.map Grid.ofRows
private theorem box17503_0_gram856_right_eq : splitChild? row17503Orientation.signs box17503_0_gram856_run0 0 0 8 10 (-12558258973618) true = box17503_0_gram856_right := by decide +kernel

private def box17503_0_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram856_left.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_0_gram857_run0 : Option (Grid 11) := box17503_0_gram857_run0Rows.map Grid.ofRows
private theorem box17503_0_gram857_run0_eq : (box17503_0_gram856_left.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_0_gram857_run0 := by decide +kernel

private theorem box17503_0_gram857_run : box17503_0_gram856_left.bind (run row17503Orientation.signs 1 0x91a4) = box17503_0_gram857_run0 :=
  box17503_0_gram857_run0_eq

private def box17503_0_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram857_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram857_left : Option (Grid 11) := box17503_0_gram857_leftRows.map Grid.ofRows
private theorem box17503_0_gram857_left_eq : splitChild? row17503Orientation.signs box17503_0_gram857_run0 0 0 1 8 (169508286910362) false = box17503_0_gram857_left := by decide +kernel

private def box17503_0_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram857_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram857_right : Option (Grid 11) := box17503_0_gram857_rightRows.map Grid.ofRows
private theorem box17503_0_gram857_right_eq : splitChild? row17503Orientation.signs box17503_0_gram857_run0 0 0 1 8 (169508286910362) true = box17503_0_gram857_right := by decide +kernel

private def box17503_0_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram857_left.bind (run row17503Orientation.signs 8 0x93a891a4a94191a4918393a8a94191a451a4918393a854a1a94191a451a491839381a94191a491839381a94151a8918393818031))).map Grid.toRows)
private def box17503_0_gram858_run0 : Option (Grid 11) := box17503_0_gram858_run0Rows.map Grid.ofRows
private theorem box17503_0_gram858_run0_eq : (box17503_0_gram857_left.bind (run row17503Orientation.signs 8 0x93a891a4a94191a4918393a8a94191a451a4918393a854a1a94191a451a491839381a94191a491839381a94151a8918393818031)) = box17503_0_gram858_run0 := by decide +kernel

private def box17503_0_gram858_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram858_run0.bind (run row17503Orientation.signs 8 0x93a891a4a94191a4918393a8a94191a451a4918393a854a1a94191a451a491839381a941))).map Grid.toRows)
private def box17503_0_gram858_run8 : Option (Grid 11) := box17503_0_gram858_run8Rows.map Grid.ofRows
private theorem box17503_0_gram858_run8_eq : (box17503_0_gram858_run0.bind (run row17503Orientation.signs 8 0x93a891a4a94191a4918393a8a94191a451a4918393a854a1a94191a451a491839381a941)) = box17503_0_gram858_run8 := by decide +kernel

private def box17503_0_gram858_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram858_run8.bind (run row17503Orientation.signs 8 0x93a891a4a94191a4918393a8a94191a451a49183))).map Grid.toRows)
private def box17503_0_gram858_run16 : Option (Grid 11) := box17503_0_gram858_run16Rows.map Grid.ofRows
private theorem box17503_0_gram858_run16_eq : (box17503_0_gram858_run8.bind (run row17503Orientation.signs 8 0x93a891a4a94191a4918393a8a94191a451a49183)) = box17503_0_gram858_run16 := by decide +kernel

private def box17503_0_gram858_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram858_run16.bind (run row17503Orientation.signs 2 0x93a891a4))).map Grid.toRows)
private def box17503_0_gram858_run24 : Option (Grid 11) := box17503_0_gram858_run24Rows.map Grid.ofRows
private theorem box17503_0_gram858_run24_eq : (box17503_0_gram858_run16.bind (run row17503Orientation.signs 2 0x93a891a4)) = box17503_0_gram858_run24 := by decide +kernel

private theorem box17503_0_gram858_run : box17503_0_gram857_left.bind (run row17503Orientation.signs 26 0x93a891a4a94191a4918393a8a94191a451a4918393a854a1a94191a451a491839381a94191a491839381a94151a8918393818031) = box17503_0_gram858_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x93a891a4a94191a4918393a8a94191a451a4918393a854a1a94191a451a491839381a94191a491839381a94151a8918393818031 box17503_0_gram858_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x93a891a4a94191a4918393a8a94191a451a4918393a854a1a94191a451a491839381a941 box17503_0_gram858_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x93a891a4a94191a4918393a8a94191a451a49183 box17503_0_gram858_run16_eq (box17503_0_gram858_run24_eq)))

private def box17503_0_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram858_run24 0 0 1 10 (181641217566152) false).map Grid.toRows)
private def box17503_0_gram858_left : Option (Grid 11) := box17503_0_gram858_leftRows.map Grid.ofRows
private theorem box17503_0_gram858_left_eq : splitChild? row17503Orientation.signs box17503_0_gram858_run24 0 0 1 10 (181641217566152) false = box17503_0_gram858_left := by decide +kernel

private def box17503_0_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram858_run24 0 0 1 10 (181641217566152) true).map Grid.toRows)
private def box17503_0_gram858_right : Option (Grid 11) := box17503_0_gram858_rightRows.map Grid.ofRows
private theorem box17503_0_gram858_right_eq : splitChild? row17503Orientation.signs box17503_0_gram858_run24 0 0 1 10 (181641217566152) true = box17503_0_gram858_right := by decide +kernel

private def box17503_0_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram858_left.bind (run row17503Orientation.signs 8 0xa94393a851a4a94354a14381a941903193a851a884a591a451a4918354a1a371a941))).map Grid.toRows)
private def box17503_0_gram859_run0 : Option (Grid 11) := box17503_0_gram859_run0Rows.map Grid.ofRows
private theorem box17503_0_gram859_run0_eq : (box17503_0_gram858_left.bind (run row17503Orientation.signs 8 0xa94393a851a4a94354a14381a941903193a851a884a591a451a4918354a1a371a941)) = box17503_0_gram859_run0 := by decide +kernel

private def box17503_0_gram859_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram859_run0.bind (run row17503Orientation.signs 8 0xa94393a851a4a94354a14381a941903193a8))).map Grid.toRows)
private def box17503_0_gram859_run8 : Option (Grid 11) := box17503_0_gram859_run8Rows.map Grid.ofRows
private theorem box17503_0_gram859_run8_eq : (box17503_0_gram859_run0.bind (run row17503Orientation.signs 8 0xa94393a851a4a94354a14381a941903193a8)) = box17503_0_gram859_run8 := by decide +kernel

private def box17503_0_gram859_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram859_run8.bind (run row17503Orientation.signs 1 0xa943))).map Grid.toRows)
private def box17503_0_gram859_run16 : Option (Grid 11) := box17503_0_gram859_run16Rows.map Grid.ofRows
private theorem box17503_0_gram859_run16_eq : (box17503_0_gram859_run8.bind (run row17503Orientation.signs 1 0xa943)) = box17503_0_gram859_run16 := by decide +kernel

private theorem box17503_0_gram859_run : box17503_0_gram858_left.bind (run row17503Orientation.signs 17 0xa94393a851a4a94354a14381a941903193a851a884a591a451a4918354a1a371a941) = box17503_0_gram859_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa94393a851a4a94354a14381a941903193a851a884a591a451a4918354a1a371a941 box17503_0_gram859_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa94393a851a4a94354a14381a941903193a8 box17503_0_gram859_run8_eq (box17503_0_gram859_run16_eq))

private def box17503_0_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram859_run16 0 0 8 10 (-25564640403813) false).map Grid.toRows)
private def box17503_0_gram859_left : Option (Grid 11) := box17503_0_gram859_leftRows.map Grid.ofRows
private theorem box17503_0_gram859_left_eq : splitChild? row17503Orientation.signs box17503_0_gram859_run16 0 0 8 10 (-25564640403813) false = box17503_0_gram859_left := by decide +kernel

private def box17503_0_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram859_run16 0 0 8 10 (-25564640403813) true).map Grid.toRows)
private def box17503_0_gram859_right : Option (Grid 11) := box17503_0_gram859_rightRows.map Grid.ofRows
private theorem box17503_0_gram859_right_eq : splitChild? row17503Orientation.signs box17503_0_gram859_run16 0 0 8 10 (-25564640403813) true = box17503_0_gram859_right := by decide +kernel

private def box17503_0_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram859_left.bind (run row17503Orientation.signs 5 0xa985954354a153a851a8))).map Grid.toRows)
private def box17503_0_gram860_run0 : Option (Grid 11) := box17503_0_gram860_run0Rows.map Grid.ofRows
private theorem box17503_0_gram860_run0_eq : (box17503_0_gram859_left.bind (run row17503Orientation.signs 5 0xa985954354a153a851a8)) = box17503_0_gram860_run0 := by decide +kernel

private theorem box17503_0_gram860_run : box17503_0_gram859_left.bind (run row17503Orientation.signs 5 0xa985954354a153a851a8) = box17503_0_gram860_run0 :=
  box17503_0_gram860_run0_eq

private def box17503_0_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram860_run0 0 0 1 8 (156938630867369) false).map Grid.toRows)
private def box17503_0_gram860_left : Option (Grid 11) := box17503_0_gram860_leftRows.map Grid.ofRows
private theorem box17503_0_gram860_left_eq : splitChild? row17503Orientation.signs box17503_0_gram860_run0 0 0 1 8 (156938630867369) false = box17503_0_gram860_left := by decide +kernel

private def box17503_0_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram860_run0 0 0 1 8 (156938630867369) true).map Grid.toRows)
private def box17503_0_gram860_right : Option (Grid 11) := box17503_0_gram860_rightRows.map Grid.ofRows
private theorem box17503_0_gram860_right_eq : splitChild? row17503Orientation.signs box17503_0_gram860_run0 0 0 1 8 (156938630867369) true = box17503_0_gram860_right := by decide +kernel

private def box17503_0_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram860_left.bind (run row17503Orientation.signs 8 0x8094409390529231215095a893a850a8a98591a4a9439543504384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_0_gram861_run0 : Option (Grid 11) := box17503_0_gram861_run0Rows.map Grid.ofRows
private theorem box17503_0_gram861_run0_eq : (box17503_0_gram860_left.bind (run row17503Orientation.signs 8 0x8094409390529231215095a893a850a8a98591a4a9439543504384a140a1a3814381a0818031)) = box17503_0_gram861_run0 := by decide +kernel

private def box17503_0_gram861_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram861_run0.bind (run row17503Orientation.signs 8 0x8094409390529231215095a893a850a8a98591a4a943))).map Grid.toRows)
private def box17503_0_gram861_run8 : Option (Grid 11) := box17503_0_gram861_run8Rows.map Grid.ofRows
private theorem box17503_0_gram861_run8_eq : (box17503_0_gram861_run0.bind (run row17503Orientation.signs 8 0x8094409390529231215095a893a850a8a98591a4a943)) = box17503_0_gram861_run8 := by decide +kernel

private def box17503_0_gram861_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram861_run8.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_0_gram861_run16 : Option (Grid 11) := box17503_0_gram861_run16Rows.map Grid.ofRows
private theorem box17503_0_gram861_run16_eq : (box17503_0_gram861_run8.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_0_gram861_run16 := by decide +kernel

private theorem box17503_0_gram861_run : box17503_0_gram860_left.bind (run row17503Orientation.signs 19 0x8094409390529231215095a893a850a8a98591a4a9439543504384a140a1a3814381a0818031) = box17503_0_gram861_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8094409390529231215095a893a850a8a98591a4a9439543504384a140a1a3814381a0818031 box17503_0_gram861_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8094409390529231215095a893a850a8a98591a4a943 box17503_0_gram861_run8_eq (box17503_0_gram861_run16_eq))

def box17503_0_gram861 : Tree 11 := .close 19 0x8094409390529231215095a893a850a8a98591a4a9439543504384a140a1a3814381a0818031
private theorem box17503_0_gram861_checked : box17503_0_gram861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram860_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram861_run (by decide +kernel)

private def box17503_0_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram860_right.bind (run row17503Orientation.signs 8 0x8094409390529231215095a893a851a850a891a4a9439543504384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_0_gram862_run0 : Option (Grid 11) := box17503_0_gram862_run0Rows.map Grid.ofRows
private theorem box17503_0_gram862_run0_eq : (box17503_0_gram860_right.bind (run row17503Orientation.signs 8 0x8094409390529231215095a893a851a850a891a4a9439543504384a140a1a3814381a0818031)) = box17503_0_gram862_run0 := by decide +kernel

private def box17503_0_gram862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram862_run0.bind (run row17503Orientation.signs 8 0x8094409390529231215095a893a851a850a891a4a943))).map Grid.toRows)
private def box17503_0_gram862_run8 : Option (Grid 11) := box17503_0_gram862_run8Rows.map Grid.ofRows
private theorem box17503_0_gram862_run8_eq : (box17503_0_gram862_run0.bind (run row17503Orientation.signs 8 0x8094409390529231215095a893a851a850a891a4a943)) = box17503_0_gram862_run8 := by decide +kernel

private def box17503_0_gram862_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram862_run8.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_0_gram862_run16 : Option (Grid 11) := box17503_0_gram862_run16Rows.map Grid.ofRows
private theorem box17503_0_gram862_run16_eq : (box17503_0_gram862_run8.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_0_gram862_run16 := by decide +kernel

private theorem box17503_0_gram862_run : box17503_0_gram860_right.bind (run row17503Orientation.signs 19 0x8094409390529231215095a893a851a850a891a4a9439543504384a140a1a3814381a0818031) = box17503_0_gram862_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8094409390529231215095a893a851a850a891a4a9439543504384a140a1a3814381a0818031 box17503_0_gram862_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8094409390529231215095a893a851a850a891a4a943 box17503_0_gram862_run8_eq (box17503_0_gram862_run16_eq))

def box17503_0_gram862 : Tree 11 := .close 19 0x8094409390529231215095a893a851a850a891a4a9439543504384a140a1a3814381a0818031
private theorem box17503_0_gram862_checked : box17503_0_gram862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram860_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram862_run (by decide +kernel)

def box17503_0_gram860 : Tree 11 := .split 5 0xa985954354a153a851a8 1 8 (156938630867369) box17503_0_gram861 box17503_0_gram862
private theorem box17503_0_gram860_checked : box17503_0_gram860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram859_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram860_run box17503_0_gram860_left_eq box17503_0_gram860_right_eq box17503_0_gram861_checked box17503_0_gram862_checked

private def box17503_0_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram859_right.bind (run row17503Orientation.signs 8 0x92a8a28550a182a0a2859285954354a182a0a28551a454a182a0a25193a853a851a8a081))).map Grid.toRows)
private def box17503_0_gram863_run0 : Option (Grid 11) := box17503_0_gram863_run0Rows.map Grid.ofRows
private theorem box17503_0_gram863_run0_eq : (box17503_0_gram859_right.bind (run row17503Orientation.signs 8 0x92a8a28550a182a0a2859285954354a182a0a28551a454a182a0a25193a853a851a8a081)) = box17503_0_gram863_run0 := by decide +kernel

private def box17503_0_gram863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram863_run0.bind (run row17503Orientation.signs 8 0x92a8a28550a182a0a2859285954354a182a0a285))).map Grid.toRows)
private def box17503_0_gram863_run8 : Option (Grid 11) := box17503_0_gram863_run8Rows.map Grid.ofRows
private theorem box17503_0_gram863_run8_eq : (box17503_0_gram863_run0.bind (run row17503Orientation.signs 8 0x92a8a28550a182a0a2859285954354a182a0a285)) = box17503_0_gram863_run8 := by decide +kernel

private def box17503_0_gram863_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram863_run8.bind (run row17503Orientation.signs 2 0x92a8a285))).map Grid.toRows)
private def box17503_0_gram863_run16 : Option (Grid 11) := box17503_0_gram863_run16Rows.map Grid.ofRows
private theorem box17503_0_gram863_run16_eq : (box17503_0_gram863_run8.bind (run row17503Orientation.signs 2 0x92a8a285)) = box17503_0_gram863_run16 := by decide +kernel

private theorem box17503_0_gram863_run : box17503_0_gram859_right.bind (run row17503Orientation.signs 18 0x92a8a28550a182a0a2859285954354a182a0a28551a454a182a0a25193a853a851a8a081) = box17503_0_gram863_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x92a8a28550a182a0a2859285954354a182a0a28551a454a182a0a25193a853a851a8a081 box17503_0_gram863_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x92a8a28550a182a0a2859285954354a182a0a285 box17503_0_gram863_run8_eq (box17503_0_gram863_run16_eq))

private def box17503_0_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram863_run16 0 0 1 8 (156938630867369) false).map Grid.toRows)
private def box17503_0_gram863_left : Option (Grid 11) := box17503_0_gram863_leftRows.map Grid.ofRows
private theorem box17503_0_gram863_left_eq : splitChild? row17503Orientation.signs box17503_0_gram863_run16 0 0 1 8 (156938630867369) false = box17503_0_gram863_left := by decide +kernel

private def box17503_0_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram863_run16 0 0 1 8 (156938630867369) true).map Grid.toRows)
private def box17503_0_gram863_right : Option (Grid 11) := box17503_0_gram863_rightRows.map Grid.ofRows
private theorem box17503_0_gram863_right_eq : splitChild? row17503Orientation.signs box17503_0_gram863_run16 0 0 1 8 (156938630867369) true = box17503_0_gram863_right := by decide +kernel

private def box17503_0_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram863_left.bind (run row17503Orientation.signs 8 0x905292a890a850a8a943a3814381a081))).map Grid.toRows)
private def box17503_0_gram864_run0 : Option (Grid 11) := box17503_0_gram864_run0Rows.map Grid.ofRows
private theorem box17503_0_gram864_run0_eq : (box17503_0_gram863_left.bind (run row17503Orientation.signs 8 0x905292a890a850a8a943a3814381a081)) = box17503_0_gram864_run0 := by decide +kernel

private theorem box17503_0_gram864_run : box17503_0_gram863_left.bind (run row17503Orientation.signs 8 0x905292a890a850a8a943a3814381a081) = box17503_0_gram864_run0 :=
  box17503_0_gram864_run0_eq

def box17503_0_gram864 : Tree 11 := .close 8 0x905292a890a850a8a943a3814381a081
private theorem box17503_0_gram864_checked : box17503_0_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram863_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram864_run (by decide +kernel)

private def box17503_0_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram863_right.bind (run row17503Orientation.signs 8 0x8032829132919251952182a0918092309130213032a993a892a891a851a890a8a9439052a3814381a08150818031))).map Grid.toRows)
private def box17503_0_gram865_run0 : Option (Grid 11) := box17503_0_gram865_run0Rows.map Grid.ofRows
private theorem box17503_0_gram865_run0_eq : (box17503_0_gram863_right.bind (run row17503Orientation.signs 8 0x8032829132919251952182a0918092309130213032a993a892a891a851a890a8a9439052a3814381a08150818031)) = box17503_0_gram865_run0 := by decide +kernel

private def box17503_0_gram865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram865_run0.bind (run row17503Orientation.signs 8 0x8032829132919251952182a0918092309130213032a993a892a891a851a8))).map Grid.toRows)
private def box17503_0_gram865_run8 : Option (Grid 11) := box17503_0_gram865_run8Rows.map Grid.ofRows
private theorem box17503_0_gram865_run8_eq : (box17503_0_gram865_run0.bind (run row17503Orientation.signs 8 0x8032829132919251952182a0918092309130213032a993a892a891a851a8)) = box17503_0_gram865_run8 := by decide +kernel

private def box17503_0_gram865_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram865_run8.bind (run row17503Orientation.signs 7 0x8032829132919251952182a09180))).map Grid.toRows)
private def box17503_0_gram865_run16 : Option (Grid 11) := box17503_0_gram865_run16Rows.map Grid.ofRows
private theorem box17503_0_gram865_run16_eq : (box17503_0_gram865_run8.bind (run row17503Orientation.signs 7 0x8032829132919251952182a09180)) = box17503_0_gram865_run16 := by decide +kernel

private theorem box17503_0_gram865_run : box17503_0_gram863_right.bind (run row17503Orientation.signs 23 0x8032829132919251952182a0918092309130213032a993a892a891a851a890a8a9439052a3814381a08150818031) = box17503_0_gram865_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8032829132919251952182a0918092309130213032a993a892a891a851a890a8a9439052a3814381a08150818031 box17503_0_gram865_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8032829132919251952182a0918092309130213032a993a892a891a851a8 box17503_0_gram865_run8_eq (box17503_0_gram865_run16_eq))

def box17503_0_gram865 : Tree 11 := .close 23 0x8032829132919251952182a0918092309130213032a993a892a891a851a890a8a9439052a3814381a08150818031
private theorem box17503_0_gram865_checked : box17503_0_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram863_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram865_run (by decide +kernel)

def box17503_0_gram863 : Tree 11 := .split 18 0x92a8a28550a182a0a2859285954354a182a0a28551a454a182a0a25193a853a851a8a081 1 8 (156938630867369) box17503_0_gram864 box17503_0_gram865
private theorem box17503_0_gram863_checked : box17503_0_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram859_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram863_run box17503_0_gram863_left_eq box17503_0_gram863_right_eq box17503_0_gram864_checked box17503_0_gram865_checked

def box17503_0_gram859 : Tree 11 := .split 17 0xa94393a851a4a94354a14381a941903193a851a884a591a451a4918354a1a371a941 8 10 (-25564640403813) box17503_0_gram860 box17503_0_gram863
private theorem box17503_0_gram859_checked : box17503_0_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram858_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram859_run box17503_0_gram859_left_eq box17503_0_gram859_right_eq box17503_0_gram860_checked box17503_0_gram863_checked

private def box17503_0_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram858_right.bind (run row17503Orientation.signs 8 0x51a4a94354a1a34193a851a4a94354a1438193a851a884a551a454a140a1a941))).map Grid.toRows)
private def box17503_0_gram866_run0 : Option (Grid 11) := box17503_0_gram866_run0Rows.map Grid.ofRows
private theorem box17503_0_gram866_run0_eq : (box17503_0_gram858_right.bind (run row17503Orientation.signs 8 0x51a4a94354a1a34193a851a4a94354a1438193a851a884a551a454a140a1a941)) = box17503_0_gram866_run0 := by decide +kernel

private def box17503_0_gram866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram866_run0.bind (run row17503Orientation.signs 8 0x51a4a94354a1a34193a851a4a94354a1))).map Grid.toRows)
private def box17503_0_gram866_run8 : Option (Grid 11) := box17503_0_gram866_run8Rows.map Grid.ofRows
private theorem box17503_0_gram866_run8_eq : (box17503_0_gram866_run0.bind (run row17503Orientation.signs 8 0x51a4a94354a1a34193a851a4a94354a1)) = box17503_0_gram866_run8 := by decide +kernel

private theorem box17503_0_gram866_run : box17503_0_gram858_right.bind (run row17503Orientation.signs 16 0x51a4a94354a1a34193a851a4a94354a1438193a851a884a551a454a140a1a941) = box17503_0_gram866_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x51a4a94354a1a34193a851a4a94354a1438193a851a884a551a454a140a1a941 box17503_0_gram866_run0_eq (box17503_0_gram866_run8_eq)

private def box17503_0_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram866_run8 0 0 8 10 (-25564640403813) false).map Grid.toRows)
private def box17503_0_gram866_left : Option (Grid 11) := box17503_0_gram866_leftRows.map Grid.ofRows
private theorem box17503_0_gram866_left_eq : splitChild? row17503Orientation.signs box17503_0_gram866_run8 0 0 8 10 (-25564640403813) false = box17503_0_gram866_left := by decide +kernel

private def box17503_0_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram866_run8 0 0 8 10 (-25564640403813) true).map Grid.toRows)
private def box17503_0_gram866_right : Option (Grid 11) := box17503_0_gram866_rightRows.map Grid.ofRows
private theorem box17503_0_gram866_right_eq : splitChild? row17503Orientation.signs box17503_0_gram866_run8 0 0 8 10 (-25564640403813) true = box17503_0_gram866_right := by decide +kernel

private def box17503_0_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram866_left.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a391a9419180913090529231903191a495a8a98551a49543504354a1a25193a853a851a8))).map Grid.toRows)
private def box17503_0_gram867_run0 : Option (Grid 11) := box17503_0_gram867_run0Rows.map Grid.ofRows
private theorem box17503_0_gram867_run0_eq : (box17503_0_gram866_left.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a391a9419180913090529231903191a495a8a98551a49543504354a1a25193a853a851a8)) = box17503_0_gram867_run0 := by decide +kernel

private def box17503_0_gram867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram867_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a391a9419180913090529231903191a495a8a985))).map Grid.toRows)
private def box17503_0_gram867_run8 : Option (Grid 11) := box17503_0_gram867_run8Rows.map Grid.ofRows
private theorem box17503_0_gram867_run8_eq : (box17503_0_gram867_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a391a9419180913090529231903191a495a8a985)) = box17503_0_gram867_run8 := by decide +kernel

private def box17503_0_gram867_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram867_run8.bind (run row17503Orientation.signs 7 0x321032a882a521a5a293a391a941))).map Grid.toRows)
private def box17503_0_gram867_run16 : Option (Grid 11) := box17503_0_gram867_run16Rows.map Grid.ofRows
private theorem box17503_0_gram867_run16_eq : (box17503_0_gram867_run8.bind (run row17503Orientation.signs 7 0x321032a882a521a5a293a391a941)) = box17503_0_gram867_run16 := by decide +kernel

private theorem box17503_0_gram867_run : box17503_0_gram866_left.bind (run row17503Orientation.signs 23 0x321032a882a521a5a293a391a9419180913090529231903191a495a8a98551a49543504354a1a25193a853a851a8) = box17503_0_gram867_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a882a521a5a293a391a9419180913090529231903191a495a8a98551a49543504354a1a25193a853a851a8 box17503_0_gram867_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a882a521a5a293a391a9419180913090529231903191a495a8a985 box17503_0_gram867_run8_eq (box17503_0_gram867_run16_eq))

def box17503_0_gram867 : Tree 11 := .close 23 0x321032a882a521a5a293a391a9419180913090529231903191a495a8a98551a49543504354a1a25193a853a851a8
private theorem box17503_0_gram867_checked : box17503_0_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram866_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram867_run (by decide +kernel)

private def box17503_0_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram866_right.bind (run row17503Orientation.signs 8 0x51a454a1a25151a454a193a851a884a1))).map Grid.toRows)
private def box17503_0_gram868_run0 : Option (Grid 11) := box17503_0_gram868_run0Rows.map Grid.ofRows
private theorem box17503_0_gram868_run0_eq : (box17503_0_gram866_right.bind (run row17503Orientation.signs 8 0x51a454a1a25151a454a193a851a884a1)) = box17503_0_gram868_run0 := by decide +kernel

private theorem box17503_0_gram868_run : box17503_0_gram866_right.bind (run row17503Orientation.signs 8 0x51a454a1a25151a454a193a851a884a1) = box17503_0_gram868_run0 :=
  box17503_0_gram868_run0_eq

private def box17503_0_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram868_run0 0 0 1 8 (156938630867369) false).map Grid.toRows)
private def box17503_0_gram868_left : Option (Grid 11) := box17503_0_gram868_leftRows.map Grid.ofRows
private theorem box17503_0_gram868_left_eq : splitChild? row17503Orientation.signs box17503_0_gram868_run0 0 0 1 8 (156938630867369) false = box17503_0_gram868_left := by decide +kernel

private def box17503_0_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram868_run0 0 0 1 8 (156938630867369) true).map Grid.toRows)
private def box17503_0_gram868_right : Option (Grid 11) := box17503_0_gram868_rightRows.map Grid.ofRows
private theorem box17503_0_gram868_right_eq : splitChild? row17503Orientation.signs box17503_0_gram868_run0 0 0 1 8 (156938630867369) true = box17503_0_gram868_right := by decide +kernel

private def box17503_0_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram868_left.bind (run row17503Orientation.signs 8 0xa251a2802130321082a521a5a293a943a3814381a0818031))).map Grid.toRows)
private def box17503_0_gram869_run0 : Option (Grid 11) := box17503_0_gram869_run0Rows.map Grid.ofRows
private theorem box17503_0_gram869_run0_eq : (box17503_0_gram868_left.bind (run row17503Orientation.signs 8 0xa251a2802130321082a521a5a293a943a3814381a0818031)) = box17503_0_gram869_run0 := by decide +kernel

private def box17503_0_gram869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram869_run0.bind (run row17503Orientation.signs 4 0xa251a28021303210))).map Grid.toRows)
private def box17503_0_gram869_run8 : Option (Grid 11) := box17503_0_gram869_run8Rows.map Grid.ofRows
private theorem box17503_0_gram869_run8_eq : (box17503_0_gram869_run0.bind (run row17503Orientation.signs 4 0xa251a28021303210)) = box17503_0_gram869_run8 := by decide +kernel

private theorem box17503_0_gram869_run : box17503_0_gram868_left.bind (run row17503Orientation.signs 12 0xa251a2802130321082a521a5a293a943a3814381a0818031) = box17503_0_gram869_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa251a2802130321082a521a5a293a943a3814381a0818031 box17503_0_gram869_run0_eq (box17503_0_gram869_run8_eq)

def box17503_0_gram869 : Tree 11 := .close 12 0xa251a2802130321082a521a5a293a943a3814381a0818031
private theorem box17503_0_gram869_checked : box17503_0_gram869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram868_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram869_run (by decide +kernel)

private def box17503_0_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram868_right.bind (run row17503Orientation.signs 8 0x312032a882a521a5a293a943a3814381))).map Grid.toRows)
private def box17503_0_gram870_run0 : Option (Grid 11) := box17503_0_gram870_run0Rows.map Grid.ofRows
private theorem box17503_0_gram870_run0_eq : (box17503_0_gram868_right.bind (run row17503Orientation.signs 8 0x312032a882a521a5a293a943a3814381)) = box17503_0_gram870_run0 := by decide +kernel

private theorem box17503_0_gram870_run : box17503_0_gram868_right.bind (run row17503Orientation.signs 8 0x312032a882a521a5a293a943a3814381) = box17503_0_gram870_run0 :=
  box17503_0_gram870_run0_eq

def box17503_0_gram870 : Tree 11 := .close 8 0x312032a882a521a5a293a943a3814381
private theorem box17503_0_gram870_checked : box17503_0_gram870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram868_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram870_run (by decide +kernel)

def box17503_0_gram868 : Tree 11 := .split 8 0x51a454a1a25151a454a193a851a884a1 1 8 (156938630867369) box17503_0_gram869 box17503_0_gram870
private theorem box17503_0_gram868_checked : box17503_0_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram866_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram868_run box17503_0_gram868_left_eq box17503_0_gram868_right_eq box17503_0_gram869_checked box17503_0_gram870_checked

def box17503_0_gram866 : Tree 11 := .split 16 0x51a4a94354a1a34193a851a4a94354a1438193a851a884a551a454a140a1a941 8 10 (-25564640403813) box17503_0_gram867 box17503_0_gram868
private theorem box17503_0_gram866_checked : box17503_0_gram866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram858_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram866_run box17503_0_gram866_left_eq box17503_0_gram866_right_eq box17503_0_gram867_checked box17503_0_gram868_checked

def box17503_0_gram858 : Tree 11 := .split 26 0x93a891a4a94191a4918393a8a94191a451a4918393a854a1a94191a451a491839381a94191a491839381a94151a8918393818031 1 10 (181641217566152) box17503_0_gram859 box17503_0_gram866
private theorem box17503_0_gram858_checked : box17503_0_gram858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram857_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram858_run box17503_0_gram858_left_eq box17503_0_gram858_right_eq box17503_0_gram859_checked box17503_0_gram866_checked

private def box17503_0_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram857_right.bind (run row17503Orientation.signs 8 0x519891a451a4918354a193a8a94191a451a4918354a1a94193a891a451a49183a94354a193a851a49381a94191a851a8438184318031))).map Grid.toRows)
private def box17503_0_gram871_run0 : Option (Grid 11) := box17503_0_gram871_run0Rows.map Grid.ofRows
private theorem box17503_0_gram871_run0_eq : (box17503_0_gram857_right.bind (run row17503Orientation.signs 8 0x519891a451a4918354a193a8a94191a451a4918354a1a94193a891a451a49183a94354a193a851a49381a94191a851a8438184318031)) = box17503_0_gram871_run0 := by decide +kernel

private def box17503_0_gram871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram871_run0.bind (run row17503Orientation.signs 8 0x519891a451a4918354a193a8a94191a451a4918354a1a94193a891a451a49183a94354a193a8))).map Grid.toRows)
private def box17503_0_gram871_run8 : Option (Grid 11) := box17503_0_gram871_run8Rows.map Grid.ofRows
private theorem box17503_0_gram871_run8_eq : (box17503_0_gram871_run0.bind (run row17503Orientation.signs 8 0x519891a451a4918354a193a8a94191a451a4918354a1a94193a891a451a49183a94354a193a8)) = box17503_0_gram871_run8 := by decide +kernel

private def box17503_0_gram871_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram871_run8.bind (run row17503Orientation.signs 8 0x519891a451a4918354a193a8a94191a451a4918354a1))).map Grid.toRows)
private def box17503_0_gram871_run16 : Option (Grid 11) := box17503_0_gram871_run16Rows.map Grid.ofRows
private theorem box17503_0_gram871_run16_eq : (box17503_0_gram871_run8.bind (run row17503Orientation.signs 8 0x519891a451a4918354a193a8a94191a451a4918354a1)) = box17503_0_gram871_run16 := by decide +kernel

private def box17503_0_gram871_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram871_run16.bind (run row17503Orientation.signs 3 0x519891a451a4))).map Grid.toRows)
private def box17503_0_gram871_run24 : Option (Grid 11) := box17503_0_gram871_run24Rows.map Grid.ofRows
private theorem box17503_0_gram871_run24_eq : (box17503_0_gram871_run16.bind (run row17503Orientation.signs 3 0x519891a451a4)) = box17503_0_gram871_run24 := by decide +kernel

private theorem box17503_0_gram871_run : box17503_0_gram857_right.bind (run row17503Orientation.signs 27 0x519891a451a4918354a193a8a94191a451a4918354a1a94193a891a451a49183a94354a193a851a49381a94191a851a8438184318031) = box17503_0_gram871_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x519891a451a4918354a193a8a94191a451a4918354a1a94193a891a451a49183a94354a193a851a49381a94191a851a8438184318031 box17503_0_gram871_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x519891a451a4918354a193a8a94191a451a4918354a1a94193a891a451a49183a94354a193a8 box17503_0_gram871_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x519891a451a4918354a193a8a94191a451a4918354a1 box17503_0_gram871_run16_eq (box17503_0_gram871_run24_eq)))

private def box17503_0_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram871_run24 0 0 1 10 (181641217566152) false).map Grid.toRows)
private def box17503_0_gram871_left : Option (Grid 11) := box17503_0_gram871_leftRows.map Grid.ofRows
private theorem box17503_0_gram871_left_eq : splitChild? row17503Orientation.signs box17503_0_gram871_run24 0 0 1 10 (181641217566152) false = box17503_0_gram871_left := by decide +kernel

private def box17503_0_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram871_run24 0 0 1 10 (181641217566152) true).map Grid.toRows)
private def box17503_0_gram871_right : Option (Grid 11) := box17503_0_gram871_rightRows.map Grid.ofRows
private theorem box17503_0_gram871_right_eq : splitChild? row17503Orientation.signs box17503_0_gram871_run24 0 0 1 10 (181641217566152) true = box17503_0_gram871_right := by decide +kernel

private def box17503_0_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram871_left.bind (run row17503Orientation.signs 8 0x93a8954354a15081a94151a4918354a1438193a853a851a884a591a451a454a1a371a941))).map Grid.toRows)
private def box17503_0_gram872_run0 : Option (Grid 11) := box17503_0_gram872_run0Rows.map Grid.ofRows
private theorem box17503_0_gram872_run0_eq : (box17503_0_gram871_left.bind (run row17503Orientation.signs 8 0x93a8954354a15081a94151a4918354a1438193a853a851a884a591a451a454a1a371a941)) = box17503_0_gram872_run0 := by decide +kernel

private def box17503_0_gram872_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram872_run0.bind (run row17503Orientation.signs 8 0x93a8954354a15081a94151a4918354a1438193a8))).map Grid.toRows)
private def box17503_0_gram872_run8 : Option (Grid 11) := box17503_0_gram872_run8Rows.map Grid.ofRows
private theorem box17503_0_gram872_run8_eq : (box17503_0_gram872_run0.bind (run row17503Orientation.signs 8 0x93a8954354a15081a94151a4918354a1438193a8)) = box17503_0_gram872_run8 := by decide +kernel

private def box17503_0_gram872_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram872_run8.bind (run row17503Orientation.signs 2 0x93a89543))).map Grid.toRows)
private def box17503_0_gram872_run16 : Option (Grid 11) := box17503_0_gram872_run16Rows.map Grid.ofRows
private theorem box17503_0_gram872_run16_eq : (box17503_0_gram872_run8.bind (run row17503Orientation.signs 2 0x93a89543)) = box17503_0_gram872_run16 := by decide +kernel

private theorem box17503_0_gram872_run : box17503_0_gram871_left.bind (run row17503Orientation.signs 18 0x93a8954354a15081a94151a4918354a1438193a853a851a884a591a451a454a1a371a941) = box17503_0_gram872_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a8954354a15081a94151a4918354a1438193a853a851a884a591a451a454a1a371a941 box17503_0_gram872_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8954354a15081a94151a4918354a1438193a8 box17503_0_gram872_run8_eq (box17503_0_gram872_run16_eq))

private def box17503_0_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram872_run16 0 0 8 10 (-25564640403813) false).map Grid.toRows)
private def box17503_0_gram872_left : Option (Grid 11) := box17503_0_gram872_leftRows.map Grid.ofRows
private theorem box17503_0_gram872_left_eq : splitChild? row17503Orientation.signs box17503_0_gram872_run16 0 0 8 10 (-25564640403813) false = box17503_0_gram872_left := by decide +kernel

private def box17503_0_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram872_run16 0 0 8 10 (-25564640403813) true).map Grid.toRows)
private def box17503_0_gram872_right : Option (Grid 11) := box17503_0_gram872_rightRows.map Grid.ofRows
private theorem box17503_0_gram872_right_eq : splitChild? row17503Orientation.signs box17503_0_gram872_run16 0 0 8 10 (-25564640403813) true = box17503_0_gram872_right := by decide +kernel

private def box17503_0_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram872_left.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a251a94190312150a31095a893a851a850a8a98591a4a293a081))).map Grid.toRows)
private def box17503_0_gram873_run0 : Option (Grid 11) := box17503_0_gram873_run0Rows.map Grid.ofRows
private theorem box17503_0_gram873_run0_eq : (box17503_0_gram872_left.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a251a94190312150a31095a893a851a850a8a98591a4a293a081)) = box17503_0_gram873_run0 := by decide +kernel

private def box17503_0_gram873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram873_run0.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a251a94190312150a310))).map Grid.toRows)
private def box17503_0_gram873_run8 : Option (Grid 11) := box17503_0_gram873_run8Rows.map Grid.ofRows
private theorem box17503_0_gram873_run8_eq : (box17503_0_gram873_run0.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a251a94190312150a310)) = box17503_0_gram873_run8 := by decide +kernel

private def box17503_0_gram873_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram873_run8.bind (run row17503Orientation.signs 3 0x931093a891a4))).map Grid.toRows)
private def box17503_0_gram873_run16 : Option (Grid 11) := box17503_0_gram873_run16Rows.map Grid.ofRows
private theorem box17503_0_gram873_run16_eq : (box17503_0_gram873_run8.bind (run row17503Orientation.signs 3 0x931093a891a4)) = box17503_0_gram873_run16 := by decide +kernel

private theorem box17503_0_gram873_run : box17503_0_gram872_left.bind (run row17503Orientation.signs 19 0x931093a891a49183905292a1a251a94190312150a31095a893a851a850a8a98591a4a293a081) = box17503_0_gram873_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x931093a891a49183905292a1a251a94190312150a31095a893a851a850a8a98591a4a293a081 box17503_0_gram873_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x931093a891a49183905292a1a251a94190312150a310 box17503_0_gram873_run8_eq (box17503_0_gram873_run16_eq))

def box17503_0_gram873 : Tree 11 := .close 19 0x931093a891a49183905292a1a251a94190312150a31095a893a851a850a8a98591a4a293a081
private theorem box17503_0_gram873_checked : box17503_0_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram872_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram873_run (by decide +kernel)

private def box17503_0_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram872_right.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a098829590525081903195a893a892a882a592a3a293a251a941954191a451a4918354a193a851a8))).map Grid.toRows)
private def box17503_0_gram874_run0 : Option (Grid 11) := box17503_0_gram874_run0Rows.map Grid.ofRows
private theorem box17503_0_gram874_run0_eq : (box17503_0_gram872_right.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a098829590525081903195a893a892a882a592a3a293a251a941954191a451a4918354a193a851a8)) = box17503_0_gram874_run0 := by decide +kernel

private def box17503_0_gram874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram874_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a098829590525081903195a893a892a882a592a3a293a251))).map Grid.toRows)
private def box17503_0_gram874_run8 : Option (Grid 11) := box17503_0_gram874_run8Rows.map Grid.ofRows
private theorem box17503_0_gram874_run8_eq : (box17503_0_gram874_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a098829590525081903195a893a892a882a592a3a293a251)) = box17503_0_gram874_run8 := by decide +kernel

private def box17503_0_gram874_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram874_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a098829590525081))).map Grid.toRows)
private def box17503_0_gram874_run16 : Option (Grid 11) := box17503_0_gram874_run16Rows.map Grid.ofRows
private theorem box17503_0_gram874_run16_eq : (box17503_0_gram874_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a098829590525081)) = box17503_0_gram874_run16 := by decide +kernel

private def box17503_0_gram874_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram874_run16.bind (run row17503Orientation.signs 1 0xa932))).map Grid.toRows)
private def box17503_0_gram874_run24 : Option (Grid 11) := box17503_0_gram874_run24Rows.map Grid.ofRows
private theorem box17503_0_gram874_run24_eq : (box17503_0_gram874_run16.bind (run row17503Orientation.signs 1 0xa932)) = box17503_0_gram874_run24 := by decide +kernel

private theorem box17503_0_gram874_run : box17503_0_gram872_right.bind (run row17503Orientation.signs 25 0xa932a9413290a2809130a098829590525081903195a893a892a882a592a3a293a251a941954191a451a4918354a193a851a8) = box17503_0_gram874_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa932a9413290a2809130a098829590525081903195a893a892a882a592a3a293a251a941954191a451a4918354a193a851a8 box17503_0_gram874_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa932a9413290a2809130a098829590525081903195a893a892a882a592a3a293a251 box17503_0_gram874_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa932a9413290a2809130a098829590525081 box17503_0_gram874_run16_eq (box17503_0_gram874_run24_eq)))

def box17503_0_gram874 : Tree 11 := .close 25 0xa932a9413290a2809130a098829590525081903195a893a892a882a592a3a293a251a941954191a451a4918354a193a851a8
private theorem box17503_0_gram874_checked : box17503_0_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram872_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram874_run (by decide +kernel)

def box17503_0_gram872 : Tree 11 := .split 18 0x93a8954354a15081a94151a4918354a1438193a853a851a884a591a451a454a1a371a941 8 10 (-25564640403813) box17503_0_gram873 box17503_0_gram874
private theorem box17503_0_gram872_checked : box17503_0_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram871_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram872_run box17503_0_gram872_left_eq box17503_0_gram872_right_eq box17503_0_gram873_checked box17503_0_gram874_checked

private def box17503_0_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram871_right.bind (run row17503Orientation.signs 8 0x321021a5329492a3a293a2514251a9412150321093a842a521a591a451a4a2939183a94354a143815081a31093a851a884a551a454a1a081a941a341a031))).map Grid.toRows)
private def box17503_0_gram875_run0 : Option (Grid 11) := box17503_0_gram875_run0Rows.map Grid.ofRows
private theorem box17503_0_gram875_run0_eq : (box17503_0_gram871_right.bind (run row17503Orientation.signs 8 0x321021a5329492a3a293a2514251a9412150321093a842a521a591a451a4a2939183a94354a143815081a31093a851a884a551a454a1a081a941a341a031)) = box17503_0_gram875_run0 := by decide +kernel

private def box17503_0_gram875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram875_run0.bind (run row17503Orientation.signs 8 0x321021a5329492a3a293a2514251a9412150321093a842a521a591a451a4a2939183a94354a143815081a31093a8))).map Grid.toRows)
private def box17503_0_gram875_run8 : Option (Grid 11) := box17503_0_gram875_run8Rows.map Grid.ofRows
private theorem box17503_0_gram875_run8_eq : (box17503_0_gram875_run0.bind (run row17503Orientation.signs 8 0x321021a5329492a3a293a2514251a9412150321093a842a521a591a451a4a2939183a94354a143815081a31093a8)) = box17503_0_gram875_run8 := by decide +kernel

private def box17503_0_gram875_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram875_run8.bind (run row17503Orientation.signs 8 0x321021a5329492a3a293a2514251a9412150321093a842a521a591a451a4))).map Grid.toRows)
private def box17503_0_gram875_run16 : Option (Grid 11) := box17503_0_gram875_run16Rows.map Grid.ofRows
private theorem box17503_0_gram875_run16_eq : (box17503_0_gram875_run8.bind (run row17503Orientation.signs 8 0x321021a5329492a3a293a2514251a9412150321093a842a521a591a451a4)) = box17503_0_gram875_run16 := by decide +kernel

private def box17503_0_gram875_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram875_run16.bind (run row17503Orientation.signs 7 0x321021a5329492a3a293a2514251))).map Grid.toRows)
private def box17503_0_gram875_run24 : Option (Grid 11) := box17503_0_gram875_run24Rows.map Grid.ofRows
private theorem box17503_0_gram875_run24_eq : (box17503_0_gram875_run16.bind (run row17503Orientation.signs 7 0x321021a5329492a3a293a2514251)) = box17503_0_gram875_run24 := by decide +kernel

private theorem box17503_0_gram875_run : box17503_0_gram871_right.bind (run row17503Orientation.signs 31 0x321021a5329492a3a293a2514251a9412150321093a842a521a591a451a4a2939183a94354a143815081a31093a851a884a551a454a1a081a941a341a031) = box17503_0_gram875_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321021a5329492a3a293a2514251a9412150321093a842a521a591a451a4a2939183a94354a143815081a31093a851a884a551a454a1a081a941a341a031 box17503_0_gram875_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321021a5329492a3a293a2514251a9412150321093a842a521a591a451a4a2939183a94354a143815081a31093a8 box17503_0_gram875_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a5329492a3a293a2514251a9412150321093a842a521a591a451a4 box17503_0_gram875_run16_eq (box17503_0_gram875_run24_eq)))

def box17503_0_gram875 : Tree 11 := .close 31 0x321021a5329492a3a293a2514251a9412150321093a842a521a591a451a4a2939183a94354a143815081a31093a851a884a551a454a1a081a941a341a031
private theorem box17503_0_gram875_checked : box17503_0_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram871_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram875_run (by decide +kernel)

def box17503_0_gram871 : Tree 11 := .split 27 0x519891a451a4918354a193a8a94191a451a4918354a1a94193a891a451a49183a94354a193a851a49381a94191a851a8438184318031 1 10 (181641217566152) box17503_0_gram872 box17503_0_gram875
private theorem box17503_0_gram871_checked : box17503_0_gram871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram857_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram871_run box17503_0_gram871_left_eq box17503_0_gram871_right_eq box17503_0_gram872_checked box17503_0_gram875_checked

def box17503_0_gram857 : Tree 11 := .split 1 0x91a4 1 8 (169508286910362) box17503_0_gram858 box17503_0_gram871
private theorem box17503_0_gram857_checked : box17503_0_gram857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram856_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram857_run box17503_0_gram857_left_eq box17503_0_gram857_right_eq box17503_0_gram858_checked box17503_0_gram871_checked

private def box17503_0_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram856_right.bind (run row17503Orientation.signs 8 0x84a554a151a454a151a453a851a8a083))).map Grid.toRows)
private def box17503_0_gram876_run0 : Option (Grid 11) := box17503_0_gram876_run0Rows.map Grid.ofRows
private theorem box17503_0_gram876_run0_eq : (box17503_0_gram856_right.bind (run row17503Orientation.signs 8 0x84a554a151a454a151a453a851a8a083)) = box17503_0_gram876_run0 := by decide +kernel

private theorem box17503_0_gram876_run : box17503_0_gram856_right.bind (run row17503Orientation.signs 8 0x84a554a151a454a151a453a851a8a083) = box17503_0_gram876_run0 :=
  box17503_0_gram876_run0_eq

private def box17503_0_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram876_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram876_left : Option (Grid 11) := box17503_0_gram876_leftRows.map Grid.ofRows
private theorem box17503_0_gram876_left_eq : splitChild? row17503Orientation.signs box17503_0_gram876_run0 0 0 1 8 (169508286910362) false = box17503_0_gram876_left := by decide +kernel

private def box17503_0_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram876_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram876_right : Option (Grid 11) := box17503_0_gram876_rightRows.map Grid.ofRows
private theorem box17503_0_gram876_right_eq : splitChild? row17503Orientation.signs box17503_0_gram876_run0 0 0 1 8 (169508286910362) true = box17503_0_gram876_right := by decide +kernel

private def box17503_0_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram876_left.bind (run row17503Orientation.signs 8 0x9381a94190319184918384a193814381a0818031))).map Grid.toRows)
private def box17503_0_gram877_run0 : Option (Grid 11) := box17503_0_gram877_run0Rows.map Grid.ofRows
private theorem box17503_0_gram877_run0_eq : (box17503_0_gram876_left.bind (run row17503Orientation.signs 8 0x9381a94190319184918384a193814381a0818031)) = box17503_0_gram877_run0 := by decide +kernel

private def box17503_0_gram877_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram877_run0.bind (run row17503Orientation.signs 2 0x9381a941))).map Grid.toRows)
private def box17503_0_gram877_run8 : Option (Grid 11) := box17503_0_gram877_run8Rows.map Grid.ofRows
private theorem box17503_0_gram877_run8_eq : (box17503_0_gram877_run0.bind (run row17503Orientation.signs 2 0x9381a941)) = box17503_0_gram877_run8 := by decide +kernel

private theorem box17503_0_gram877_run : box17503_0_gram876_left.bind (run row17503Orientation.signs 10 0x9381a94190319184918384a193814381a0818031) = box17503_0_gram877_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9381a94190319184918384a193814381a0818031 box17503_0_gram877_run0_eq (box17503_0_gram877_run8_eq)

private def box17503_0_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram877_run8 0 0 1 10 (181641217566152) false).map Grid.toRows)
private def box17503_0_gram877_left : Option (Grid 11) := box17503_0_gram877_leftRows.map Grid.ofRows
private theorem box17503_0_gram877_left_eq : splitChild? row17503Orientation.signs box17503_0_gram877_run8 0 0 1 10 (181641217566152) false = box17503_0_gram877_left := by decide +kernel

private def box17503_0_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram877_run8 0 0 1 10 (181641217566152) true).map Grid.toRows)
private def box17503_0_gram877_right : Option (Grid 11) := box17503_0_gram877_rightRows.map Grid.ofRows
private theorem box17503_0_gram877_right_eq : splitChild? row17503Orientation.signs box17503_0_gram877_run8 0 0 1 10 (181641217566152) true = box17503_0_gram877_right := by decide +kernel

private def box17503_0_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram877_left.bind (run row17503Orientation.signs 8 0x82a0a25151a4a94354a1a941a31093a851a8439884a140a1a081))).map Grid.toRows)
private def box17503_0_gram878_run0 : Option (Grid 11) := box17503_0_gram878_run0Rows.map Grid.ofRows
private theorem box17503_0_gram878_run0_eq : (box17503_0_gram877_left.bind (run row17503Orientation.signs 8 0x82a0a25151a4a94354a1a941a31093a851a8439884a140a1a081)) = box17503_0_gram878_run0 := by decide +kernel

private def box17503_0_gram878_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram878_run0.bind (run row17503Orientation.signs 5 0x82a0a25151a4a94354a1))).map Grid.toRows)
private def box17503_0_gram878_run8 : Option (Grid 11) := box17503_0_gram878_run8Rows.map Grid.ofRows
private theorem box17503_0_gram878_run8_eq : (box17503_0_gram878_run0.bind (run row17503Orientation.signs 5 0x82a0a25151a4a94354a1)) = box17503_0_gram878_run8 := by decide +kernel

private theorem box17503_0_gram878_run : box17503_0_gram877_left.bind (run row17503Orientation.signs 13 0x82a0a25151a4a94354a1a941a31093a851a8439884a140a1a081) = box17503_0_gram878_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x82a0a25151a4a94354a1a941a31093a851a8439884a140a1a081 box17503_0_gram878_run0_eq (box17503_0_gram878_run8_eq)

private def box17503_0_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram878_run8 0 0 8 10 (448122456577) false).map Grid.toRows)
private def box17503_0_gram878_left : Option (Grid 11) := box17503_0_gram878_leftRows.map Grid.ofRows
private theorem box17503_0_gram878_left_eq : splitChild? row17503Orientation.signs box17503_0_gram878_run8 0 0 8 10 (448122456577) false = box17503_0_gram878_left := by decide +kernel

private def box17503_0_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram878_run8 0 0 8 10 (448122456577) true).map Grid.toRows)
private def box17503_0_gram878_right : Option (Grid 11) := box17503_0_gram878_rightRows.map Grid.ofRows
private theorem box17503_0_gram878_right_eq : splitChild? row17503Orientation.signs box17503_0_gram878_run8 0 0 8 10 (448122456577) true = box17503_0_gram878_right := by decide +kernel

private def box17503_0_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram878_left.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a03240a29842984251213092a832a8a28582a0a2859285954354a182a093a853a8a285))).map Grid.toRows)
private def box17503_0_gram879_run0 : Option (Grid 11) := box17503_0_gram879_run0Rows.map Grid.ofRows
private theorem box17503_0_gram879_run0_eq : (box17503_0_gram878_left.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a03240a29842984251213092a832a8a28582a0a2859285954354a182a093a853a8a285)) = box17503_0_gram879_run0 := by decide +kernel

private def box17503_0_gram879_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram879_run0.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a03240a29842984251213092a832a8a28582a0))).map Grid.toRows)
private def box17503_0_gram879_run8 : Option (Grid 11) := box17503_0_gram879_run8Rows.map Grid.ofRows
private theorem box17503_0_gram879_run8_eq : (box17503_0_gram879_run0.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a03240a29842984251213092a832a8a28582a0)) = box17503_0_gram879_run8 := by decide +kernel

private def box17503_0_gram879_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram879_run8.bind (run row17503Orientation.signs 7 0xa210a28521a4a293429382a03240))).map Grid.toRows)
private def box17503_0_gram879_run16 : Option (Grid 11) := box17503_0_gram879_run16Rows.map Grid.ofRows
private theorem box17503_0_gram879_run16_eq : (box17503_0_gram879_run8.bind (run row17503Orientation.signs 7 0xa210a28521a4a293429382a03240)) = box17503_0_gram879_run16 := by decide +kernel

private theorem box17503_0_gram879_run : box17503_0_gram878_left.bind (run row17503Orientation.signs 23 0xa210a28521a4a293429382a03240a29842984251213092a832a8a28582a0a2859285954354a182a093a853a8a285) = box17503_0_gram879_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa210a28521a4a293429382a03240a29842984251213092a832a8a28582a0a2859285954354a182a093a853a8a285 box17503_0_gram879_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa210a28521a4a293429382a03240a29842984251213092a832a8a28582a0 box17503_0_gram879_run8_eq (box17503_0_gram879_run16_eq))

def box17503_0_gram879 : Tree 11 := .close 23 0xa210a28521a4a293429382a03240a29842984251213092a832a8a28582a0a2859285954354a182a093a853a8a285
private theorem box17503_0_gram879_checked : box17503_0_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram878_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram879_run (by decide +kernel)

private def box17503_0_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram878_right.bind (run row17503Orientation.signs 8 0x312021544293924342513240213093a84298328582a0a251425121309285328551a454a1954182a051a4918354a1a25153a851a84398a94384a140a1a081a380))).map Grid.toRows)
private def box17503_0_gram880_run0 : Option (Grid 11) := box17503_0_gram880_run0Rows.map Grid.ofRows
private theorem box17503_0_gram880_run0_eq : (box17503_0_gram878_right.bind (run row17503Orientation.signs 8 0x312021544293924342513240213093a84298328582a0a251425121309285328551a454a1954182a051a4918354a1a25153a851a84398a94384a140a1a081a380)) = box17503_0_gram880_run0 := by decide +kernel

private def box17503_0_gram880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram880_run0.bind (run row17503Orientation.signs 8 0x312021544293924342513240213093a84298328582a0a251425121309285328551a454a1954182a051a4918354a1a251))).map Grid.toRows)
private def box17503_0_gram880_run8 : Option (Grid 11) := box17503_0_gram880_run8Rows.map Grid.ofRows
private theorem box17503_0_gram880_run8_eq : (box17503_0_gram880_run0.bind (run row17503Orientation.signs 8 0x312021544293924342513240213093a84298328582a0a251425121309285328551a454a1954182a051a4918354a1a251)) = box17503_0_gram880_run8 := by decide +kernel

private def box17503_0_gram880_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram880_run8.bind (run row17503Orientation.signs 8 0x312021544293924342513240213093a84298328582a0a2514251213092853285))).map Grid.toRows)
private def box17503_0_gram880_run16 : Option (Grid 11) := box17503_0_gram880_run16Rows.map Grid.ofRows
private theorem box17503_0_gram880_run16_eq : (box17503_0_gram880_run8.bind (run row17503Orientation.signs 8 0x312021544293924342513240213093a84298328582a0a2514251213092853285)) = box17503_0_gram880_run16 := by decide +kernel

private def box17503_0_gram880_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram880_run16.bind (run row17503Orientation.signs 8 0x312021544293924342513240213093a8))).map Grid.toRows)
private def box17503_0_gram880_run24 : Option (Grid 11) := box17503_0_gram880_run24Rows.map Grid.ofRows
private theorem box17503_0_gram880_run24_eq : (box17503_0_gram880_run16.bind (run row17503Orientation.signs 8 0x312021544293924342513240213093a8)) = box17503_0_gram880_run24 := by decide +kernel

private theorem box17503_0_gram880_run : box17503_0_gram878_right.bind (run row17503Orientation.signs 32 0x312021544293924342513240213093a84298328582a0a251425121309285328551a454a1954182a051a4918354a1a25153a851a84398a94384a140a1a081a380) = box17503_0_gram880_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x312021544293924342513240213093a84298328582a0a251425121309285328551a454a1954182a051a4918354a1a25153a851a84398a94384a140a1a081a380 box17503_0_gram880_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x312021544293924342513240213093a84298328582a0a251425121309285328551a454a1954182a051a4918354a1a251 box17503_0_gram880_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x312021544293924342513240213093a84298328582a0a2514251213092853285 box17503_0_gram880_run16_eq (box17503_0_gram880_run24_eq)))

def box17503_0_gram880 : Tree 11 := .close 32 0x312021544293924342513240213093a84298328582a0a251425121309285328551a454a1954182a051a4918354a1a25153a851a84398a94384a140a1a081a380
private theorem box17503_0_gram880_checked : box17503_0_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram878_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram880_run (by decide +kernel)

def box17503_0_gram878 : Tree 11 := .split 13 0x82a0a25151a4a94354a1a941a31093a851a8439884a140a1a081 8 10 (448122456577) box17503_0_gram879 box17503_0_gram880
private theorem box17503_0_gram878_checked : box17503_0_gram878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram877_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram878_run box17503_0_gram878_left_eq box17503_0_gram878_right_eq box17503_0_gram879_checked box17503_0_gram880_checked

private def box17503_0_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram877_right.bind (run row17503Orientation.signs 8 0xa293a25193a851a4a94354a1a31093a851a851a484a154a1a341a041))).map Grid.toRows)
private def box17503_0_gram881_run0 : Option (Grid 11) := box17503_0_gram881_run0Rows.map Grid.ofRows
private theorem box17503_0_gram881_run0_eq : (box17503_0_gram877_right.bind (run row17503Orientation.signs 8 0xa293a25193a851a4a94354a1a31093a851a851a484a154a1a341a041)) = box17503_0_gram881_run0 := by decide +kernel

private def box17503_0_gram881_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram881_run0.bind (run row17503Orientation.signs 6 0xa293a25193a851a4a94354a1))).map Grid.toRows)
private def box17503_0_gram881_run8 : Option (Grid 11) := box17503_0_gram881_run8Rows.map Grid.ofRows
private theorem box17503_0_gram881_run8_eq : (box17503_0_gram881_run0.bind (run row17503Orientation.signs 6 0xa293a25193a851a4a94354a1)) = box17503_0_gram881_run8 := by decide +kernel

private theorem box17503_0_gram881_run : box17503_0_gram877_right.bind (run row17503Orientation.signs 14 0xa293a25193a851a4a94354a1a31093a851a851a484a154a1a341a041) = box17503_0_gram881_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa293a25193a851a4a94354a1a31093a851a851a484a154a1a341a041 box17503_0_gram881_run0_eq (box17503_0_gram881_run8_eq)

private def box17503_0_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram881_run8 0 0 8 10 (448122456577) false).map Grid.toRows)
private def box17503_0_gram881_left : Option (Grid 11) := box17503_0_gram881_leftRows.map Grid.ofRows
private theorem box17503_0_gram881_left_eq : splitChild? row17503Orientation.signs box17503_0_gram881_run8 0 0 8 10 (448122456577) false = box17503_0_gram881_left := by decide +kernel

private def box17503_0_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram881_run8 0 0 8 10 (448122456577) true).map Grid.toRows)
private def box17503_0_gram881_right : Option (Grid 11) := box17503_0_gram881_rightRows.map Grid.ofRows
private theorem box17503_0_gram881_right_eq : splitChild? row17503Orientation.signs box17503_0_gram881_run8 0 0 8 10 (448122456577) true = box17503_0_gram881_right := by decide +kernel

private def box17503_0_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram881_left.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a041503192a84098a28551a4905254a150a182a092a8a285928551a4954354a182a0a285a29382a093a853a851a890a8a28582a0))).map Grid.toRows)
private def box17503_0_gram882_run0 : Option (Grid 11) := box17503_0_gram882_run0Rows.map Grid.ofRows
private theorem box17503_0_gram882_run0_eq : (box17503_0_gram881_left.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a041503192a84098a28551a4905254a150a182a092a8a285928551a4954354a182a0a285a29382a093a853a851a890a8a28582a0)) = box17503_0_gram882_run0 := by decide +kernel

private def box17503_0_gram882_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram882_run0.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a041503192a84098a28551a4905254a150a182a092a8a285928551a4954354a182a0a285))).map Grid.toRows)
private def box17503_0_gram882_run8 : Option (Grid 11) := box17503_0_gram882_run8Rows.map Grid.ofRows
private theorem box17503_0_gram882_run8_eq : (box17503_0_gram882_run0.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a041503192a84098a28551a4905254a150a182a092a8a285928551a4954354a182a0a285)) = box17503_0_gram882_run8 := by decide +kernel

private def box17503_0_gram882_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram882_run8.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a041503192a84098a28551a4905254a150a182a0))).map Grid.toRows)
private def box17503_0_gram882_run16 : Option (Grid 11) := box17503_0_gram882_run16Rows.map Grid.ofRows
private theorem box17503_0_gram882_run16_eq : (box17503_0_gram882_run8.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a041503192a84098a28551a4905254a150a182a0)) = box17503_0_gram882_run16 := by decide +kernel

private def box17503_0_gram882_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram882_run16.bind (run row17503Orientation.signs 7 0x80944093905250a140a1a0415031))).map Grid.toRows)
private def box17503_0_gram882_run24 : Option (Grid 11) := box17503_0_gram882_run24Rows.map Grid.ofRows
private theorem box17503_0_gram882_run24_eq : (box17503_0_gram882_run16.bind (run row17503Orientation.signs 7 0x80944093905250a140a1a0415031)) = box17503_0_gram882_run24 := by decide +kernel

private theorem box17503_0_gram882_run : box17503_0_gram881_left.bind (run row17503Orientation.signs 31 0x80944093905250a140a1a041503192a84098a28551a4905254a150a182a092a8a285928551a4954354a182a0a285a29382a093a853a851a890a8a28582a0) = box17503_0_gram882_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x80944093905250a140a1a041503192a84098a28551a4905254a150a182a092a8a285928551a4954354a182a0a285a29382a093a853a851a890a8a28582a0 box17503_0_gram882_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x80944093905250a140a1a041503192a84098a28551a4905254a150a182a092a8a285928551a4954354a182a0a285 box17503_0_gram882_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x80944093905250a140a1a041503192a84098a28551a4905254a150a182a0 box17503_0_gram882_run16_eq (box17503_0_gram882_run24_eq)))

def box17503_0_gram882 : Tree 11 := .close 31 0x80944093905250a140a1a041503192a84098a28551a4905254a150a182a092a8a285928551a4954354a182a0a285a29382a093a853a851a890a8a28582a0
private theorem box17503_0_gram882_checked : box17503_0_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram881_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram882_run (by decide +kernel)

private def box17503_0_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram881_right.bind (run row17503Orientation.signs 8 0x3294429392434392425192312130321093a842a521a551a4a29354a1a31093a891a851a84398a984a94384a1a081a380))).map Grid.toRows)
private def box17503_0_gram883_run0 : Option (Grid 11) := box17503_0_gram883_run0Rows.map Grid.ofRows
private theorem box17503_0_gram883_run0_eq : (box17503_0_gram881_right.bind (run row17503Orientation.signs 8 0x3294429392434392425192312130321093a842a521a551a4a29354a1a31093a891a851a84398a984a94384a1a081a380)) = box17503_0_gram883_run0 := by decide +kernel

private def box17503_0_gram883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram883_run0.bind (run row17503Orientation.signs 8 0x3294429392434392425192312130321093a842a521a551a4a29354a1a31093a8))).map Grid.toRows)
private def box17503_0_gram883_run8 : Option (Grid 11) := box17503_0_gram883_run8Rows.map Grid.ofRows
private theorem box17503_0_gram883_run8_eq : (box17503_0_gram883_run0.bind (run row17503Orientation.signs 8 0x3294429392434392425192312130321093a842a521a551a4a29354a1a31093a8)) = box17503_0_gram883_run8 := by decide +kernel

private def box17503_0_gram883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram883_run8.bind (run row17503Orientation.signs 8 0x32944293924343924251923121303210))).map Grid.toRows)
private def box17503_0_gram883_run16 : Option (Grid 11) := box17503_0_gram883_run16Rows.map Grid.ofRows
private theorem box17503_0_gram883_run16_eq : (box17503_0_gram883_run8.bind (run row17503Orientation.signs 8 0x32944293924343924251923121303210)) = box17503_0_gram883_run16 := by decide +kernel

private theorem box17503_0_gram883_run : box17503_0_gram881_right.bind (run row17503Orientation.signs 24 0x3294429392434392425192312130321093a842a521a551a4a29354a1a31093a891a851a84398a984a94384a1a081a380) = box17503_0_gram883_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x3294429392434392425192312130321093a842a521a551a4a29354a1a31093a891a851a84398a984a94384a1a081a380 box17503_0_gram883_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x3294429392434392425192312130321093a842a521a551a4a29354a1a31093a8 box17503_0_gram883_run8_eq (box17503_0_gram883_run16_eq))

def box17503_0_gram883 : Tree 11 := .close 24 0x3294429392434392425192312130321093a842a521a551a4a29354a1a31093a891a851a84398a984a94384a1a081a380
private theorem box17503_0_gram883_checked : box17503_0_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram881_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram883_run (by decide +kernel)

def box17503_0_gram881 : Tree 11 := .split 14 0xa293a25193a851a4a94354a1a31093a851a851a484a154a1a341a041 8 10 (448122456577) box17503_0_gram882 box17503_0_gram883
private theorem box17503_0_gram881_checked : box17503_0_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram877_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram881_run box17503_0_gram881_left_eq box17503_0_gram881_right_eq box17503_0_gram882_checked box17503_0_gram883_checked

def box17503_0_gram877 : Tree 11 := .split 10 0x9381a94190319184918384a193814381a0818031 1 10 (181641217566152) box17503_0_gram878 box17503_0_gram881
private theorem box17503_0_gram877_checked : box17503_0_gram877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram876_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram877_run box17503_0_gram877_left_eq box17503_0_gram877_right_eq box17503_0_gram878_checked box17503_0_gram881_checked

private def box17503_0_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram876_right.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a454a1a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a1a34193a891a44381a94184a591a451a4918354a19381a94151a89183a0838031))).map Grid.toRows)
private def box17503_0_gram884_run0 : Option (Grid 11) := box17503_0_gram884_run0Rows.map Grid.ofRows
private theorem box17503_0_gram884_run0_eq : (box17503_0_gram876_right.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a454a1a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a1a34193a891a44381a94184a591a451a4918354a19381a94151a89183a0838031)) = box17503_0_gram884_run0 := by decide +kernel

private def box17503_0_gram884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram884_run0.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a454a1a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a1a34193a891a44381a94184a591a451a4))).map Grid.toRows)
private def box17503_0_gram884_run8 : Option (Grid 11) := box17503_0_gram884_run8Rows.map Grid.ofRows
private theorem box17503_0_gram884_run8_eq : (box17503_0_gram884_run0.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a454a1a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a1a34193a891a44381a94184a591a451a4)) = box17503_0_gram884_run8 := by decide +kernel

private def box17503_0_gram884_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram884_run8.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a454a1a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a1))).map Grid.toRows)
private def box17503_0_gram884_run16 : Option (Grid 11) := box17503_0_gram884_run16Rows.map Grid.ofRows
private theorem box17503_0_gram884_run16_eq : (box17503_0_gram884_run8.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a454a1a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a1)) = box17503_0_gram884_run16 := by decide +kernel

private def box17503_0_gram884_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram884_run16.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a454a1a94191a451a4918354a1a941))).map Grid.toRows)
private def box17503_0_gram884_run24 : Option (Grid 11) := box17503_0_gram884_run24Rows.map Grid.ofRows
private theorem box17503_0_gram884_run24_eq : (box17503_0_gram884_run16.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a454a1a94191a451a4918354a1a941)) = box17503_0_gram884_run24 := by decide +kernel

private def box17503_0_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram884_run24.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a4))).map Grid.toRows)
private def box17503_0_gram884_run32 : Option (Grid 11) := box17503_0_gram884_run32Rows.map Grid.ofRows
private theorem box17503_0_gram884_run32_eq : (box17503_0_gram884_run24.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a4)) = box17503_0_gram884_run32 := by decide +kernel

private def box17503_0_gram884_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram884_run32.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a941))).map Grid.toRows)
private def box17503_0_gram884_run40 : Option (Grid 11) := box17503_0_gram884_run40Rows.map Grid.ofRows
private theorem box17503_0_gram884_run40_eq : (box17503_0_gram884_run32.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a941)) = box17503_0_gram884_run40 := by decide +kernel

private theorem box17503_0_gram884_run : box17503_0_gram876_right.bind (run row17503Orientation.signs 48 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a454a1a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a1a34193a891a44381a94184a591a451a4918354a19381a94151a89183a0838031) = box17503_0_gram884_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a454a1a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a1a34193a891a44381a94184a591a451a4918354a19381a94151a89183a0838031 box17503_0_gram884_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a454a1a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a1a34193a891a44381a94184a591a451a4 box17503_0_gram884_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a454a1a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a1 box17503_0_gram884_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a454a1a94191a451a4918354a1a941 box17503_0_gram884_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a4 box17503_0_gram884_run32_eq (box17503_0_gram884_run40_eq)))))

private def box17503_0_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram884_run40 0 0 1 10 (181641217566152) false).map Grid.toRows)
private def box17503_0_gram884_left : Option (Grid 11) := box17503_0_gram884_leftRows.map Grid.ofRows
private theorem box17503_0_gram884_left_eq : splitChild? row17503Orientation.signs box17503_0_gram884_run40 0 0 1 10 (181641217566152) false = box17503_0_gram884_left := by decide +kernel

private def box17503_0_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram884_run40 0 0 1 10 (181641217566152) true).map Grid.toRows)
private def box17503_0_gram884_right : Option (Grid 11) := box17503_0_gram884_rightRows.map Grid.ofRows
private theorem box17503_0_gram884_right_eq : splitChild? row17503Orientation.signs box17503_0_gram884_run40 0 0 1 10 (181641217566152) true = box17503_0_gram884_right := by decide +kernel

private def box17503_0_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram884_left.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a093a8a098928591a451a4a2939183905254a15081a251a9419541503193a882a591a451a492a3918354a1a251a94193a851a891a451a4918354a1a371a9419031))).map Grid.toRows)
private def box17503_0_gram885_run0 : Option (Grid 11) := box17503_0_gram885_run0Rows.map Grid.ofRows
private theorem box17503_0_gram885_run0_eq : (box17503_0_gram884_left.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a093a8a098928591a451a4a2939183905254a15081a251a9419541503193a882a591a451a492a3918354a1a251a94193a851a891a451a4918354a1a371a9419031)) = box17503_0_gram885_run0 := by decide +kernel

private def box17503_0_gram885_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram885_run0.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a093a8a098928591a451a4a2939183905254a15081a251a9419541503193a882a591a451a492a3918354a1a251a94193a8))).map Grid.toRows)
private def box17503_0_gram885_run8 : Option (Grid 11) := box17503_0_gram885_run8Rows.map Grid.ofRows
private theorem box17503_0_gram885_run8_eq : (box17503_0_gram885_run0.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a093a8a098928591a451a4a2939183905254a15081a251a9419541503193a882a591a451a492a3918354a1a251a94193a8)) = box17503_0_gram885_run8 := by decide +kernel

private def box17503_0_gram885_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram885_run8.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a093a8a098928591a451a4a2939183905254a15081a251a9419541503193a882a5))).map Grid.toRows)
private def box17503_0_gram885_run16 : Option (Grid 11) := box17503_0_gram885_run16Rows.map Grid.ofRows
private theorem box17503_0_gram885_run16_eq : (box17503_0_gram885_run8.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a093a8a098928591a451a4a2939183905254a15081a251a9419541503193a882a5)) = box17503_0_gram885_run16 := by decide +kernel

private def box17503_0_gram885_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram885_run16.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a093a8a098928591a451a4a29391839052))).map Grid.toRows)
private def box17503_0_gram885_run24 : Option (Grid 11) := box17503_0_gram885_run24Rows.map Grid.ofRows
private theorem box17503_0_gram885_run24_eq : (box17503_0_gram885_run16.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a093a8a098928591a451a4a29391839052)) = box17503_0_gram885_run24 := by decide +kernel

private def box17503_0_gram885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram885_run24.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a0))).map Grid.toRows)
private def box17503_0_gram885_run32 : Option (Grid 11) := box17503_0_gram885_run32Rows.map Grid.ofRows
private theorem box17503_0_gram885_run32_eq : (box17503_0_gram885_run24.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a0)) = box17503_0_gram885_run32 := by decide +kernel

private def box17503_0_gram885_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram885_run32.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a2939052))).map Grid.toRows)
private def box17503_0_gram885_run40 : Option (Grid 11) := box17503_0_gram885_run40Rows.map Grid.ofRows
private theorem box17503_0_gram885_run40_eq : (box17503_0_gram885_run32.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a2939052)) = box17503_0_gram885_run40 := by decide +kernel

private def box17503_0_gram885_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram885_run40.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8))).map Grid.toRows)
private def box17503_0_gram885_run48 : Option (Grid 11) := box17503_0_gram885_run48Rows.map Grid.ofRows
private theorem box17503_0_gram885_run48_eq : (box17503_0_gram885_run40.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8)) = box17503_0_gram885_run48 := by decide +kernel

private def box17503_0_gram885_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram885_run48.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541))).map Grid.toRows)
private def box17503_0_gram885_run56 : Option (Grid 11) := box17503_0_gram885_run56Rows.map Grid.ofRows
private theorem box17503_0_gram885_run56_eq : (box17503_0_gram885_run48.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541)) = box17503_0_gram885_run56 := by decide +kernel

private def box17503_0_gram885_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram885_run56.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285))).map Grid.toRows)
private def box17503_0_gram885_run64 : Option (Grid 11) := box17503_0_gram885_run64Rows.map Grid.ofRows
private theorem box17503_0_gram885_run64_eq : (box17503_0_gram885_run56.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285)) = box17503_0_gram885_run64 := by decide +kernel

private def box17503_0_gram885_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram885_run64.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130))).map Grid.toRows)
private def box17503_0_gram885_run72 : Option (Grid 11) := box17503_0_gram885_run72Rows.map Grid.ofRows
private theorem box17503_0_gram885_run72_eq : (box17503_0_gram885_run64.bind (run row17503Orientation.signs 8 0x904393a24392905250a1a2514251a941954121a032909130)) = box17503_0_gram885_run72 := by decide +kernel

private def box17503_0_gram885_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram885_run72.bind (run row17503Orientation.signs 4 0x904393a243929052))).map Grid.toRows)
private def box17503_0_gram885_run80 : Option (Grid 11) := box17503_0_gram885_run80Rows.map Grid.ofRows
private theorem box17503_0_gram885_run80_eq : (box17503_0_gram885_run72.bind (run row17503Orientation.signs 4 0x904393a243929052)) = box17503_0_gram885_run80 := by decide +kernel

private theorem box17503_0_gram885_run : box17503_0_gram884_left.bind (run row17503Orientation.signs 84 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a093a8a098928591a451a4a2939183905254a15081a251a9419541503193a882a591a451a492a3918354a1a251a94193a851a891a451a4918354a1a371a9419031) = box17503_0_gram885_run80 :=
  run_from_eq row17503Orientation.signs 8 76 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a093a8a098928591a451a4a2939183905254a15081a251a9419541503193a882a591a451a492a3918354a1a251a94193a851a891a451a4918354a1a371a9419031 box17503_0_gram885_run0_eq (run_from_eq row17503Orientation.signs 8 68 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a093a8a098928591a451a4a2939183905254a15081a251a9419541503193a882a591a451a492a3918354a1a251a94193a8 box17503_0_gram885_run8_eq (run_from_eq row17503Orientation.signs 8 60 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a093a8a098928591a451a4a2939183905254a15081a251a9419541503193a882a5 box17503_0_gram885_run16_eq (run_from_eq row17503Orientation.signs 8 52 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a093a8a098928591a451a4a29391839052 box17503_0_gram885_run24_eq (run_from_eq row17503Orientation.signs 8 44 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a0 box17503_0_gram885_run32_eq (run_from_eq row17503Orientation.signs 8 36 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a2939052 box17503_0_gram885_run40_eq (run_from_eq row17503Orientation.signs 8 28 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8 box17503_0_gram885_run48_eq (run_from_eq row17503Orientation.signs 8 20 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541 box17503_0_gram885_run56_eq (run_from_eq row17503Orientation.signs 8 12 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285 box17503_0_gram885_run64_eq (run_from_eq row17503Orientation.signs 8 4 0x904393a24392905250a1a2514251a941954121a032909130 box17503_0_gram885_run72_eq (box17503_0_gram885_run80_eq))))))))))

def box17503_0_gram885 : Tree 11 := .close 84 0x904393a24392905250a1a2514251a941954121a032909130a310431093a890a8a098409842a59285a293905254a150a140a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a140a150814251a9419541503182a093a8a098928591a451a4a2939183905254a15081a251a9419541503193a882a591a451a492a3918354a1a251a94193a851a891a451a4918354a1a371a9419031
private theorem box17503_0_gram885_checked : box17503_0_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram884_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram885_run (by decide +kernel)

private def box17503_0_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram884_right.bind (run row17503Orientation.signs 8 0x8051512021a551a4a29354a15081a941503193a851a891a451a4a94354a1a341))).map Grid.toRows)
private def box17503_0_gram886_run0 : Option (Grid 11) := box17503_0_gram886_run0Rows.map Grid.ofRows
private theorem box17503_0_gram886_run0_eq : (box17503_0_gram884_right.bind (run row17503Orientation.signs 8 0x8051512021a551a4a29354a15081a941503193a851a891a451a4a94354a1a341)) = box17503_0_gram886_run0 := by decide +kernel

private def box17503_0_gram886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram886_run0.bind (run row17503Orientation.signs 8 0x8051512021a551a4a29354a15081a941))).map Grid.toRows)
private def box17503_0_gram886_run8 : Option (Grid 11) := box17503_0_gram886_run8Rows.map Grid.ofRows
private theorem box17503_0_gram886_run8_eq : (box17503_0_gram886_run0.bind (run row17503Orientation.signs 8 0x8051512021a551a4a29354a15081a941)) = box17503_0_gram886_run8 := by decide +kernel

private theorem box17503_0_gram886_run : box17503_0_gram884_right.bind (run row17503Orientation.signs 16 0x8051512021a551a4a29354a15081a941503193a851a891a451a4a94354a1a341) = box17503_0_gram886_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8051512021a551a4a29354a15081a941503193a851a891a451a4a94354a1a341 box17503_0_gram886_run0_eq (box17503_0_gram886_run8_eq)

def box17503_0_gram886 : Tree 11 := .close 16 0x8051512021a551a4a29354a15081a941503193a851a891a451a4a94354a1a341
private theorem box17503_0_gram886_checked : box17503_0_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram884_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram886_run (by decide +kernel)

def box17503_0_gram884 : Tree 11 := .split 48 0x93a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a454a1a94191a451a4918354a1a94193a891a451a454a1a94151a4918354a1a34193a891a44381a94184a591a451a4918354a19381a94151a89183a0838031 1 10 (181641217566152) box17503_0_gram885 box17503_0_gram886
private theorem box17503_0_gram884_checked : box17503_0_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram876_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram884_run box17503_0_gram884_left_eq box17503_0_gram884_right_eq box17503_0_gram885_checked box17503_0_gram886_checked

def box17503_0_gram876 : Tree 11 := .split 8 0x84a554a151a454a151a453a851a8a083 1 8 (169508286910362) box17503_0_gram877 box17503_0_gram884
private theorem box17503_0_gram876_checked : box17503_0_gram876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram856_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram876_run box17503_0_gram876_left_eq box17503_0_gram876_right_eq box17503_0_gram877_checked box17503_0_gram884_checked

def box17503_0_gram856 : Tree 11 := .split 2 0xa371a041 8 10 (-12558258973618) box17503_0_gram857 box17503_0_gram876
theorem box17503_0_gram856_checked : box17503_0_gram856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram814_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram856_run box17503_0_gram856_left_eq box17503_0_gram856_right_eq box17503_0_gram857_checked box17503_0_gram876_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
