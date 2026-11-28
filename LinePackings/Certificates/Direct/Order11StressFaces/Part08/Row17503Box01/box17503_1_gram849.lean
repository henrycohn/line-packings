module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_1_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram819_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_1_gram849_run0 : Option (Grid 11) := box17503_1_gram849_run0Rows.map Grid.ofRows
private theorem box17503_1_gram849_run0_eq : (box17503_1_gram819_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_1_gram849_run0 := by decide +kernel

private theorem box17503_1_gram849_run : box17503_1_gram819_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_1_gram849_run0 :=
  box17503_1_gram849_run0_eq

private def box17503_1_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram849_run0 0 0 8 10 (-65487321938682) false).map Grid.toRows)
private def box17503_1_gram849_left : Option (Grid 11) := box17503_1_gram849_leftRows.map Grid.ofRows
private theorem box17503_1_gram849_left_eq : splitChild? row17503Orientation.signs box17503_1_gram849_run0 0 0 8 10 (-65487321938682) false = box17503_1_gram849_left := by decide +kernel

private def box17503_1_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram849_run0 0 0 8 10 (-65487321938682) true).map Grid.toRows)
private def box17503_1_gram849_right : Option (Grid 11) := box17503_1_gram849_rightRows.map Grid.ofRows
private theorem box17503_1_gram849_right_eq : splitChild? row17503Orientation.signs box17503_1_gram849_run0 0 0 8 10 (-65487321938682) true = box17503_1_gram849_right := by decide +kernel

private def box17503_1_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram849_left.bind (run row17503Orientation.signs 7 0xa94191a4a94191a4a94153a891a8))).map Grid.toRows)
private def box17503_1_gram850_run0 : Option (Grid 11) := box17503_1_gram850_run0Rows.map Grid.ofRows
private theorem box17503_1_gram850_run0_eq : (box17503_1_gram849_left.bind (run row17503Orientation.signs 7 0xa94191a4a94191a4a94153a891a8)) = box17503_1_gram850_run0 := by decide +kernel

private theorem box17503_1_gram850_run : box17503_1_gram849_left.bind (run row17503Orientation.signs 7 0xa94191a4a94191a4a94153a891a8) = box17503_1_gram850_run0 :=
  box17503_1_gram850_run0_eq

private def box17503_1_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram850_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram850_left : Option (Grid 11) := box17503_1_gram850_leftRows.map Grid.ofRows
private theorem box17503_1_gram850_left_eq : splitChild? row17503Orientation.signs box17503_1_gram850_run0 0 0 1 8 (170019590148610) false = box17503_1_gram850_left := by decide +kernel

private def box17503_1_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram850_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram850_right : Option (Grid 11) := box17503_1_gram850_rightRows.map Grid.ofRows
private theorem box17503_1_gram850_right_eq : splitChild? row17503Orientation.signs box17503_1_gram850_run0 0 0 1 8 (170019590148610) true = box17503_1_gram850_right := by decide +kernel

private def box17503_1_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram850_left.bind (run row17503Orientation.signs 8 0x90529231903195a891a850a85098a98591a4a19490529381a94192319031503195a853a891a85198a98591a451a495a39381a941a31091a8a98595a3a3819381a0818031))).map Grid.toRows)
private def box17503_1_gram851_run0 : Option (Grid 11) := box17503_1_gram851_run0Rows.map Grid.ofRows
private theorem box17503_1_gram851_run0_eq : (box17503_1_gram850_left.bind (run row17503Orientation.signs 8 0x90529231903195a891a850a85098a98591a4a19490529381a94192319031503195a853a891a85198a98591a451a495a39381a941a31091a8a98595a3a3819381a0818031)) = box17503_1_gram851_run0 := by decide +kernel

private def box17503_1_gram851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram851_run0.bind (run row17503Orientation.signs 8 0x90529231903195a891a850a85098a98591a4a19490529381a94192319031503195a853a891a85198a98591a451a495a39381a941))).map Grid.toRows)
private def box17503_1_gram851_run8 : Option (Grid 11) := box17503_1_gram851_run8Rows.map Grid.ofRows
private theorem box17503_1_gram851_run8_eq : (box17503_1_gram851_run0.bind (run row17503Orientation.signs 8 0x90529231903195a891a850a85098a98591a4a19490529381a94192319031503195a853a891a85198a98591a451a495a39381a941)) = box17503_1_gram851_run8 := by decide +kernel

private def box17503_1_gram851_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram851_run8.bind (run row17503Orientation.signs 8 0x90529231903195a891a850a85098a98591a4a19490529381a94192319031503195a853a8))).map Grid.toRows)
private def box17503_1_gram851_run16 : Option (Grid 11) := box17503_1_gram851_run16Rows.map Grid.ofRows
private theorem box17503_1_gram851_run16_eq : (box17503_1_gram851_run8.bind (run row17503Orientation.signs 8 0x90529231903195a891a850a85098a98591a4a19490529381a94192319031503195a853a8)) = box17503_1_gram851_run16 := by decide +kernel

private def box17503_1_gram851_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram851_run16.bind (run row17503Orientation.signs 8 0x90529231903195a891a850a85098a98591a4a194))).map Grid.toRows)
private def box17503_1_gram851_run24 : Option (Grid 11) := box17503_1_gram851_run24Rows.map Grid.ofRows
private theorem box17503_1_gram851_run24_eq : (box17503_1_gram851_run16.bind (run row17503Orientation.signs 8 0x90529231903195a891a850a85098a98591a4a194)) = box17503_1_gram851_run24 := by decide +kernel

private def box17503_1_gram851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram851_run24.bind (run row17503Orientation.signs 2 0x90529231))).map Grid.toRows)
private def box17503_1_gram851_run32 : Option (Grid 11) := box17503_1_gram851_run32Rows.map Grid.ofRows
private theorem box17503_1_gram851_run32_eq : (box17503_1_gram851_run24.bind (run row17503Orientation.signs 2 0x90529231)) = box17503_1_gram851_run32 := by decide +kernel

private theorem box17503_1_gram851_run : box17503_1_gram850_left.bind (run row17503Orientation.signs 34 0x90529231903195a891a850a85098a98591a4a19490529381a94192319031503195a853a891a85198a98591a451a495a39381a941a31091a8a98595a3a3819381a0818031) = box17503_1_gram851_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x90529231903195a891a850a85098a98591a4a19490529381a94192319031503195a853a891a85198a98591a451a495a39381a941a31091a8a98595a3a3819381a0818031 box17503_1_gram851_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x90529231903195a891a850a85098a98591a4a19490529381a94192319031503195a853a891a85198a98591a451a495a39381a941 box17503_1_gram851_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x90529231903195a891a850a85098a98591a4a19490529381a94192319031503195a853a8 box17503_1_gram851_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x90529231903195a891a850a85098a98591a4a194 box17503_1_gram851_run24_eq (box17503_1_gram851_run32_eq))))

def box17503_1_gram851 : Tree 11 := .close 34 0x90529231903195a891a850a85098a98591a4a19490529381a94192319031503195a853a891a85198a98591a451a495a39381a941a31091a8a98595a3a3819381a0818031
private theorem box17503_1_gram851_checked : box17503_1_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram850_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram851_run (by decide +kernel)

private def box17503_1_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram850_right.bind (run row17503Orientation.signs 8 0xa94191a8a198a98591a495a3a9819381))).map Grid.toRows)
private def box17503_1_gram852_run0 : Option (Grid 11) := box17503_1_gram852_run0Rows.map Grid.ofRows
private theorem box17503_1_gram852_run0_eq : (box17503_1_gram850_right.bind (run row17503Orientation.signs 8 0xa94191a8a198a98591a495a3a9819381)) = box17503_1_gram852_run0 := by decide +kernel

private theorem box17503_1_gram852_run : box17503_1_gram850_right.bind (run row17503Orientation.signs 8 0xa94191a8a198a98591a495a3a9819381) = box17503_1_gram852_run0 :=
  box17503_1_gram852_run0_eq

def box17503_1_gram852 : Tree 11 := .close 8 0xa94191a8a198a98591a495a3a9819381
private theorem box17503_1_gram852_checked : box17503_1_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram850_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram852_run (by decide +kernel)

def box17503_1_gram850 : Tree 11 := .split 7 0xa94191a4a94191a4a94153a891a8 1 8 (170019590148610) box17503_1_gram851 box17503_1_gram852
private theorem box17503_1_gram850_checked : box17503_1_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram849_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram850_run box17503_1_gram850_left_eq box17503_1_gram850_right_eq box17503_1_gram851_checked box17503_1_gram852_checked

private def box17503_1_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram849_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_1_gram853_run0 : Option (Grid 11) := box17503_1_gram853_run0Rows.map Grid.ofRows
private theorem box17503_1_gram853_run0_eq : (box17503_1_gram849_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_1_gram853_run0 := by decide +kernel

private theorem box17503_1_gram853_run : box17503_1_gram849_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_1_gram853_run0 :=
  box17503_1_gram853_run0_eq

private def box17503_1_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram853_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram853_left : Option (Grid 11) := box17503_1_gram853_leftRows.map Grid.ofRows
private theorem box17503_1_gram853_left_eq : splitChild? row17503Orientation.signs box17503_1_gram853_run0 0 0 1 8 (170019590148610) false = box17503_1_gram853_left := by decide +kernel

private def box17503_1_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram853_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram853_right : Option (Grid 11) := box17503_1_gram853_rightRows.map Grid.ofRows
private theorem box17503_1_gram853_right_eq : splitChild? row17503Orientation.signs box17503_1_gram853_run0 0 0 1 8 (170019590148610) true = box17503_1_gram853_right := by decide +kernel

private def box17503_1_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram853_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a451a8a0818031))).map Grid.toRows)
private def box17503_1_gram854_run0 : Option (Grid 11) := box17503_1_gram854_run0Rows.map Grid.ofRows
private theorem box17503_1_gram854_run0_eq : (box17503_1_gram853_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a451a8a0818031)) = box17503_1_gram854_run0 := by decide +kernel

private theorem box17503_1_gram854_run : box17503_1_gram853_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a451a8a0818031) = box17503_1_gram854_run0 :=
  box17503_1_gram854_run0_eq

private def box17503_1_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram854_run0 0 0 1 10 (182118449849976) false).map Grid.toRows)
private def box17503_1_gram854_left : Option (Grid 11) := box17503_1_gram854_leftRows.map Grid.ofRows
private theorem box17503_1_gram854_left_eq : splitChild? row17503Orientation.signs box17503_1_gram854_run0 0 0 1 10 (182118449849976) false = box17503_1_gram854_left := by decide +kernel

private def box17503_1_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram854_run0 0 0 1 10 (182118449849976) true).map Grid.toRows)
private def box17503_1_gram854_right : Option (Grid 11) := box17503_1_gram854_rightRows.map Grid.ofRows
private theorem box17503_1_gram854_right_eq : splitChild? row17503Orientation.signs box17503_1_gram854_run0 0 0 1 10 (182118449849976) true = box17503_1_gram854_right := by decide +kernel

private def box17503_1_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram854_left.bind (run row17503Orientation.signs 8 0xa94184a591a451a454a1a94191a451a454a19381a94151a891a440a1a371))).map Grid.toRows)
private def box17503_1_gram855_run0 : Option (Grid 11) := box17503_1_gram855_run0Rows.map Grid.ofRows
private theorem box17503_1_gram855_run0_eq : (box17503_1_gram854_left.bind (run row17503Orientation.signs 8 0xa94184a591a451a454a1a94191a451a454a19381a94151a891a440a1a371)) = box17503_1_gram855_run0 := by decide +kernel

private def box17503_1_gram855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram855_run0.bind (run row17503Orientation.signs 7 0xa94184a591a451a454a1a94191a4))).map Grid.toRows)
private def box17503_1_gram855_run8 : Option (Grid 11) := box17503_1_gram855_run8Rows.map Grid.ofRows
private theorem box17503_1_gram855_run8_eq : (box17503_1_gram855_run0.bind (run row17503Orientation.signs 7 0xa94184a591a451a454a1a94191a4)) = box17503_1_gram855_run8 := by decide +kernel

private theorem box17503_1_gram855_run : box17503_1_gram854_left.bind (run row17503Orientation.signs 15 0xa94184a591a451a454a1a94191a451a454a19381a94151a891a440a1a371) = box17503_1_gram855_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa94184a591a451a454a1a94191a451a454a19381a94151a891a440a1a371 box17503_1_gram855_run0_eq (box17503_1_gram855_run8_eq)

private def box17503_1_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram855_run8 0 0 8 10 (-52528307726316) false).map Grid.toRows)
private def box17503_1_gram855_left : Option (Grid 11) := box17503_1_gram855_leftRows.map Grid.ofRows
private theorem box17503_1_gram855_left_eq : splitChild? row17503Orientation.signs box17503_1_gram855_run8 0 0 8 10 (-52528307726316) false = box17503_1_gram855_left := by decide +kernel

private def box17503_1_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram855_run8 0 0 8 10 (-52528307726316) true).map Grid.toRows)
private def box17503_1_gram855_right : Option (Grid 11) := box17503_1_gram855_rightRows.map Grid.ofRows
private theorem box17503_1_gram855_right_eq : splitChild? row17503Orientation.signs box17503_1_gram855_run8 0 0 8 10 (-52528307726316) true = box17503_1_gram855_right := by decide +kernel

private def box17503_1_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram855_left.bind (run row17503Orientation.signs 8 0x905292319031215095a893a891a4a94191a850a8a98591a451a49543504354a193814381a94153a891a851a891a484a1a381a081))).map Grid.toRows)
private def box17503_1_gram856_run0 : Option (Grid 11) := box17503_1_gram856_run0Rows.map Grid.ofRows
private theorem box17503_1_gram856_run0_eq : (box17503_1_gram855_left.bind (run row17503Orientation.signs 8 0x905292319031215095a893a891a4a94191a850a8a98591a451a49543504354a193814381a94153a891a851a891a484a1a381a081)) = box17503_1_gram856_run0 := by decide +kernel

private def box17503_1_gram856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram856_run0.bind (run row17503Orientation.signs 8 0x905292319031215095a893a891a4a94191a850a8a98591a451a49543504354a193814381))).map Grid.toRows)
private def box17503_1_gram856_run8 : Option (Grid 11) := box17503_1_gram856_run8Rows.map Grid.ofRows
private theorem box17503_1_gram856_run8_eq : (box17503_1_gram856_run0.bind (run row17503Orientation.signs 8 0x905292319031215095a893a891a4a94191a850a8a98591a451a49543504354a193814381)) = box17503_1_gram856_run8 := by decide +kernel

private def box17503_1_gram856_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram856_run8.bind (run row17503Orientation.signs 8 0x905292319031215095a893a891a4a94191a850a8))).map Grid.toRows)
private def box17503_1_gram856_run16 : Option (Grid 11) := box17503_1_gram856_run16Rows.map Grid.ofRows
private theorem box17503_1_gram856_run16_eq : (box17503_1_gram856_run8.bind (run row17503Orientation.signs 8 0x905292319031215095a893a891a4a94191a850a8)) = box17503_1_gram856_run16 := by decide +kernel

private def box17503_1_gram856_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram856_run16.bind (run row17503Orientation.signs 2 0x90529231))).map Grid.toRows)
private def box17503_1_gram856_run24 : Option (Grid 11) := box17503_1_gram856_run24Rows.map Grid.ofRows
private theorem box17503_1_gram856_run24_eq : (box17503_1_gram856_run16.bind (run row17503Orientation.signs 2 0x90529231)) = box17503_1_gram856_run24 := by decide +kernel

private theorem box17503_1_gram856_run : box17503_1_gram855_left.bind (run row17503Orientation.signs 26 0x905292319031215095a893a891a4a94191a850a8a98591a451a49543504354a193814381a94153a891a851a891a484a1a381a081) = box17503_1_gram856_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905292319031215095a893a891a4a94191a850a8a98591a451a49543504354a193814381a94153a891a851a891a484a1a381a081 box17503_1_gram856_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905292319031215095a893a891a4a94191a850a8a98591a451a49543504354a193814381 box17503_1_gram856_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905292319031215095a893a891a4a94191a850a8 box17503_1_gram856_run16_eq (box17503_1_gram856_run24_eq)))

def box17503_1_gram856 : Tree 11 := .close 26 0x905292319031215095a893a891a4a94191a850a8a98591a451a49543504354a193814381a94153a891a851a891a484a1a381a081
private theorem box17503_1_gram856_checked : box17503_1_gram856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram855_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram856_run (by decide +kernel)

private def box17503_1_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram855_right.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a49052a9419231903195a893a891a8a98591a495435043a94193a891a8a98591a4a943954354a193a8a98551a4a943954354a14381a94193a853a891a851a884a5))).map Grid.toRows)
private def box17503_1_gram857_run0 : Option (Grid 11) := box17503_1_gram857_run0Rows.map Grid.ofRows
private theorem box17503_1_gram857_run0_eq : (box17503_1_gram855_right.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a49052a9419231903195a893a891a8a98591a495435043a94193a891a8a98591a4a943954354a193a8a98551a4a943954354a14381a94193a853a891a851a884a5)) = box17503_1_gram857_run0 := by decide +kernel

private def box17503_1_gram857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram857_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a49052a9419231903195a893a891a8a98591a495435043a94193a891a8a98591a4a943954354a193a8a98551a4a9439543))).map Grid.toRows)
private def box17503_1_gram857_run8 : Option (Grid 11) := box17503_1_gram857_run8Rows.map Grid.ofRows
private theorem box17503_1_gram857_run8_eq : (box17503_1_gram857_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a49052a9419231903195a893a891a8a98591a495435043a94193a891a8a98591a4a943954354a193a8a98551a4a9439543)) = box17503_1_gram857_run8 := by decide +kernel

private def box17503_1_gram857_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram857_run8.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a49052a9419231903195a893a891a8a98591a495435043a94193a891a8a98591a4))).map Grid.toRows)
private def box17503_1_gram857_run16 : Option (Grid 11) := box17503_1_gram857_run16Rows.map Grid.ofRows
private theorem box17503_1_gram857_run16_eq : (box17503_1_gram857_run8.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a49052a9419231903195a893a891a8a98591a495435043a94193a891a8a98591a4)) = box17503_1_gram857_run16 := by decide +kernel

private def box17503_1_gram857_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram857_run16.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a49052a9419231903195a893a891a8a985))).map Grid.toRows)
private def box17503_1_gram857_run24 : Option (Grid 11) := box17503_1_gram857_run24Rows.map Grid.ofRows
private theorem box17503_1_gram857_run24_eq : (box17503_1_gram857_run16.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a49052a9419231903195a893a891a8a985)) = box17503_1_gram857_run24 := by decide +kernel

private def box17503_1_gram857_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram857_run24.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a4))).map Grid.toRows)
private def box17503_1_gram857_run32 : Option (Grid 11) := box17503_1_gram857_run32Rows.map Grid.ofRows
private theorem box17503_1_gram857_run32_eq : (box17503_1_gram857_run24.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a4)) = box17503_1_gram857_run32 := by decide +kernel

private def box17503_1_gram857_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram857_run32.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a391a9419231))).map Grid.toRows)
private def box17503_1_gram857_run40 : Option (Grid 11) := box17503_1_gram857_run40Rows.map Grid.ofRows
private theorem box17503_1_gram857_run40_eq : (box17503_1_gram857_run32.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a391a9419231)) = box17503_1_gram857_run40 := by decide +kernel

private theorem box17503_1_gram857_run : box17503_1_gram855_right.bind (run row17503Orientation.signs 48 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a49052a9419231903195a893a891a8a98591a495435043a94193a891a8a98591a4a943954354a193a8a98551a4a943954354a14381a94193a853a891a851a884a5) = box17503_1_gram857_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a49052a9419231903195a893a891a8a98591a495435043a94193a891a8a98591a4a943954354a193a8a98551a4a943954354a14381a94193a853a891a851a884a5 box17503_1_gram857_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a49052a9419231903195a893a891a8a98591a495435043a94193a891a8a98591a4a943954354a193a8a98551a4a9439543 box17503_1_gram857_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a49052a9419231903195a893a891a8a98591a495435043a94193a891a8a98591a4 box17503_1_gram857_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a49052a9419231903195a893a891a8a985 box17503_1_gram857_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a4 box17503_1_gram857_run32_eq (box17503_1_gram857_run40_eq)))))

def box17503_1_gram857 : Tree 11 := .close 48 0x9130931093a891a49052a391a9419231903195a893a891a850a85098a98591a49052a9419231903195a893a891a8a98591a495435043a94193a891a8a98591a4a943954354a193a8a98551a4a943954354a14381a94193a853a891a851a884a5
private theorem box17503_1_gram857_checked : box17503_1_gram857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram855_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram857_run (by decide +kernel)

def box17503_1_gram855 : Tree 11 := .split 15 0xa94184a591a451a454a1a94191a451a454a19381a94151a891a440a1a371 8 10 (-52528307726316) box17503_1_gram856 box17503_1_gram857
private theorem box17503_1_gram855_checked : box17503_1_gram855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram854_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram855_run box17503_1_gram855_left_eq box17503_1_gram855_right_eq box17503_1_gram856_checked box17503_1_gram857_checked

private def box17503_1_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram854_right.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a1438193a853a884a551a487a354a19381a371a94191a851a891a451a4718387a184a154a140a1a081a941))).map Grid.toRows)
private def box17503_1_gram858_run0 : Option (Grid 11) := box17503_1_gram858_run0Rows.map Grid.ofRows
private theorem box17503_1_gram858_run0_eq : (box17503_1_gram854_right.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a1438193a853a884a551a487a354a19381a371a94191a851a891a451a4718387a184a154a140a1a081a941)) = box17503_1_gram858_run0 := by decide +kernel

private def box17503_1_gram858_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram858_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a1438193a853a884a551a487a354a19381a371a94191a851a891a4))).map Grid.toRows)
private def box17503_1_gram858_run8 : Option (Grid 11) := box17503_1_gram858_run8Rows.map Grid.ofRows
private theorem box17503_1_gram858_run8_eq : (box17503_1_gram858_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a1438193a853a884a551a487a354a19381a371a94191a851a891a4)) = box17503_1_gram858_run8 := by decide +kernel

private def box17503_1_gram858_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram858_run8.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a1438193a853a884a551a4))).map Grid.toRows)
private def box17503_1_gram858_run16 : Option (Grid 11) := box17503_1_gram858_run16Rows.map Grid.ofRows
private theorem box17503_1_gram858_run16_eq : (box17503_1_gram858_run8.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a1438193a853a884a551a4)) = box17503_1_gram858_run16 := by decide +kernel

private def box17503_1_gram858_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram858_run16.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381a37195a893a850a884a5a9857183a943))).map Grid.toRows)
private def box17503_1_gram858_run24 : Option (Grid 11) := box17503_1_gram858_run24Rows.map Grid.ofRows
private theorem box17503_1_gram858_run24_eq : (box17503_1_gram858_run16.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381a37195a893a850a884a5a9857183a943)) = box17503_1_gram858_run24 := by decide +kernel

private def box17503_1_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram858_run24.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381))).map Grid.toRows)
private def box17503_1_gram858_run32 : Option (Grid 11) := box17503_1_gram858_run32Rows.map Grid.ofRows
private theorem box17503_1_gram858_run32_eq : (box17503_1_gram858_run24.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381)) = box17503_1_gram858_run32 := by decide +kernel

private def box17503_1_gram858_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram858_run32.bind (run row17503Orientation.signs 7 0x31909130931093a891a49052a941))).map Grid.toRows)
private def box17503_1_gram858_run40 : Option (Grid 11) := box17503_1_gram858_run40Rows.map Grid.ofRows
private theorem box17503_1_gram858_run40_eq : (box17503_1_gram858_run32.bind (run row17503Orientation.signs 7 0x31909130931093a891a49052a941)) = box17503_1_gram858_run40 := by decide +kernel

private theorem box17503_1_gram858_run : box17503_1_gram854_right.bind (run row17503Orientation.signs 47 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a1438193a853a884a551a487a354a19381a371a94191a851a891a451a4718387a184a154a140a1a081a941) = box17503_1_gram858_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a1438193a853a884a551a487a354a19381a371a94191a851a891a451a4718387a184a154a140a1a081a941 box17503_1_gram858_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a1438193a853a884a551a487a354a19381a371a94191a851a891a4 box17503_1_gram858_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a1438193a853a884a551a4 box17503_1_gram858_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381a37195a893a850a884a5a9857183a943 box17503_1_gram858_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381 box17503_1_gram858_run32_eq (box17503_1_gram858_run40_eq)))))

def box17503_1_gram858 : Tree 11 := .close 47 0x31909130931093a891a49052a9419231903195a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a1438193a853a884a551a487a354a19381a371a94191a851a891a451a4718387a184a154a140a1a081a941
private theorem box17503_1_gram858_checked : box17503_1_gram858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram854_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram858_run (by decide +kernel)

def box17503_1_gram854 : Tree 11 := .split 8 0x51a454a151a454a151a451a8a0818031 1 10 (182118449849976) box17503_1_gram855 box17503_1_gram858
private theorem box17503_1_gram854_checked : box17503_1_gram854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram853_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram854_run box17503_1_gram854_left_eq box17503_1_gram854_right_eq box17503_1_gram855_checked box17503_1_gram858_checked

private def box17503_1_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram853_right.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a382a3a293a3914391a251a9412150321093a8a198519891a451a4a19454a1a941215091a850a8a98591a451a495a354a1a941503193a853a8519891a451a4a941a31091a8a0818031))).map Grid.toRows)
private def box17503_1_gram859_run0 : Option (Grid 11) := box17503_1_gram859_run0Rows.map Grid.ofRows
private theorem box17503_1_gram859_run0_eq : (box17503_1_gram853_right.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a382a3a293a3914391a251a9412150321093a8a198519891a451a4a19454a1a941215091a850a8a98591a451a495a354a1a941503193a853a8519891a451a4a941a31091a8a0818031)) = box17503_1_gram859_run0 := by decide +kernel

private def box17503_1_gram859_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram859_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a382a3a293a3914391a251a9412150321093a8a198519891a451a4a19454a1a941215091a850a8a98591a451a495a354a1a941503193a853a8))).map Grid.toRows)
private def box17503_1_gram859_run8 : Option (Grid 11) := box17503_1_gram859_run8Rows.map Grid.ofRows
private theorem box17503_1_gram859_run8_eq : (box17503_1_gram859_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a382a3a293a3914391a251a9412150321093a8a198519891a451a4a19454a1a941215091a850a8a98591a451a495a354a1a941503193a853a8)) = box17503_1_gram859_run8 := by decide +kernel

private def box17503_1_gram859_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram859_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a382a3a293a3914391a251a9412150321093a8a198519891a451a4a19454a1a941215091a850a8a985))).map Grid.toRows)
private def box17503_1_gram859_run16 : Option (Grid 11) := box17503_1_gram859_run16Rows.map Grid.ofRows
private theorem box17503_1_gram859_run16_eq : (box17503_1_gram859_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a382a3a293a3914391a251a9412150321093a8a198519891a451a4a19454a1a941215091a850a8a985)) = box17503_1_gram859_run16 := by decide +kernel

private def box17503_1_gram859_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram859_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a382a3a293a3914391a251a9412150321093a8a198519891a4))).map Grid.toRows)
private def box17503_1_gram859_run24 : Option (Grid 11) := box17503_1_gram859_run24Rows.map Grid.ofRows
private theorem box17503_1_gram859_run24_eq : (box17503_1_gram859_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a382a3a293a3914391a251a9412150321093a8a198519891a4)) = box17503_1_gram859_run24 := by decide +kernel

private def box17503_1_gram859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram859_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a382a3a293a3914391))).map Grid.toRows)
private def box17503_1_gram859_run32 : Option (Grid 11) := box17503_1_gram859_run32Rows.map Grid.ofRows
private theorem box17503_1_gram859_run32_eq : (box17503_1_gram859_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a382a3a293a3914391)) = box17503_1_gram859_run32 := by decide +kernel

private def box17503_1_gram859_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram859_run32.bind (run row17503Orientation.signs 2 0x321032a8))).map Grid.toRows)
private def box17503_1_gram859_run40 : Option (Grid 11) := box17503_1_gram859_run40Rows.map Grid.ofRows
private theorem box17503_1_gram859_run40_eq : (box17503_1_gram859_run32.bind (run row17503Orientation.signs 2 0x321032a8)) = box17503_1_gram859_run40 := by decide +kernel

private theorem box17503_1_gram859_run : box17503_1_gram853_right.bind (run row17503Orientation.signs 42 0x321032a882a521a551a454a382a3a293a3914391a251a9412150321093a8a198519891a451a4a19454a1a941215091a850a8a98591a451a495a354a1a941503193a853a8519891a451a4a941a31091a8a0818031) = box17503_1_gram859_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x321032a882a521a551a454a382a3a293a3914391a251a9412150321093a8a198519891a451a4a19454a1a941215091a850a8a98591a451a495a354a1a941503193a853a8519891a451a4a941a31091a8a0818031 box17503_1_gram859_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a882a521a551a454a382a3a293a3914391a251a9412150321093a8a198519891a451a4a19454a1a941215091a850a8a98591a451a495a354a1a941503193a853a8 box17503_1_gram859_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a882a521a551a454a382a3a293a3914391a251a9412150321093a8a198519891a451a4a19454a1a941215091a850a8a985 box17503_1_gram859_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a882a521a551a454a382a3a293a3914391a251a9412150321093a8a198519891a4 box17503_1_gram859_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a882a521a551a454a382a3a293a3914391 box17503_1_gram859_run32_eq (box17503_1_gram859_run40_eq)))))

def box17503_1_gram859 : Tree 11 := .close 42 0x321032a882a521a551a454a382a3a293a3914391a251a9412150321093a8a198519891a451a4a19454a1a941215091a850a8a98591a451a495a354a1a941503193a853a8519891a451a4a941a31091a8a0818031
private theorem box17503_1_gram859_checked : box17503_1_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram853_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram859_run (by decide +kernel)

def box17503_1_gram853 : Tree 11 := .split 1 0x91a8 1 8 (170019590148610) box17503_1_gram854 box17503_1_gram859
private theorem box17503_1_gram853_checked : box17503_1_gram853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram849_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram853_run box17503_1_gram853_left_eq box17503_1_gram853_right_eq box17503_1_gram854_checked box17503_1_gram859_checked

def box17503_1_gram849 : Tree 11 := .split 1 0xa371 8 10 (-65487321938682) box17503_1_gram850 box17503_1_gram853
theorem box17503_1_gram849_checked : box17503_1_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram819_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram849_run box17503_1_gram849_left_eq box17503_1_gram849_right_eq box17503_1_gram850_checked box17503_1_gram853_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
