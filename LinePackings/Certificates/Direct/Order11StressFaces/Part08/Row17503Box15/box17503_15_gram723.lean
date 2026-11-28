module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram722_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_15_gram723_run0 : Option (Grid 11) := box17503_15_gram723_run0Rows.map Grid.ofRows
private theorem box17503_15_gram723_run0_eq : (box17503_15_gram722_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_15_gram723_run0 := by decide +kernel

private theorem box17503_15_gram723_run : box17503_15_gram722_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_15_gram723_run0 :=
  box17503_15_gram723_run0_eq

private def box17503_15_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram723_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram723_left : Option (Grid 11) := box17503_15_gram723_leftRows.map Grid.ofRows
private theorem box17503_15_gram723_left_eq : splitChild? row17503Orientation.signs box17503_15_gram723_run0 0 0 1 10 (90587810997658) false = box17503_15_gram723_left := by decide +kernel

private def box17503_15_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram723_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram723_right : Option (Grid 11) := box17503_15_gram723_rightRows.map Grid.ofRows
private theorem box17503_15_gram723_right_eq : splitChild? row17503Orientation.signs box17503_15_gram723_run0 0 0 1 10 (90587810997658) true = box17503_15_gram723_right := by decide +kernel

private def box17503_15_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram723_left.bind (run row17503Orientation.signs 8 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187a285918375a1938182a0a28582a0a2859183938182a040a17481a251904175a871a851a850a8a08791835183708387a153a8918487a384a140a1a381a081a371))).map Grid.toRows)
private def box17503_15_gram724_run0 : Option (Grid 11) := box17503_15_gram724_run0Rows.map Grid.ofRows
private theorem box17503_15_gram724_run0_eq : (box17503_15_gram723_left.bind (run row17503Orientation.signs 8 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187a285918375a1938182a0a28582a0a2859183938182a040a17481a251904175a871a851a850a8a08791835183708387a153a8918487a384a140a1a381a081a371)) = box17503_15_gram724_run0 := by decide +kernel

private def box17503_15_gram724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram724_run0.bind (run row17503Orientation.signs 8 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187a285918375a1938182a0a28582a0a2859183938182a040a17481a251904175a871a851a850a8a08791835183708387a1))).map Grid.toRows)
private def box17503_15_gram724_run8 : Option (Grid 11) := box17503_15_gram724_run8Rows.map Grid.ofRows
private theorem box17503_15_gram724_run8_eq : (box17503_15_gram724_run0.bind (run row17503Orientation.signs 8 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187a285918375a1938182a0a28582a0a2859183938182a040a17481a251904175a871a851a850a8a08791835183708387a1)) = box17503_15_gram724_run8 := by decide +kernel

private def box17503_15_gram724_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram724_run8.bind (run row17503Orientation.signs 8 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187a285918375a1938182a0a28582a0a2859183938182a040a17481a251904175a8))).map Grid.toRows)
private def box17503_15_gram724_run16 : Option (Grid 11) := box17503_15_gram724_run16Rows.map Grid.ofRows
private theorem box17503_15_gram724_run16_eq : (box17503_15_gram724_run8.bind (run row17503Orientation.signs 8 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187a285918375a1938182a0a28582a0a2859183938182a040a17481a251904175a8)) = box17503_15_gram724_run16 := by decide +kernel

private def box17503_15_gram724_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram724_run16.bind (run row17503Orientation.signs 8 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187a285918375a1938182a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram724_run24 : Option (Grid 11) := box17503_15_gram724_run24Rows.map Grid.ofRows
private theorem box17503_15_gram724_run24_eq : (box17503_15_gram724_run16.bind (run row17503Orientation.signs 8 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187a285918375a1938182a0a28582a0a285)) = box17503_15_gram724_run24 := by decide +kernel

private def box17503_15_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram724_run24.bind (run row17503Orientation.signs 8 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187))).map Grid.toRows)
private def box17503_15_gram724_run32 : Option (Grid 11) := box17503_15_gram724_run32Rows.map Grid.ofRows
private theorem box17503_15_gram724_run32_eq : (box17503_15_gram724_run24.bind (run row17503Orientation.signs 8 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187)) = box17503_15_gram724_run32 := by decide +kernel

private def box17503_15_gram724_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram724_run32.bind (run row17503Orientation.signs 8 0x51879276a285728575a182a05187a28575a182a0))).map Grid.toRows)
private def box17503_15_gram724_run40 : Option (Grid 11) := box17503_15_gram724_run40Rows.map Grid.ofRows
private theorem box17503_15_gram724_run40_eq : (box17503_15_gram724_run32.bind (run row17503Orientation.signs 8 0x51879276a285728575a182a05187a28575a182a0)) = box17503_15_gram724_run40 := by decide +kernel

private def box17503_15_gram724_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram724_run40.bind (run row17503Orientation.signs 2 0x51879276))).map Grid.toRows)
private def box17503_15_gram724_run48 : Option (Grid 11) := box17503_15_gram724_run48Rows.map Grid.ofRows
private theorem box17503_15_gram724_run48_eq : (box17503_15_gram724_run40.bind (run row17503Orientation.signs 2 0x51879276)) = box17503_15_gram724_run48 := by decide +kernel

private theorem box17503_15_gram724_run : box17503_15_gram723_left.bind (run row17503Orientation.signs 50 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187a285918375a1938182a0a28582a0a2859183938182a040a17481a251904175a871a851a850a8a08791835183708387a153a8918487a384a140a1a381a081a371) = box17503_15_gram724_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187a285918375a1938182a0a28582a0a2859183938182a040a17481a251904175a871a851a850a8a08791835183708387a153a8918487a384a140a1a381a081a371 box17503_15_gram724_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187a285918375a1938182a0a28582a0a2859183938182a040a17481a251904175a871a851a850a8a08791835183708387a1 box17503_15_gram724_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187a285918375a1938182a0a28582a0a2859183938182a040a17481a251904175a8 box17503_15_gram724_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187a285918375a1938182a0a28582a0a285 box17503_15_gram724_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187 box17503_15_gram724_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x51879276a285728575a182a05187a28575a182a0 box17503_15_gram724_run40_eq (box17503_15_gram724_run48_eq))))))

private def box17503_15_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram724_run48 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram724_left : Option (Grid 11) := box17503_15_gram724_leftRows.map Grid.ofRows
private theorem box17503_15_gram724_left_eq : splitChild? row17503Orientation.signs box17503_15_gram724_run48 0 0 8 10 (-66030530111298) false = box17503_15_gram724_left := by decide +kernel

private def box17503_15_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram724_run48 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram724_right : Option (Grid 11) := box17503_15_gram724_rightRows.map Grid.ofRows
private theorem box17503_15_gram724_right_eq : splitChild? row17503Orientation.signs box17503_15_gram724_run48 0 0 8 10 (-66030530111298) true = box17503_15_gram724_right := by decide +kernel

private def box17503_15_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram724_left.bind (run row17503Orientation.signs 8 0x9276728597a4976275a174a192a172a1a92121a0a98075a851a89276a28572859184905275a184a082a0))).map Grid.toRows)
private def box17503_15_gram725_run0 : Option (Grid 11) := box17503_15_gram725_run0Rows.map Grid.ofRows
private theorem box17503_15_gram725_run0_eq : (box17503_15_gram724_left.bind (run row17503Orientation.signs 8 0x9276728597a4976275a174a192a172a1a92121a0a98075a851a89276a28572859184905275a184a082a0)) = box17503_15_gram725_run0 := by decide +kernel

private def box17503_15_gram725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram725_run0.bind (run row17503Orientation.signs 8 0x9276728597a4976275a174a192a172a1a92121a0a98075a851a8))).map Grid.toRows)
private def box17503_15_gram725_run8 : Option (Grid 11) := box17503_15_gram725_run8Rows.map Grid.ofRows
private theorem box17503_15_gram725_run8_eq : (box17503_15_gram725_run0.bind (run row17503Orientation.signs 8 0x9276728597a4976275a174a192a172a1a92121a0a98075a851a8)) = box17503_15_gram725_run8 := by decide +kernel

private def box17503_15_gram725_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram725_run8.bind (run row17503Orientation.signs 5 0x9276728597a4976275a1))).map Grid.toRows)
private def box17503_15_gram725_run16 : Option (Grid 11) := box17503_15_gram725_run16Rows.map Grid.ofRows
private theorem box17503_15_gram725_run16_eq : (box17503_15_gram725_run8.bind (run row17503Orientation.signs 5 0x9276728597a4976275a1)) = box17503_15_gram725_run16 := by decide +kernel

private theorem box17503_15_gram725_run : box17503_15_gram724_left.bind (run row17503Orientation.signs 21 0x9276728597a4976275a174a192a172a1a92121a0a98075a851a89276a28572859184905275a184a082a0) = box17503_15_gram725_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9276728597a4976275a174a192a172a1a92121a0a98075a851a89276a28572859184905275a184a082a0 box17503_15_gram725_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9276728597a4976275a174a192a172a1a92121a0a98075a851a8 box17503_15_gram725_run8_eq (box17503_15_gram725_run16_eq))

def box17503_15_gram725 : Tree 11 := .close 21 0x9276728597a4976275a174a192a172a1a92121a0a98075a851a89276a28572859184905275a184a082a0
private theorem box17503_15_gram725_checked : box17503_15_gram725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram724_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram725_run (by decide +kernel)

private def box17503_15_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram724_right.bind (run row17503Orientation.signs 8 0x927697a4976274a192a1a92121a0a980a08792767285918487a184a1a081))).map Grid.toRows)
private def box17503_15_gram726_run0 : Option (Grid 11) := box17503_15_gram726_run0Rows.map Grid.ofRows
private theorem box17503_15_gram726_run0_eq : (box17503_15_gram724_right.bind (run row17503Orientation.signs 8 0x927697a4976274a192a1a92121a0a980a08792767285918487a184a1a081)) = box17503_15_gram726_run0 := by decide +kernel

private def box17503_15_gram726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram726_run0.bind (run row17503Orientation.signs 7 0x927697a4976274a192a1a92121a0))).map Grid.toRows)
private def box17503_15_gram726_run8 : Option (Grid 11) := box17503_15_gram726_run8Rows.map Grid.ofRows
private theorem box17503_15_gram726_run8_eq : (box17503_15_gram726_run0.bind (run row17503Orientation.signs 7 0x927697a4976274a192a1a92121a0)) = box17503_15_gram726_run8 := by decide +kernel

private theorem box17503_15_gram726_run : box17503_15_gram724_right.bind (run row17503Orientation.signs 15 0x927697a4976274a192a1a92121a0a980a08792767285918487a184a1a081) = box17503_15_gram726_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a4976274a192a1a92121a0a980a08792767285918487a184a1a081 box17503_15_gram726_run0_eq (box17503_15_gram726_run8_eq)

def box17503_15_gram726 : Tree 11 := .close 15 0x927697a4976274a192a1a92121a0a980a08792767285918487a184a1a081
private theorem box17503_15_gram726_checked : box17503_15_gram726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram724_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram726_run (by decide +kernel)

def box17503_15_gram724 : Tree 11 := .split 50 0x51879276a285728575a182a05187a28575a182a05187a28575a182a0a285978182a05187a285918375a1938182a0a28582a0a2859183938182a040a17481a251904175a871a851a850a8a08791835183708387a153a8918487a384a140a1a381a081a371 8 10 (-66030530111298) box17503_15_gram725 box17503_15_gram726
private theorem box17503_15_gram724_checked : box17503_15_gram724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram723_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram724_run box17503_15_gram724_left_eq box17503_15_gram724_right_eq box17503_15_gram725_checked box17503_15_gram726_checked

private def box17503_15_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram723_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_15_gram727_run0 : Option (Grid 11) := box17503_15_gram727_run0Rows.map Grid.ofRows
private theorem box17503_15_gram727_run0_eq : (box17503_15_gram723_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_15_gram727_run0 := by decide +kernel

private theorem box17503_15_gram727_run : box17503_15_gram723_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_15_gram727_run0 :=
  box17503_15_gram727_run0_eq

private def box17503_15_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram727_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram727_left : Option (Grid 11) := box17503_15_gram727_leftRows.map Grid.ofRows
private theorem box17503_15_gram727_left_eq : splitChild? row17503Orientation.signs box17503_15_gram727_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram727_left := by decide +kernel

private def box17503_15_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram727_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram727_right : Option (Grid 11) := box17503_15_gram727_rightRows.map Grid.ofRows
private theorem box17503_15_gram727_right_eq : splitChild? row17503Orientation.signs box17503_15_gram727_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram727_right := by decide +kernel

private def box17503_15_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram727_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a0879183938182a070a8a08787a14251904187a575a154a14081a25151a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram728_run0 : Option (Grid 11) := box17503_15_gram728_run0Rows.map Grid.ofRows
private theorem box17503_15_gram728_run0_eq : (box17503_15_gram727_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a0879183938182a070a8a08787a14251904187a575a154a14081a25151a8918484a1a081)) = box17503_15_gram728_run0 := by decide +kernel

private def box17503_15_gram728_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram728_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a0879183938182a070a8a08787a14251904187a5))).map Grid.toRows)
private def box17503_15_gram728_run8 : Option (Grid 11) := box17503_15_gram728_run8Rows.map Grid.ofRows
private theorem box17503_15_gram728_run8_eq : (box17503_15_gram728_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a0879183938182a070a8a08787a14251904187a5)) = box17503_15_gram728_run8 := by decide +kernel

private def box17503_15_gram728_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram728_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a0879183))).map Grid.toRows)
private def box17503_15_gram728_run16 : Option (Grid 11) := box17503_15_gram728_run16Rows.map Grid.ofRows
private theorem box17503_15_gram728_run16_eq : (box17503_15_gram728_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a0879183)) = box17503_15_gram728_run16 := by decide +kernel

private def box17503_15_gram728_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram728_run16.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram728_run24 : Option (Grid 11) := box17503_15_gram728_run24Rows.map Grid.ofRows
private theorem box17503_15_gram728_run24_eq : (box17503_15_gram728_run16.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_15_gram728_run24 := by decide +kernel

private theorem box17503_15_gram728_run : box17503_15_gram727_left.bind (run row17503Orientation.signs 31 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a0879183938182a070a8a08787a14251904187a575a154a14081a25151a8918484a1a081) = box17503_15_gram728_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a0879183938182a070a8a08787a14251904187a575a154a14081a25151a8918484a1a081 box17503_15_gram728_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a0879183938182a070a8a08787a14251904187a5 box17503_15_gram728_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a0879183 box17503_15_gram728_run16_eq (box17503_15_gram728_run24_eq)))

private def box17503_15_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram728_run24 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram728_left : Option (Grid 11) := box17503_15_gram728_leftRows.map Grid.ofRows
private theorem box17503_15_gram728_left_eq : splitChild? row17503Orientation.signs box17503_15_gram728_run24 0 0 1 8 (165292165390749) false = box17503_15_gram728_left := by decide +kernel

private def box17503_15_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram728_run24 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram728_right : Option (Grid 11) := box17503_15_gram728_rightRows.map Grid.ofRows
private theorem box17503_15_gram728_right_eq : splitChild? row17503Orientation.signs box17503_15_gram728_run24 0 0 1 8 (165292165390749) true = box17503_15_gram728_right := by decide +kernel

private def box17503_15_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram728_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a9819781725182a021a071a851a8a087927672859184918387a184a197819381a081))).map Grid.toRows)
private def box17503_15_gram729_run0 : Option (Grid 11) := box17503_15_gram729_run0Rows.map Grid.ofRows
private theorem box17503_15_gram729_run0_eq : (box17503_15_gram728_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a9819781725182a021a071a851a8a087927672859184918387a184a197819381a081)) = box17503_15_gram729_run0 := by decide +kernel

private def box17503_15_gram729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram729_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a9819781725182a021a071a851a8a0879276))).map Grid.toRows)
private def box17503_15_gram729_run8 : Option (Grid 11) := box17503_15_gram729_run8Rows.map Grid.ofRows
private theorem box17503_15_gram729_run8_eq : (box17503_15_gram729_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a9819781725182a021a071a851a8a0879276)) = box17503_15_gram729_run8 := by decide +kernel

private def box17503_15_gram729_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram729_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a981))).map Grid.toRows)
private def box17503_15_gram729_run16 : Option (Grid 11) := box17503_15_gram729_run16Rows.map Grid.ofRows
private theorem box17503_15_gram729_run16_eq : (box17503_15_gram729_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a981)) = box17503_15_gram729_run16 := by decide +kernel

private theorem box17503_15_gram729_run : box17503_15_gram728_left.bind (run row17503Orientation.signs 24 0x21a7219772969276a285976292a1a9819781725182a021a071a851a8a087927672859184918387a184a197819381a081) = box17503_15_gram729_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276a285976292a1a9819781725182a021a071a851a8a087927672859184918387a184a197819381a081 box17503_15_gram729_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276a285976292a1a9819781725182a021a071a851a8a0879276 box17503_15_gram729_run8_eq (box17503_15_gram729_run16_eq))

def box17503_15_gram729 : Tree 11 := .close 24 0x21a7219772969276a285976292a1a9819781725182a021a071a851a8a087927672859184918387a184a197819381a081
private theorem box17503_15_gram729_checked : box17503_15_gram729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram728_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram729_run (by decide +kernel)

private def box17503_15_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram728_right.bind (run row17503Orientation.signs 8 0xa19291729762a94292a142a121a0a940a920429872969276a285905292a19781725182a021a09276a28590849183954375a154a1a9819781938143814081725182a021a053a851a850a8a2859184918384a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_15_gram730_run0 : Option (Grid 11) := box17503_15_gram730_run0Rows.map Grid.ofRows
private theorem box17503_15_gram730_run0_eq : (box17503_15_gram728_right.bind (run row17503Orientation.signs 8 0xa19291729762a94292a142a121a0a940a920429872969276a285905292a19781725182a021a09276a28590849183954375a154a1a9819781938143814081725182a021a053a851a850a8a2859184918384a1a3819381a081803182a0)) = box17503_15_gram730_run0 := by decide +kernel

private def box17503_15_gram730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram730_run0.bind (run row17503Orientation.signs 8 0xa19291729762a94292a142a121a0a940a920429872969276a285905292a19781725182a021a09276a28590849183954375a154a1a9819781938143814081725182a021a053a851a850a8a285))).map Grid.toRows)
private def box17503_15_gram730_run8 : Option (Grid 11) := box17503_15_gram730_run8Rows.map Grid.ofRows
private theorem box17503_15_gram730_run8_eq : (box17503_15_gram730_run0.bind (run row17503Orientation.signs 8 0xa19291729762a94292a142a121a0a940a920429872969276a285905292a19781725182a021a09276a28590849183954375a154a1a9819781938143814081725182a021a053a851a850a8a285)) = box17503_15_gram730_run8 := by decide +kernel

private def box17503_15_gram730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram730_run8.bind (run row17503Orientation.signs 8 0xa19291729762a94292a142a121a0a940a920429872969276a285905292a19781725182a021a09276a28590849183954375a154a1a981978193814381))).map Grid.toRows)
private def box17503_15_gram730_run16 : Option (Grid 11) := box17503_15_gram730_run16Rows.map Grid.ofRows
private theorem box17503_15_gram730_run16_eq : (box17503_15_gram730_run8.bind (run row17503Orientation.signs 8 0xa19291729762a94292a142a121a0a940a920429872969276a285905292a19781725182a021a09276a28590849183954375a154a1a981978193814381)) = box17503_15_gram730_run16 := by decide +kernel

private def box17503_15_gram730_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram730_run16.bind (run row17503Orientation.signs 8 0xa19291729762a94292a142a121a0a940a920429872969276a285905292a19781725182a021a09276a2859084))).map Grid.toRows)
private def box17503_15_gram730_run24 : Option (Grid 11) := box17503_15_gram730_run24Rows.map Grid.ofRows
private theorem box17503_15_gram730_run24_eq : (box17503_15_gram730_run16.bind (run row17503Orientation.signs 8 0xa19291729762a94292a142a121a0a940a920429872969276a285905292a19781725182a021a09276a2859084)) = box17503_15_gram730_run24 := by decide +kernel

private def box17503_15_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram730_run24.bind (run row17503Orientation.signs 8 0xa19291729762a94292a142a121a0a940a920429872969276a2859052))).map Grid.toRows)
private def box17503_15_gram730_run32 : Option (Grid 11) := box17503_15_gram730_run32Rows.map Grid.ofRows
private theorem box17503_15_gram730_run32_eq : (box17503_15_gram730_run24.bind (run row17503Orientation.signs 8 0xa19291729762a94292a142a121a0a940a920429872969276a2859052)) = box17503_15_gram730_run32 := by decide +kernel

private def box17503_15_gram730_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram730_run32.bind (run row17503Orientation.signs 6 0xa19291729762a94292a142a1))).map Grid.toRows)
private def box17503_15_gram730_run40 : Option (Grid 11) := box17503_15_gram730_run40Rows.map Grid.ofRows
private theorem box17503_15_gram730_run40_eq : (box17503_15_gram730_run32.bind (run row17503Orientation.signs 6 0xa19291729762a94292a142a1)) = box17503_15_gram730_run40 := by decide +kernel

private theorem box17503_15_gram730_run : box17503_15_gram728_right.bind (run row17503Orientation.signs 46 0xa19291729762a94292a142a121a0a940a920429872969276a285905292a19781725182a021a09276a28590849183954375a154a1a9819781938143814081725182a021a053a851a850a8a2859184918384a1a3819381a081803182a0) = box17503_15_gram730_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0xa19291729762a94292a142a121a0a940a920429872969276a285905292a19781725182a021a09276a28590849183954375a154a1a9819781938143814081725182a021a053a851a850a8a2859184918384a1a3819381a081803182a0 box17503_15_gram730_run0_eq (run_from_eq row17503Orientation.signs 8 30 0xa19291729762a94292a142a121a0a940a920429872969276a285905292a19781725182a021a09276a28590849183954375a154a1a9819781938143814081725182a021a053a851a850a8a285 box17503_15_gram730_run8_eq (run_from_eq row17503Orientation.signs 8 22 0xa19291729762a94292a142a121a0a940a920429872969276a285905292a19781725182a021a09276a28590849183954375a154a1a981978193814381 box17503_15_gram730_run16_eq (run_from_eq row17503Orientation.signs 8 14 0xa19291729762a94292a142a121a0a940a920429872969276a285905292a19781725182a021a09276a2859084 box17503_15_gram730_run24_eq (run_from_eq row17503Orientation.signs 8 6 0xa19291729762a94292a142a121a0a940a920429872969276a2859052 box17503_15_gram730_run32_eq (box17503_15_gram730_run40_eq)))))

def box17503_15_gram730 : Tree 11 := .close 46 0xa19291729762a94292a142a121a0a940a920429872969276a285905292a19781725182a021a09276a28590849183954375a154a1a9819781938143814081725182a021a053a851a850a8a2859184918384a1a3819381a081803182a0
private theorem box17503_15_gram730_checked : box17503_15_gram730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram728_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram730_run (by decide +kernel)

def box17503_15_gram728 : Tree 11 := .split 31 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a0879183938182a070a8a08787a14251904187a575a154a14081a25151a8918484a1a081 1 8 (165292165390749) box17503_15_gram729 box17503_15_gram730
private theorem box17503_15_gram728_checked : box17503_15_gram728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram727_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram728_run box17503_15_gram728_left_eq box17503_15_gram728_right_eq box17503_15_gram729_checked box17503_15_gram730_checked

private def box17503_15_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram727_right.bind (run row17503Orientation.signs 8 0xa2859183938182a0a285918382a0a28572859184938184a082a042a0a28540a182a0a087a28582a075a871a870a8a08787a175a1a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram731_run0 : Option (Grid 11) := box17503_15_gram731_run0Rows.map Grid.ofRows
private theorem box17503_15_gram731_run0_eq : (box17503_15_gram727_right.bind (run row17503Orientation.signs 8 0xa2859183938182a0a285918382a0a28572859184938184a082a042a0a28540a182a0a087a28582a075a871a870a8a08787a175a1a25151a8918487a384a1a381a081)) = box17503_15_gram731_run0 := by decide +kernel

private def box17503_15_gram731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram731_run0.bind (run row17503Orientation.signs 8 0xa2859183938182a0a285918382a0a28572859184938184a082a042a0a28540a182a0a087a28582a075a871a870a8a08787a1))).map Grid.toRows)
private def box17503_15_gram731_run8 : Option (Grid 11) := box17503_15_gram731_run8Rows.map Grid.ofRows
private theorem box17503_15_gram731_run8_eq : (box17503_15_gram731_run0.bind (run row17503Orientation.signs 8 0xa2859183938182a0a285918382a0a28572859184938184a082a042a0a28540a182a0a087a28582a075a871a870a8a08787a1)) = box17503_15_gram731_run8 := by decide +kernel

private def box17503_15_gram731_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram731_run8.bind (run row17503Orientation.signs 8 0xa2859183938182a0a285918382a0a28572859184938184a082a042a0a28540a182a0))).map Grid.toRows)
private def box17503_15_gram731_run16 : Option (Grid 11) := box17503_15_gram731_run16Rows.map Grid.ofRows
private theorem box17503_15_gram731_run16_eq : (box17503_15_gram731_run8.bind (run row17503Orientation.signs 8 0xa2859183938182a0a285918382a0a28572859184938184a082a042a0a28540a182a0)) = box17503_15_gram731_run16 := by decide +kernel

private def box17503_15_gram731_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram731_run16.bind (run row17503Orientation.signs 8 0xa2859183938182a0a285918382a0a2857285))).map Grid.toRows)
private def box17503_15_gram731_run24 : Option (Grid 11) := box17503_15_gram731_run24Rows.map Grid.ofRows
private theorem box17503_15_gram731_run24_eq : (box17503_15_gram731_run16.bind (run row17503Orientation.signs 8 0xa2859183938182a0a285918382a0a2857285)) = box17503_15_gram731_run24 := by decide +kernel

private def box17503_15_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram731_run24.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram731_run32 : Option (Grid 11) := box17503_15_gram731_run32Rows.map Grid.ofRows
private theorem box17503_15_gram731_run32_eq : (box17503_15_gram731_run24.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram731_run32 := by decide +kernel

private theorem box17503_15_gram731_run : box17503_15_gram727_right.bind (run row17503Orientation.signs 33 0xa2859183938182a0a285918382a0a28572859184938184a082a042a0a28540a182a0a087a28582a075a871a870a8a08787a175a1a25151a8918487a384a1a381a081) = box17503_15_gram731_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa2859183938182a0a285918382a0a28572859184938184a082a042a0a28540a182a0a087a28582a075a871a870a8a08787a175a1a25151a8918487a384a1a381a081 box17503_15_gram731_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa2859183938182a0a285918382a0a28572859184938184a082a042a0a28540a182a0a087a28582a075a871a870a8a08787a1 box17503_15_gram731_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa2859183938182a0a285918382a0a28572859184938184a082a042a0a28540a182a0 box17503_15_gram731_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa2859183938182a0a285918382a0a2857285 box17503_15_gram731_run24_eq (box17503_15_gram731_run32_eq))))

private def box17503_15_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram731_run32 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram731_left : Option (Grid 11) := box17503_15_gram731_leftRows.map Grid.ofRows
private theorem box17503_15_gram731_left_eq : splitChild? row17503Orientation.signs box17503_15_gram731_run32 0 0 1 8 (165292165390749) false = box17503_15_gram731_left := by decide +kernel

private def box17503_15_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram731_run32 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram731_right : Option (Grid 11) := box17503_15_gram731_rightRows.map Grid.ofRows
private theorem box17503_15_gram731_right_eq : splitChild? row17503Orientation.signs box17503_15_gram731_run32 0 0 1 8 (165292165390749) true = box17503_15_gram731_right := by decide +kernel

private def box17503_15_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram731_left.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a285728591849183708387a184a1a98197819381a081803182a021a0))).map Grid.toRows)
private def box17503_15_gram732_run0 : Option (Grid 11) := box17503_15_gram732_run0Rows.map Grid.ofRows
private theorem box17503_15_gram732_run0_eq : (box17503_15_gram731_left.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a285728591849183708387a184a1a98197819381a081803182a021a0)) = box17503_15_gram732_run0 := by decide +kernel

private def box17503_15_gram732_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram732_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a285728591849183708387a1))).map Grid.toRows)
private def box17503_15_gram732_run8 : Option (Grid 11) := box17503_15_gram732_run8Rows.map Grid.ofRows
private theorem box17503_15_gram732_run8_eq : (box17503_15_gram732_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a285728591849183708387a1)) = box17503_15_gram732_run8 := by decide +kernel

private def box17503_15_gram732_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram732_run8.bind (run row17503Orientation.signs 4 0x932121a0321021a9))).map Grid.toRows)
private def box17503_15_gram732_run16 : Option (Grid 11) := box17503_15_gram732_run16Rows.map Grid.ofRows
private theorem box17503_15_gram732_run16_eq : (box17503_15_gram732_run8.bind (run row17503Orientation.signs 4 0x932121a0321021a9)) = box17503_15_gram732_run16 := by decide +kernel

private theorem box17503_15_gram732_run : box17503_15_gram731_left.bind (run row17503Orientation.signs 20 0x932121a0321021a9a0879276a285728591849183708387a184a1a98197819381a081803182a021a0) = box17503_15_gram732_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x932121a0321021a9a0879276a285728591849183708387a184a1a98197819381a081803182a021a0 box17503_15_gram732_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x932121a0321021a9a0879276a285728591849183708387a1 box17503_15_gram732_run8_eq (box17503_15_gram732_run16_eq))

def box17503_15_gram732 : Tree 11 := .close 20 0x932121a0321021a9a0879276a285728591849183708387a184a1a98197819381a081803182a021a0
private theorem box17503_15_gram732_checked : box17503_15_gram732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram731_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram732_run (by decide +kernel)

private def box17503_15_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram731_right.bind (run row17503Orientation.signs 8 0x81949183934242a19381438121a032404298a0879276a2859184918384a192a140a1a981978193814381a081803182a021a0))).map Grid.toRows)
private def box17503_15_gram733_run0 : Option (Grid 11) := box17503_15_gram733_run0Rows.map Grid.ofRows
private theorem box17503_15_gram733_run0_eq : (box17503_15_gram731_right.bind (run row17503Orientation.signs 8 0x81949183934242a19381438121a032404298a0879276a2859184918384a192a140a1a981978193814381a081803182a021a0)) = box17503_15_gram733_run0 := by decide +kernel

private def box17503_15_gram733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram733_run0.bind (run row17503Orientation.signs 8 0x81949183934242a19381438121a032404298a0879276a2859184918384a192a140a1))).map Grid.toRows)
private def box17503_15_gram733_run8 : Option (Grid 11) := box17503_15_gram733_run8Rows.map Grid.ofRows
private theorem box17503_15_gram733_run8_eq : (box17503_15_gram733_run0.bind (run row17503Orientation.signs 8 0x81949183934242a19381438121a032404298a0879276a2859184918384a192a140a1)) = box17503_15_gram733_run8 := by decide +kernel

private def box17503_15_gram733_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram733_run8.bind (run row17503Orientation.signs 8 0x81949183934242a19381438121a032404298))).map Grid.toRows)
private def box17503_15_gram733_run16 : Option (Grid 11) := box17503_15_gram733_run16Rows.map Grid.ofRows
private theorem box17503_15_gram733_run16_eq : (box17503_15_gram733_run8.bind (run row17503Orientation.signs 8 0x81949183934242a19381438121a032404298)) = box17503_15_gram733_run16 := by decide +kernel

private def box17503_15_gram733_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram733_run16.bind (run row17503Orientation.signs 1 0x8194))).map Grid.toRows)
private def box17503_15_gram733_run24 : Option (Grid 11) := box17503_15_gram733_run24Rows.map Grid.ofRows
private theorem box17503_15_gram733_run24_eq : (box17503_15_gram733_run16.bind (run row17503Orientation.signs 1 0x8194)) = box17503_15_gram733_run24 := by decide +kernel

private theorem box17503_15_gram733_run : box17503_15_gram731_right.bind (run row17503Orientation.signs 25 0x81949183934242a19381438121a032404298a0879276a2859184918384a192a140a1a981978193814381a081803182a021a0) = box17503_15_gram733_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x81949183934242a19381438121a032404298a0879276a2859184918384a192a140a1a981978193814381a081803182a021a0 box17503_15_gram733_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x81949183934242a19381438121a032404298a0879276a2859184918384a192a140a1 box17503_15_gram733_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x81949183934242a19381438121a032404298 box17503_15_gram733_run16_eq (box17503_15_gram733_run24_eq)))

def box17503_15_gram733 : Tree 11 := .close 25 0x81949183934242a19381438121a032404298a0879276a2859184918384a192a140a1a981978193814381a081803182a021a0
private theorem box17503_15_gram733_checked : box17503_15_gram733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram731_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram733_run (by decide +kernel)

def box17503_15_gram731 : Tree 11 := .split 33 0xa2859183938182a0a285918382a0a28572859184938184a082a042a0a28540a182a0a087a28582a075a871a870a8a08787a175a1a25151a8918487a384a1a381a081 1 8 (165292165390749) box17503_15_gram732 box17503_15_gram733
private theorem box17503_15_gram731_checked : box17503_15_gram731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram727_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram731_run box17503_15_gram731_left_eq box17503_15_gram731_right_eq box17503_15_gram732_checked box17503_15_gram733_checked

def box17503_15_gram727 : Tree 11 := .split 1 0x51a4 8 10 (-66030530111298) box17503_15_gram728 box17503_15_gram731
private theorem box17503_15_gram727_checked : box17503_15_gram727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram723_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram727_run box17503_15_gram727_left_eq box17503_15_gram727_right_eq box17503_15_gram728_checked box17503_15_gram731_checked

def box17503_15_gram723 : Tree 11 := .split 3 0xa083a3818031 1 10 (90587810997658) box17503_15_gram724 box17503_15_gram727
theorem box17503_15_gram723_checked : box17503_15_gram723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram722_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram723_run box17503_15_gram723_left_eq box17503_15_gram723_right_eq box17503_15_gram724_checked box17503_15_gram727_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
