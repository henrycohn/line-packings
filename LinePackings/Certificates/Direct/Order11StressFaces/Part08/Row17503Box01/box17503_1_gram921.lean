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
private def box17503_1_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram895_right.bind (run row17503Orientation.signs 5 0x84a554a151a451a8a083))).map Grid.toRows)
private def box17503_1_gram921_run0 : Option (Grid 11) := box17503_1_gram921_run0Rows.map Grid.ofRows
private theorem box17503_1_gram921_run0_eq : (box17503_1_gram895_right.bind (run row17503Orientation.signs 5 0x84a554a151a451a8a083)) = box17503_1_gram921_run0 := by decide +kernel

private theorem box17503_1_gram921_run : box17503_1_gram895_right.bind (run row17503Orientation.signs 5 0x84a554a151a451a8a083) = box17503_1_gram921_run0 :=
  box17503_1_gram921_run0_eq

private def box17503_1_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram921_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram921_left : Option (Grid 11) := box17503_1_gram921_leftRows.map Grid.ofRows
private theorem box17503_1_gram921_left_eq : splitChild? row17503Orientation.signs box17503_1_gram921_run0 0 0 1 8 (170019590148610) false = box17503_1_gram921_left := by decide +kernel

private def box17503_1_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram921_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram921_right : Option (Grid 11) := box17503_1_gram921_rightRows.map Grid.ofRows
private theorem box17503_1_gram921_right_eq : splitChild? row17503Orientation.signs box17503_1_gram921_run0 0 0 1 8 (170019590148610) true = box17503_1_gram921_right := by decide +kernel

private def box17503_1_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram921_left.bind (run row17503Orientation.signs 4 0x93814381a0818031))).map Grid.toRows)
private def box17503_1_gram922_run0 : Option (Grid 11) := box17503_1_gram922_run0Rows.map Grid.ofRows
private theorem box17503_1_gram922_run0_eq : (box17503_1_gram921_left.bind (run row17503Orientation.signs 4 0x93814381a0818031)) = box17503_1_gram922_run0 := by decide +kernel

private theorem box17503_1_gram922_run : box17503_1_gram921_left.bind (run row17503Orientation.signs 4 0x93814381a0818031) = box17503_1_gram922_run0 :=
  box17503_1_gram922_run0_eq

private def box17503_1_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram922_run0 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram922_left : Option (Grid 11) := box17503_1_gram922_leftRows.map Grid.ofRows
private theorem box17503_1_gram922_left_eq : splitChild? row17503Orientation.signs box17503_1_gram922_run0 0 0 1 10 (156200421425244) false = box17503_1_gram922_left := by decide +kernel

private def box17503_1_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram922_run0 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram922_right : Option (Grid 11) := box17503_1_gram922_rightRows.map Grid.ofRows
private theorem box17503_1_gram922_right_eq : splitChild? row17503Orientation.signs box17503_1_gram922_run0 0 0 1 10 (156200421425244) true = box17503_1_gram922_right := by decide +kernel

private def box17503_1_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram922_left.bind (run row17503Orientation.signs 8 0xa251a941903151a851a49184918384a154a140a1a081))).map Grid.toRows)
private def box17503_1_gram923_run0 : Option (Grid 11) := box17503_1_gram923_run0Rows.map Grid.ofRows
private theorem box17503_1_gram923_run0_eq : (box17503_1_gram922_left.bind (run row17503Orientation.signs 8 0xa251a941903151a851a49184918384a154a140a1a081)) = box17503_1_gram923_run0 := by decide +kernel

private def box17503_1_gram923_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram923_run0.bind (run row17503Orientation.signs 3 0xa251a9419031))).map Grid.toRows)
private def box17503_1_gram923_run8 : Option (Grid 11) := box17503_1_gram923_run8Rows.map Grid.ofRows
private theorem box17503_1_gram923_run8_eq : (box17503_1_gram923_run0.bind (run row17503Orientation.signs 3 0xa251a9419031)) = box17503_1_gram923_run8 := by decide +kernel

private theorem box17503_1_gram923_run : box17503_1_gram922_left.bind (run row17503Orientation.signs 11 0xa251a941903151a851a49184918384a154a140a1a081) = box17503_1_gram923_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa251a941903151a851a49184918384a154a140a1a081 box17503_1_gram923_run0_eq (box17503_1_gram923_run8_eq)

private def box17503_1_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram923_run8 0 0 8 10 (-692250876852) false).map Grid.toRows)
private def box17503_1_gram923_left : Option (Grid 11) := box17503_1_gram923_leftRows.map Grid.ofRows
private theorem box17503_1_gram923_left_eq : splitChild? row17503Orientation.signs box17503_1_gram923_run8 0 0 8 10 (-692250876852) false = box17503_1_gram923_left := by decide +kernel

private def box17503_1_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram923_run8 0 0 8 10 (-692250876852) true).map Grid.toRows)
private def box17503_1_gram923_right : Option (Grid 11) := box17503_1_gram923_rightRows.map Grid.ofRows
private theorem box17503_1_gram923_right_eq : splitChild? row17503Orientation.signs box17503_1_gram923_run8 0 0 8 10 (-692250876852) true = box17503_1_gram923_right := by decide +kernel

private def box17503_1_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram923_left.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a0324093a892a8a2984298a285a941923182a042a0213032a8a285918382a093a8a285a38182a0))).map Grid.toRows)
private def box17503_1_gram924_run0 : Option (Grid 11) := box17503_1_gram924_run0Rows.map Grid.ofRows
private theorem box17503_1_gram924_run0_eq : (box17503_1_gram923_left.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a0324093a892a8a2984298a285a941923182a042a0213032a8a285918382a093a8a285a38182a0)) = box17503_1_gram924_run0 := by decide +kernel

private def box17503_1_gram924_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram924_run0.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a0324093a892a8a2984298a285a941923182a042a02130))).map Grid.toRows)
private def box17503_1_gram924_run8 : Option (Grid 11) := box17503_1_gram924_run8Rows.map Grid.ofRows
private theorem box17503_1_gram924_run8_eq : (box17503_1_gram924_run0.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a0324093a892a8a2984298a285a941923182a042a02130)) = box17503_1_gram924_run8 := by decide +kernel

private def box17503_1_gram924_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram924_run8.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a0324093a892a8))).map Grid.toRows)
private def box17503_1_gram924_run16 : Option (Grid 11) := box17503_1_gram924_run16Rows.map Grid.ofRows
private theorem box17503_1_gram924_run16_eq : (box17503_1_gram924_run8.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a0324093a892a8)) = box17503_1_gram924_run16 := by decide +kernel

private theorem box17503_1_gram924_run : box17503_1_gram923_left.bind (run row17503Orientation.signs 24 0xa210a28521a4429382a0324093a892a8a2984298a285a941923182a042a0213032a8a285918382a093a8a285a38182a0) = box17503_1_gram924_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa210a28521a4429382a0324093a892a8a2984298a285a941923182a042a0213032a8a285918382a093a8a285a38182a0 box17503_1_gram924_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa210a28521a4429382a0324093a892a8a2984298a285a941923182a042a02130 box17503_1_gram924_run8_eq (box17503_1_gram924_run16_eq))

def box17503_1_gram924 : Tree 11 := .close 24 0xa210a28521a4429382a0324093a892a8a2984298a285a941923182a042a0213032a8a285918382a093a8a285a38182a0
private theorem box17503_1_gram924_checked : box17503_1_gram924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram923_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram924_run (by decide +kernel)

private def box17503_1_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram923_right.bind (run row17503Orientation.signs 8 0x90766073639292313240213097a893a890a870a840a84398429832859184a08487a1a0814251a9419231803184a054a082a0a38093a853a851a850a840a881a49184a08487a384a140a1a981a381a081a380))).map Grid.toRows)
private def box17503_1_gram925_run0 : Option (Grid 11) := box17503_1_gram925_run0Rows.map Grid.ofRows
private theorem box17503_1_gram925_run0_eq : (box17503_1_gram923_right.bind (run row17503Orientation.signs 8 0x90766073639292313240213097a893a890a870a840a84398429832859184a08487a1a0814251a9419231803184a054a082a0a38093a853a851a850a840a881a49184a08487a384a140a1a981a381a081a380)) = box17503_1_gram925_run0 := by decide +kernel

private def box17503_1_gram925_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram925_run0.bind (run row17503Orientation.signs 8 0x90766073639292313240213097a893a890a870a840a84398429832859184a08487a1a0814251a9419231803184a054a082a0a38093a853a851a850a840a881a49184))).map Grid.toRows)
private def box17503_1_gram925_run8 : Option (Grid 11) := box17503_1_gram925_run8Rows.map Grid.ofRows
private theorem box17503_1_gram925_run8_eq : (box17503_1_gram925_run0.bind (run row17503Orientation.signs 8 0x90766073639292313240213097a893a890a870a840a84398429832859184a08487a1a0814251a9419231803184a054a082a0a38093a853a851a850a840a881a49184)) = box17503_1_gram925_run8 := by decide +kernel

private def box17503_1_gram925_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram925_run8.bind (run row17503Orientation.signs 8 0x90766073639292313240213097a893a890a870a840a84398429832859184a08487a1a0814251a9419231803184a054a082a0))).map Grid.toRows)
private def box17503_1_gram925_run16 : Option (Grid 11) := box17503_1_gram925_run16Rows.map Grid.ofRows
private theorem box17503_1_gram925_run16_eq : (box17503_1_gram925_run8.bind (run row17503Orientation.signs 8 0x90766073639292313240213097a893a890a870a840a84398429832859184a08487a1a0814251a9419231803184a054a082a0)) = box17503_1_gram925_run16 := by decide +kernel

private def box17503_1_gram925_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram925_run16.bind (run row17503Orientation.signs 8 0x90766073639292313240213097a893a890a870a840a84398429832859184a08487a1))).map Grid.toRows)
private def box17503_1_gram925_run24 : Option (Grid 11) := box17503_1_gram925_run24Rows.map Grid.ofRows
private theorem box17503_1_gram925_run24_eq : (box17503_1_gram925_run16.bind (run row17503Orientation.signs 8 0x90766073639292313240213097a893a890a870a840a84398429832859184a08487a1)) = box17503_1_gram925_run24 := by decide +kernel

private def box17503_1_gram925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram925_run24.bind (run row17503Orientation.signs 8 0x90766073639292313240213097a893a890a8))).map Grid.toRows)
private def box17503_1_gram925_run32 : Option (Grid 11) := box17503_1_gram925_run32Rows.map Grid.ofRows
private theorem box17503_1_gram925_run32_eq : (box17503_1_gram925_run24.bind (run row17503Orientation.signs 8 0x90766073639292313240213097a893a890a8)) = box17503_1_gram925_run32 := by decide +kernel

private def box17503_1_gram925_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram925_run32.bind (run row17503Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17503_1_gram925_run40 : Option (Grid 11) := box17503_1_gram925_run40Rows.map Grid.ofRows
private theorem box17503_1_gram925_run40_eq : (box17503_1_gram925_run32.bind (run row17503Orientation.signs 1 0x9076)) = box17503_1_gram925_run40 := by decide +kernel

private theorem box17503_1_gram925_run : box17503_1_gram923_right.bind (run row17503Orientation.signs 41 0x90766073639292313240213097a893a890a870a840a84398429832859184a08487a1a0814251a9419231803184a054a082a0a38093a853a851a850a840a881a49184a08487a384a140a1a981a381a081a380) = box17503_1_gram925_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x90766073639292313240213097a893a890a870a840a84398429832859184a08487a1a0814251a9419231803184a054a082a0a38093a853a851a850a840a881a49184a08487a384a140a1a981a381a081a380 box17503_1_gram925_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x90766073639292313240213097a893a890a870a840a84398429832859184a08487a1a0814251a9419231803184a054a082a0a38093a853a851a850a840a881a49184 box17503_1_gram925_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x90766073639292313240213097a893a890a870a840a84398429832859184a08487a1a0814251a9419231803184a054a082a0 box17503_1_gram925_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x90766073639292313240213097a893a890a870a840a84398429832859184a08487a1 box17503_1_gram925_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x90766073639292313240213097a893a890a8 box17503_1_gram925_run32_eq (box17503_1_gram925_run40_eq)))))

def box17503_1_gram925 : Tree 11 := .close 41 0x90766073639292313240213097a893a890a870a840a84398429832859184a08487a1a0814251a9419231803184a054a082a0a38093a853a851a850a840a881a49184a08487a384a140a1a981a381a081a380
private theorem box17503_1_gram925_checked : box17503_1_gram925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram923_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram925_run (by decide +kernel)

def box17503_1_gram923 : Tree 11 := .split 11 0xa251a941903151a851a49184918384a154a140a1a081 8 10 (-692250876852) box17503_1_gram924 box17503_1_gram925
private theorem box17503_1_gram923_checked : box17503_1_gram923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram922_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram923_run box17503_1_gram923_left_eq box17503_1_gram923_right_eq box17503_1_gram924_checked box17503_1_gram925_checked

private def box17503_1_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram922_right.bind (run row17503Orientation.signs 8 0x51a454a182a0a251a9419031a38051a8439851a49184918384a154a140a1a041))).map Grid.toRows)
private def box17503_1_gram926_run0 : Option (Grid 11) := box17503_1_gram926_run0Rows.map Grid.ofRows
private theorem box17503_1_gram926_run0_eq : (box17503_1_gram922_right.bind (run row17503Orientation.signs 8 0x51a454a182a0a251a9419031a38051a8439851a49184918384a154a140a1a041)) = box17503_1_gram926_run0 := by decide +kernel

private def box17503_1_gram926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram926_run0.bind (run row17503Orientation.signs 8 0x51a454a182a0a251a9419031a38051a8))).map Grid.toRows)
private def box17503_1_gram926_run8 : Option (Grid 11) := box17503_1_gram926_run8Rows.map Grid.ofRows
private theorem box17503_1_gram926_run8_eq : (box17503_1_gram926_run0.bind (run row17503Orientation.signs 8 0x51a454a182a0a251a9419031a38051a8)) = box17503_1_gram926_run8 := by decide +kernel

private theorem box17503_1_gram926_run : box17503_1_gram922_right.bind (run row17503Orientation.signs 16 0x51a454a182a0a251a9419031a38051a8439851a49184918384a154a140a1a041) = box17503_1_gram926_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x51a454a182a0a251a9419031a38051a8439851a49184918384a154a140a1a041 box17503_1_gram926_run0_eq (box17503_1_gram926_run8_eq)

private def box17503_1_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram926_run8 0 0 8 10 (-692250876852) false).map Grid.toRows)
private def box17503_1_gram926_left : Option (Grid 11) := box17503_1_gram926_leftRows.map Grid.ofRows
private theorem box17503_1_gram926_left_eq : splitChild? row17503Orientation.signs box17503_1_gram926_run8 0 0 8 10 (-692250876852) false = box17503_1_gram926_left := by decide +kernel

private def box17503_1_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram926_run8 0 0 8 10 (-692250876852) true).map Grid.toRows)
private def box17503_1_gram926_right : Option (Grid 11) := box17503_1_gram926_rightRows.map Grid.ofRows
private theorem box17503_1_gram926_right_eq : splitChild? row17503Orientation.signs box17503_1_gram926_run8 0 0 8 10 (-692250876852) true = box17503_1_gram926_right := by decide +kernel

private def box17503_1_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram926_left.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a042a0324093a892a84298a285a94182a0a28592859183954354a1425182a093a853a851a8a285a381))).map Grid.toRows)
private def box17503_1_gram927_run0 : Option (Grid 11) := box17503_1_gram927_run0Rows.map Grid.ofRows
private theorem box17503_1_gram927_run0_eq : (box17503_1_gram926_left.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a042a0324093a892a84298a285a94182a0a28592859183954354a1425182a093a853a851a8a285a381)) = box17503_1_gram927_run0 := by decide +kernel

private def box17503_1_gram927_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram927_run0.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a042a0324093a892a84298a285a94182a0a285928591839543))).map Grid.toRows)
private def box17503_1_gram927_run8 : Option (Grid 11) := box17503_1_gram927_run8Rows.map Grid.ofRows
private theorem box17503_1_gram927_run8_eq : (box17503_1_gram927_run0.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a042a0324093a892a84298a285a94182a0a285928591839543)) = box17503_1_gram927_run8 := by decide +kernel

private def box17503_1_gram927_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram927_run8.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a042a0324093a892a8))).map Grid.toRows)
private def box17503_1_gram927_run16 : Option (Grid 11) := box17503_1_gram927_run16Rows.map Grid.ofRows
private theorem box17503_1_gram927_run16_eq : (box17503_1_gram927_run8.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a042a0324093a892a8)) = box17503_1_gram927_run16 := by decide +kernel

private def box17503_1_gram927_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram927_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_1_gram927_run24 : Option (Grid 11) := box17503_1_gram927_run24Rows.map Grid.ofRows
private theorem box17503_1_gram927_run24_eq : (box17503_1_gram927_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_1_gram927_run24 := by decide +kernel

private theorem box17503_1_gram927_run : box17503_1_gram926_left.bind (run row17503Orientation.signs 25 0xa210a28521a4429382a042a0324093a892a84298a285a94182a0a28592859183954354a1425182a093a853a851a8a285a381) = box17503_1_gram927_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa210a28521a4429382a042a0324093a892a84298a285a94182a0a28592859183954354a1425182a093a853a851a8a285a381 box17503_1_gram927_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa210a28521a4429382a042a0324093a892a84298a285a94182a0a285928591839543 box17503_1_gram927_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa210a28521a4429382a042a0324093a892a8 box17503_1_gram927_run16_eq (box17503_1_gram927_run24_eq)))

def box17503_1_gram927 : Tree 11 := .close 25 0xa210a28521a4429382a042a0324093a892a84298a285a94182a0a28592859183954354a1425182a093a853a851a8a285a381
private theorem box17503_1_gram927_checked : box17503_1_gram927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram926_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram927_run (by decide +kernel)

private def box17503_1_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram926_right.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a9413240213093a84298328591834251a941923182a0a251403193a853a851a84398918484a1a381a081))).map Grid.toRows)
private def box17503_1_gram928_run0 : Option (Grid 11) := box17503_1_gram928_run0Rows.map Grid.ofRows
private theorem box17503_1_gram928_run0_eq : (box17503_1_gram926_right.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a9413240213093a84298328591834251a941923182a0a251403193a853a851a84398918484a1a381a081)) = box17503_1_gram928_run0 := by decide +kernel

private def box17503_1_gram928_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram928_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a9413240213093a84298328591834251a941923182a0a2514031))).map Grid.toRows)
private def box17503_1_gram928_run8 : Option (Grid 11) := box17503_1_gram928_run8Rows.map Grid.ofRows
private theorem box17503_1_gram928_run8_eq : (box17503_1_gram928_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a9413240213093a84298328591834251a941923182a0a2514031)) = box17503_1_gram928_run8 := by decide +kernel

private def box17503_1_gram928_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram928_run8.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a9413240213093a84298))).map Grid.toRows)
private def box17503_1_gram928_run16 : Option (Grid 11) := box17503_1_gram928_run16Rows.map Grid.ofRows
private theorem box17503_1_gram928_run16_eq : (box17503_1_gram928_run8.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a9413240213093a84298)) = box17503_1_gram928_run16 := by decide +kernel

private def box17503_1_gram928_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram928_run16.bind (run row17503Orientation.signs 4 0x9062603292312130))).map Grid.toRows)
private def box17503_1_gram928_run24 : Option (Grid 11) := box17503_1_gram928_run24Rows.map Grid.ofRows
private theorem box17503_1_gram928_run24_eq : (box17503_1_gram928_run16.bind (run row17503Orientation.signs 4 0x9062603292312130)) = box17503_1_gram928_run24 := by decide +kernel

private theorem box17503_1_gram928_run : box17503_1_gram926_right.bind (run row17503Orientation.signs 28 0x9062603292312130321090a82193a9413240213093a84298328591834251a941923182a0a251403193a853a851a84398918484a1a381a081) = box17503_1_gram928_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9062603292312130321090a82193a9413240213093a84298328591834251a941923182a0a251403193a853a851a84398918484a1a381a081 box17503_1_gram928_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9062603292312130321090a82193a9413240213093a84298328591834251a941923182a0a2514031 box17503_1_gram928_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9062603292312130321090a82193a9413240213093a84298 box17503_1_gram928_run16_eq (box17503_1_gram928_run24_eq)))

def box17503_1_gram928 : Tree 11 := .close 28 0x9062603292312130321090a82193a9413240213093a84298328591834251a941923182a0a251403193a853a851a84398918484a1a381a081
private theorem box17503_1_gram928_checked : box17503_1_gram928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram926_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram928_run (by decide +kernel)

def box17503_1_gram926 : Tree 11 := .split 16 0x51a454a182a0a251a9419031a38051a8439851a49184918384a154a140a1a041 8 10 (-692250876852) box17503_1_gram927 box17503_1_gram928
private theorem box17503_1_gram926_checked : box17503_1_gram926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram922_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram926_run box17503_1_gram926_left_eq box17503_1_gram926_right_eq box17503_1_gram927_checked box17503_1_gram928_checked

def box17503_1_gram922 : Tree 11 := .split 4 0x93814381a0818031 1 10 (156200421425244) box17503_1_gram923 box17503_1_gram926
private theorem box17503_1_gram922_checked : box17503_1_gram922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram921_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram922_run box17503_1_gram922_left_eq box17503_1_gram922_right_eq box17503_1_gram923_checked box17503_1_gram926_checked

private def box17503_1_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram921_right.bind (run row17503Orientation.signs 3 0x903193819183))).map Grid.toRows)
private def box17503_1_gram929_run0 : Option (Grid 11) := box17503_1_gram929_run0Rows.map Grid.ofRows
private theorem box17503_1_gram929_run0_eq : (box17503_1_gram921_right.bind (run row17503Orientation.signs 3 0x903193819183)) = box17503_1_gram929_run0 := by decide +kernel

private theorem box17503_1_gram929_run : box17503_1_gram921_right.bind (run row17503Orientation.signs 3 0x903193819183) = box17503_1_gram929_run0 :=
  box17503_1_gram929_run0_eq

private def box17503_1_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram929_run0 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram929_left : Option (Grid 11) := box17503_1_gram929_leftRows.map Grid.ofRows
private theorem box17503_1_gram929_left_eq : splitChild? row17503Orientation.signs box17503_1_gram929_run0 0 0 1 10 (156200421425244) false = box17503_1_gram929_left := by decide +kernel

private def box17503_1_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram929_run0 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram929_right : Option (Grid 11) := box17503_1_gram929_rightRows.map Grid.ofRows
private theorem box17503_1_gram929_right_eq : splitChild? row17503Orientation.signs box17503_1_gram929_run0 0 0 1 10 (156200421425244) true = box17503_1_gram929_right := by decide +kernel

private def box17503_1_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram929_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a941918393a891a8a941918393a8a94151a49184918384a154a1a371))).map Grid.toRows)
private def box17503_1_gram930_run0 : Option (Grid 11) := box17503_1_gram930_run0Rows.map Grid.ofRows
private theorem box17503_1_gram930_run0_eq : (box17503_1_gram929_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a941918393a891a8a941918393a8a94151a49184918384a154a1a371)) = box17503_1_gram930_run0 := by decide +kernel

private def box17503_1_gram930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram930_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a941918393a891a8a9419183))).map Grid.toRows)
private def box17503_1_gram930_run8 : Option (Grid 11) := box17503_1_gram930_run8Rows.map Grid.ofRows
private theorem box17503_1_gram930_run8_eq : (box17503_1_gram930_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a941918393a891a8a9419183)) = box17503_1_gram930_run8 := by decide +kernel

private def box17503_1_gram930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram930_run8.bind (run row17503Orientation.signs 4 0x93a891a89183a941))).map Grid.toRows)
private def box17503_1_gram930_run16 : Option (Grid 11) := box17503_1_gram930_run16Rows.map Grid.ofRows
private theorem box17503_1_gram930_run16_eq : (box17503_1_gram930_run8.bind (run row17503Orientation.signs 4 0x93a891a89183a941)) = box17503_1_gram930_run16 := by decide +kernel

private theorem box17503_1_gram930_run : box17503_1_gram929_left.bind (run row17503Orientation.signs 20 0x93a891a89183a94193a891a8a941918393a891a8a941918393a8a94151a49184918384a154a1a371) = box17503_1_gram930_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a891a89183a94193a891a8a941918393a891a8a941918393a8a94151a49184918384a154a1a371 box17503_1_gram930_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a891a89183a94193a891a8a941918393a891a8a9419183 box17503_1_gram930_run8_eq (box17503_1_gram930_run16_eq))

private def box17503_1_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram930_run16 0 0 8 10 (-692250876852) false).map Grid.toRows)
private def box17503_1_gram930_left : Option (Grid 11) := box17503_1_gram930_leftRows.map Grid.ofRows
private theorem box17503_1_gram930_left_eq : splitChild? row17503Orientation.signs box17503_1_gram930_run16 0 0 8 10 (-692250876852) false = box17503_1_gram930_left := by decide +kernel

private def box17503_1_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram930_run16 0 0 8 10 (-692250876852) true).map Grid.toRows)
private def box17503_1_gram930_right : Option (Grid 11) := box17503_1_gram930_rightRows.map Grid.ofRows
private theorem box17503_1_gram930_right_eq : splitChild? row17503Orientation.signs box17503_1_gram930_run16 0 0 8 10 (-692250876852) true = box17503_1_gram930_right := by decide +kernel

private def box17503_1_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram930_left.bind (run row17503Orientation.signs 8 0x93a892a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8918393a882a5a391a251a94191a8928551a454a1a9419541503191a882a551a4918354a1a251a94193a853a891a851a8a381a941))).map Grid.toRows)
private def box17503_1_gram931_run0 : Option (Grid 11) := box17503_1_gram931_run0Rows.map Grid.ofRows
private theorem box17503_1_gram931_run0_eq : (box17503_1_gram930_left.bind (run row17503Orientation.signs 8 0x93a892a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8918393a882a5a391a251a94191a8928551a454a1a9419541503191a882a551a4918354a1a251a94193a853a891a851a8a381a941)) = box17503_1_gram931_run0 := by decide +kernel

private def box17503_1_gram931_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram931_run0.bind (run row17503Orientation.signs 8 0x93a892a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8918393a882a5a391a251a94191a8928551a454a1a9419541503191a882a551a4918354a1))).map Grid.toRows)
private def box17503_1_gram931_run8 : Option (Grid 11) := box17503_1_gram931_run8Rows.map Grid.ofRows
private theorem box17503_1_gram931_run8_eq : (box17503_1_gram931_run0.bind (run row17503Orientation.signs 8 0x93a892a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8918393a882a5a391a251a94191a8928551a454a1a9419541503191a882a551a4918354a1)) = box17503_1_gram931_run8 := by decide +kernel

private def box17503_1_gram931_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram931_run8.bind (run row17503Orientation.signs 8 0x93a892a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8918393a882a5a391a251a94191a8928551a454a1))).map Grid.toRows)
private def box17503_1_gram931_run16 : Option (Grid 11) := box17503_1_gram931_run16Rows.map Grid.ofRows
private theorem box17503_1_gram931_run16_eq : (box17503_1_gram931_run8.bind (run row17503Orientation.signs 8 0x93a892a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8918393a882a5a391a251a94191a8928551a454a1)) = box17503_1_gram931_run16 := by decide +kernel

private def box17503_1_gram931_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram931_run16.bind (run row17503Orientation.signs 8 0x93a892a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8918393a8))).map Grid.toRows)
private def box17503_1_gram931_run24 : Option (Grid 11) := box17503_1_gram931_run24Rows.map Grid.ofRows
private theorem box17503_1_gram931_run24_eq : (box17503_1_gram931_run16.bind (run row17503Orientation.signs 8 0x93a892a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8918393a8)) = box17503_1_gram931_run24 := by decide +kernel

private def box17503_1_gram931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram931_run24.bind (run row17503Orientation.signs 8 0x93a892a891a89183a391a94193a891a89183a391))).map Grid.toRows)
private def box17503_1_gram931_run32 : Option (Grid 11) := box17503_1_gram931_run32Rows.map Grid.ofRows
private theorem box17503_1_gram931_run32_eq : (box17503_1_gram931_run24.bind (run row17503Orientation.signs 8 0x93a892a891a89183a391a94193a891a89183a391)) = box17503_1_gram931_run32 := by decide +kernel

private def box17503_1_gram931_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram931_run32.bind (run row17503Orientation.signs 2 0x93a892a8))).map Grid.toRows)
private def box17503_1_gram931_run40 : Option (Grid 11) := box17503_1_gram931_run40Rows.map Grid.ofRows
private theorem box17503_1_gram931_run40_eq : (box17503_1_gram931_run32.bind (run row17503Orientation.signs 2 0x93a892a8)) = box17503_1_gram931_run40 := by decide +kernel

private theorem box17503_1_gram931_run : box17503_1_gram930_left.bind (run row17503Orientation.signs 42 0x93a892a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8918393a882a5a391a251a94191a8928551a454a1a9419541503191a882a551a4918354a1a251a94193a853a891a851a8a381a941) = box17503_1_gram931_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x93a892a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8918393a882a5a391a251a94191a8928551a454a1a9419541503191a882a551a4918354a1a251a94193a853a891a851a8a381a941 box17503_1_gram931_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x93a892a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8918393a882a5a391a251a94191a8928551a454a1a9419541503191a882a551a4918354a1 box17503_1_gram931_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x93a892a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8918393a882a5a391a251a94191a8928551a454a1 box17503_1_gram931_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x93a892a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8918393a8 box17503_1_gram931_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x93a892a891a89183a391a94193a891a89183a391 box17503_1_gram931_run32_eq (box17503_1_gram931_run40_eq)))))

private def box17503_1_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram931_run40 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram931_left : Option (Grid 11) := box17503_1_gram931_leftRows.map Grid.ofRows
private theorem box17503_1_gram931_left_eq : splitChild? row17503Orientation.signs box17503_1_gram931_run40 0 0 1 8 (182548527105476) false = box17503_1_gram931_left := by decide +kernel

private def box17503_1_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram931_run40 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram931_right : Option (Grid 11) := box17503_1_gram931_rightRows.map Grid.ofRows
private theorem box17503_1_gram931_right_eq : splitChild? row17503Orientation.signs box17503_1_gram931_run40 0 0 1 8 (182548527105476) true = box17503_1_gram931_right := by decide +kernel

private def box17503_1_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram931_left.bind (run row17503Orientation.signs 8 0x321032a921a992a891a821a8a29882a5a2859285a983918395a1a391a981a94182a0a29093a892a891a890a8a2939052a381a0815081a94195418031))).map Grid.toRows)
private def box17503_1_gram932_run0 : Option (Grid 11) := box17503_1_gram932_run0Rows.map Grid.ofRows
private theorem box17503_1_gram932_run0_eq : (box17503_1_gram931_left.bind (run row17503Orientation.signs 8 0x321032a921a992a891a821a8a29882a5a2859285a983918395a1a391a981a94182a0a29093a892a891a890a8a2939052a381a0815081a94195418031)) = box17503_1_gram932_run0 := by decide +kernel

private def box17503_1_gram932_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram932_run0.bind (run row17503Orientation.signs 8 0x321032a921a992a891a821a8a29882a5a2859285a983918395a1a391a981a94182a0a29093a892a891a890a8))).map Grid.toRows)
private def box17503_1_gram932_run8 : Option (Grid 11) := box17503_1_gram932_run8Rows.map Grid.ofRows
private theorem box17503_1_gram932_run8_eq : (box17503_1_gram932_run0.bind (run row17503Orientation.signs 8 0x321032a921a992a891a821a8a29882a5a2859285a983918395a1a391a981a94182a0a29093a892a891a890a8)) = box17503_1_gram932_run8 := by decide +kernel

private def box17503_1_gram932_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram932_run8.bind (run row17503Orientation.signs 8 0x321032a921a992a891a821a8a29882a5a2859285a983918395a1a391))).map Grid.toRows)
private def box17503_1_gram932_run16 : Option (Grid 11) := box17503_1_gram932_run16Rows.map Grid.ofRows
private theorem box17503_1_gram932_run16_eq : (box17503_1_gram932_run8.bind (run row17503Orientation.signs 8 0x321032a921a992a891a821a8a29882a5a2859285a983918395a1a391)) = box17503_1_gram932_run16 := by decide +kernel

private def box17503_1_gram932_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram932_run16.bind (run row17503Orientation.signs 6 0x321032a921a992a891a821a8))).map Grid.toRows)
private def box17503_1_gram932_run24 : Option (Grid 11) := box17503_1_gram932_run24Rows.map Grid.ofRows
private theorem box17503_1_gram932_run24_eq : (box17503_1_gram932_run16.bind (run row17503Orientation.signs 6 0x321032a921a992a891a821a8)) = box17503_1_gram932_run24 := by decide +kernel

private theorem box17503_1_gram932_run : box17503_1_gram931_left.bind (run row17503Orientation.signs 30 0x321032a921a992a891a821a8a29882a5a2859285a983918395a1a391a981a94182a0a29093a892a891a890a8a2939052a381a0815081a94195418031) = box17503_1_gram932_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032a921a992a891a821a8a29882a5a2859285a983918395a1a391a981a94182a0a29093a892a891a890a8a2939052a381a0815081a94195418031 box17503_1_gram932_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a921a992a891a821a8a29882a5a2859285a983918395a1a391a981a94182a0a29093a892a891a890a8 box17503_1_gram932_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a992a891a821a8a29882a5a2859285a983918395a1a391 box17503_1_gram932_run16_eq (box17503_1_gram932_run24_eq)))

def box17503_1_gram932 : Tree 11 := .close 30 0x321032a921a992a891a821a8a29882a5a2859285a983918395a1a391a981a94182a0a29093a892a891a890a8a2939052a381a0815081a94195418031
private theorem box17503_1_gram932_checked : box17503_1_gram932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram931_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram932_run (by decide +kernel)

private def box17503_1_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram931_right.bind (run row17503Orientation.signs 8 0x9052954151a890a850a89183a08150818031))).map Grid.toRows)
private def box17503_1_gram933_run0 : Option (Grid 11) := box17503_1_gram933_run0Rows.map Grid.ofRows
private theorem box17503_1_gram933_run0_eq : (box17503_1_gram931_right.bind (run row17503Orientation.signs 8 0x9052954151a890a850a89183a08150818031)) = box17503_1_gram933_run0 := by decide +kernel

private def box17503_1_gram933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram933_run0.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_1_gram933_run8 : Option (Grid 11) := box17503_1_gram933_run8Rows.map Grid.ofRows
private theorem box17503_1_gram933_run8_eq : (box17503_1_gram933_run0.bind (run row17503Orientation.signs 1 0x9052)) = box17503_1_gram933_run8 := by decide +kernel

private theorem box17503_1_gram933_run : box17503_1_gram931_right.bind (run row17503Orientation.signs 9 0x9052954151a890a850a89183a08150818031) = box17503_1_gram933_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9052954151a890a850a89183a08150818031 box17503_1_gram933_run0_eq (box17503_1_gram933_run8_eq)

def box17503_1_gram933 : Tree 11 := .close 9 0x9052954151a890a850a89183a08150818031
private theorem box17503_1_gram933_checked : box17503_1_gram933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram931_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram933_run (by decide +kernel)

def box17503_1_gram931 : Tree 11 := .split 42 0x93a892a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8918393a882a5a391a251a94191a8928551a454a1a9419541503191a882a551a4918354a1a251a94193a853a891a851a8a381a941 1 8 (182548527105476) box17503_1_gram932 box17503_1_gram933
private theorem box17503_1_gram931_checked : box17503_1_gram931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram930_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram931_run box17503_1_gram931_left_eq box17503_1_gram931_right_eq box17503_1_gram932_checked box17503_1_gram933_checked

private def box17503_1_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram930_right.bind (run row17503Orientation.signs 8 0x931093a890a891a4a983a0839052a39150819251a9419541503195a893a853a891a851a4a983918354a192a1a391a251a94193a891a851a89183a941))).map Grid.toRows)
private def box17503_1_gram934_run0 : Option (Grid 11) := box17503_1_gram934_run0Rows.map Grid.ofRows
private theorem box17503_1_gram934_run0_eq : (box17503_1_gram930_right.bind (run row17503Orientation.signs 8 0x931093a890a891a4a983a0839052a39150819251a9419541503195a893a853a891a851a4a983918354a192a1a391a251a94193a891a851a89183a941)) = box17503_1_gram934_run0 := by decide +kernel

private def box17503_1_gram934_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram934_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a4a983a0839052a39150819251a9419541503195a893a853a891a851a4a983918354a192a1))).map Grid.toRows)
private def box17503_1_gram934_run8 : Option (Grid 11) := box17503_1_gram934_run8Rows.map Grid.ofRows
private theorem box17503_1_gram934_run8_eq : (box17503_1_gram934_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a4a983a0839052a39150819251a9419541503195a893a853a891a851a4a983918354a192a1)) = box17503_1_gram934_run8 := by decide +kernel

private def box17503_1_gram934_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram934_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a4a983a0839052a39150819251a9419541503195a8))).map Grid.toRows)
private def box17503_1_gram934_run16 : Option (Grid 11) := box17503_1_gram934_run16Rows.map Grid.ofRows
private theorem box17503_1_gram934_run16_eq : (box17503_1_gram934_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a4a983a0839052a39150819251a9419541503195a8)) = box17503_1_gram934_run16 := by decide +kernel

private def box17503_1_gram934_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram934_run16.bind (run row17503Orientation.signs 6 0x931093a890a891a4a983a083))).map Grid.toRows)
private def box17503_1_gram934_run24 : Option (Grid 11) := box17503_1_gram934_run24Rows.map Grid.ofRows
private theorem box17503_1_gram934_run24_eq : (box17503_1_gram934_run16.bind (run row17503Orientation.signs 6 0x931093a890a891a4a983a083)) = box17503_1_gram934_run24 := by decide +kernel

private theorem box17503_1_gram934_run : box17503_1_gram930_right.bind (run row17503Orientation.signs 30 0x931093a890a891a4a983a0839052a39150819251a9419541503195a893a853a891a851a4a983918354a192a1a391a251a94193a891a851a89183a941) = box17503_1_gram934_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x931093a890a891a4a983a0839052a39150819251a9419541503195a893a853a891a851a4a983918354a192a1a391a251a94193a891a851a89183a941 box17503_1_gram934_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x931093a890a891a4a983a0839052a39150819251a9419541503195a893a853a891a851a4a983918354a192a1 box17503_1_gram934_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x931093a890a891a4a983a0839052a39150819251a9419541503195a8 box17503_1_gram934_run16_eq (box17503_1_gram934_run24_eq)))

def box17503_1_gram934 : Tree 11 := .close 30 0x931093a890a891a4a983a0839052a39150819251a9419541503195a893a853a891a851a4a983918354a192a1a391a251a94193a891a851a89183a941
private theorem box17503_1_gram934_checked : box17503_1_gram934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram930_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram934_run (by decide +kernel)

def box17503_1_gram930 : Tree 11 := .split 20 0x93a891a89183a94193a891a8a941918393a891a8a941918393a8a94151a49184918384a154a1a371 8 10 (-692250876852) box17503_1_gram931 box17503_1_gram934
private theorem box17503_1_gram930_checked : box17503_1_gram930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram929_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram930_run box17503_1_gram930_left_eq box17503_1_gram930_right_eq box17503_1_gram931_checked box17503_1_gram934_checked

private def box17503_1_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram929_right.bind (run row17503Orientation.signs 8 0x93a891a4918354a15081a94193a851a4918354a1a94193a891a451a4918354a1a94193a851a891a451a4918384a1a371a941))).map Grid.toRows)
private def box17503_1_gram935_run0 : Option (Grid 11) := box17503_1_gram935_run0Rows.map Grid.ofRows
private theorem box17503_1_gram935_run0_eq : (box17503_1_gram929_right.bind (run row17503Orientation.signs 8 0x93a891a4918354a15081a94193a851a4918354a1a94193a891a451a4918354a1a94193a851a891a451a4918384a1a371a941)) = box17503_1_gram935_run0 := by decide +kernel

private def box17503_1_gram935_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram935_run0.bind (run row17503Orientation.signs 8 0x93a891a4918354a15081a94193a851a4918354a1a94193a891a451a4918354a1a941))).map Grid.toRows)
private def box17503_1_gram935_run8 : Option (Grid 11) := box17503_1_gram935_run8Rows.map Grid.ofRows
private theorem box17503_1_gram935_run8_eq : (box17503_1_gram935_run0.bind (run row17503Orientation.signs 8 0x93a891a4918354a15081a94193a851a4918354a1a94193a891a451a4918354a1a941)) = box17503_1_gram935_run8 := by decide +kernel

private def box17503_1_gram935_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram935_run8.bind (run row17503Orientation.signs 8 0x93a891a4918354a15081a94193a851a49183))).map Grid.toRows)
private def box17503_1_gram935_run16 : Option (Grid 11) := box17503_1_gram935_run16Rows.map Grid.ofRows
private theorem box17503_1_gram935_run16_eq : (box17503_1_gram935_run8.bind (run row17503Orientation.signs 8 0x93a891a4918354a15081a94193a851a49183)) = box17503_1_gram935_run16 := by decide +kernel

private def box17503_1_gram935_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram935_run16.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_1_gram935_run24 : Option (Grid 11) := box17503_1_gram935_run24Rows.map Grid.ofRows
private theorem box17503_1_gram935_run24_eq : (box17503_1_gram935_run16.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_1_gram935_run24 := by decide +kernel

private theorem box17503_1_gram935_run : box17503_1_gram929_right.bind (run row17503Orientation.signs 25 0x93a891a4918354a15081a94193a851a4918354a1a94193a891a451a4918354a1a94193a851a891a451a4918384a1a371a941) = box17503_1_gram935_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x93a891a4918354a15081a94193a851a4918354a1a94193a891a451a4918354a1a94193a851a891a451a4918384a1a371a941 box17503_1_gram935_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x93a891a4918354a15081a94193a851a4918354a1a94193a891a451a4918354a1a941 box17503_1_gram935_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x93a891a4918354a15081a94193a851a49183 box17503_1_gram935_run16_eq (box17503_1_gram935_run24_eq)))

private def box17503_1_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram935_run24 0 0 8 10 (-692250876852) false).map Grid.toRows)
private def box17503_1_gram935_left : Option (Grid 11) := box17503_1_gram935_leftRows.map Grid.ofRows
private theorem box17503_1_gram935_left_eq : splitChild? row17503Orientation.signs box17503_1_gram935_run24 0 0 8 10 (-692250876852) false = box17503_1_gram935_left := by decide +kernel

private def box17503_1_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram935_run24 0 0 8 10 (-692250876852) true).map Grid.toRows)
private def box17503_1_gram935_right : Option (Grid 11) := box17503_1_gram935_rightRows.map Grid.ofRows
private theorem box17503_1_gram935_right_eq : splitChild? row17503Orientation.signs box17503_1_gram935_run24 0 0 8 10 (-692250876852) true = box17503_1_gram935_right := by decide +kernel

private def box17503_1_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram935_left.bind (run row17503Orientation.signs 8 0x928591a454a1a9419541503182a551a4918354a1a25193a853a851a8a941))).map Grid.toRows)
private def box17503_1_gram936_run0 : Option (Grid 11) := box17503_1_gram936_run0Rows.map Grid.ofRows
private theorem box17503_1_gram936_run0_eq : (box17503_1_gram935_left.bind (run row17503Orientation.signs 8 0x928591a454a1a9419541503182a551a4918354a1a25193a853a851a8a941)) = box17503_1_gram936_run0 := by decide +kernel

private def box17503_1_gram936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram936_run0.bind (run row17503Orientation.signs 7 0x928591a454a1a9419541503182a5))).map Grid.toRows)
private def box17503_1_gram936_run8 : Option (Grid 11) := box17503_1_gram936_run8Rows.map Grid.ofRows
private theorem box17503_1_gram936_run8_eq : (box17503_1_gram936_run0.bind (run row17503Orientation.signs 7 0x928591a454a1a9419541503182a5)) = box17503_1_gram936_run8 := by decide +kernel

private theorem box17503_1_gram936_run : box17503_1_gram935_left.bind (run row17503Orientation.signs 15 0x928591a454a1a9419541503182a551a4918354a1a25193a853a851a8a941) = box17503_1_gram936_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x928591a454a1a9419541503182a551a4918354a1a25193a853a851a8a941 box17503_1_gram936_run0_eq (box17503_1_gram936_run8_eq)

private def box17503_1_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram936_run8 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram936_left : Option (Grid 11) := box17503_1_gram936_leftRows.map Grid.ofRows
private theorem box17503_1_gram936_left_eq : splitChild? row17503Orientation.signs box17503_1_gram936_run8 0 0 1 8 (182548527105476) false = box17503_1_gram936_left := by decide +kernel

private def box17503_1_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram936_run8 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram936_right : Option (Grid 11) := box17503_1_gram936_rightRows.map Grid.ofRows
private theorem box17503_1_gram936_right_eq : splitChild? row17503Orientation.signs box17503_1_gram936_run8 0 0 1 8 (182548527105476) true = box17503_1_gram936_right := by decide +kernel

private def box17503_1_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram936_left.bind (run row17503Orientation.signs 8 0x905250a1a04192a090a850a8a0984098905284a1a081508195418031))).map Grid.toRows)
private def box17503_1_gram937_run0 : Option (Grid 11) := box17503_1_gram937_run0Rows.map Grid.ofRows
private theorem box17503_1_gram937_run0_eq : (box17503_1_gram936_left.bind (run row17503Orientation.signs 8 0x905250a1a04192a090a850a8a0984098905284a1a081508195418031)) = box17503_1_gram937_run0 := by decide +kernel

private def box17503_1_gram937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram937_run0.bind (run row17503Orientation.signs 6 0x905250a1a04192a090a850a8))).map Grid.toRows)
private def box17503_1_gram937_run8 : Option (Grid 11) := box17503_1_gram937_run8Rows.map Grid.ofRows
private theorem box17503_1_gram937_run8_eq : (box17503_1_gram937_run0.bind (run row17503Orientation.signs 6 0x905250a1a04192a090a850a8)) = box17503_1_gram937_run8 := by decide +kernel

private theorem box17503_1_gram937_run : box17503_1_gram936_left.bind (run row17503Orientation.signs 14 0x905250a1a04192a090a850a8a0984098905284a1a081508195418031) = box17503_1_gram937_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905250a1a04192a090a850a8a0984098905284a1a081508195418031 box17503_1_gram937_run0_eq (box17503_1_gram937_run8_eq)

def box17503_1_gram937 : Tree 11 := .close 14 0x905250a1a04192a090a850a8a0984098905284a1a081508195418031
private theorem box17503_1_gram937_checked : box17503_1_gram937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram936_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram937_run (by decide +kernel)

private def box17503_1_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram936_right.bind (run row17503Orientation.signs 8 0xa932a251a9413290a38091802150913093a892a891a851a890a850a8a098a9439052a3814381a081508195418031))).map Grid.toRows)
private def box17503_1_gram938_run0 : Option (Grid 11) := box17503_1_gram938_run0Rows.map Grid.ofRows
private theorem box17503_1_gram938_run0_eq : (box17503_1_gram936_right.bind (run row17503Orientation.signs 8 0xa932a251a9413290a38091802150913093a892a891a851a890a850a8a098a9439052a3814381a081508195418031)) = box17503_1_gram938_run0 := by decide +kernel

private def box17503_1_gram938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram938_run0.bind (run row17503Orientation.signs 8 0xa932a251a9413290a38091802150913093a892a891a851a890a850a8a098))).map Grid.toRows)
private def box17503_1_gram938_run8 : Option (Grid 11) := box17503_1_gram938_run8Rows.map Grid.ofRows
private theorem box17503_1_gram938_run8_eq : (box17503_1_gram938_run0.bind (run row17503Orientation.signs 8 0xa932a251a9413290a38091802150913093a892a891a851a890a850a8a098)) = box17503_1_gram938_run8 := by decide +kernel

private def box17503_1_gram938_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram938_run8.bind (run row17503Orientation.signs 7 0xa932a251a9413290a38091802150))).map Grid.toRows)
private def box17503_1_gram938_run16 : Option (Grid 11) := box17503_1_gram938_run16Rows.map Grid.ofRows
private theorem box17503_1_gram938_run16_eq : (box17503_1_gram938_run8.bind (run row17503Orientation.signs 7 0xa932a251a9413290a38091802150)) = box17503_1_gram938_run16 := by decide +kernel

private theorem box17503_1_gram938_run : box17503_1_gram936_right.bind (run row17503Orientation.signs 23 0xa932a251a9413290a38091802150913093a892a891a851a890a850a8a098a9439052a3814381a081508195418031) = box17503_1_gram938_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa932a251a9413290a38091802150913093a892a891a851a890a850a8a098a9439052a3814381a081508195418031 box17503_1_gram938_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa932a251a9413290a38091802150913093a892a891a851a890a850a8a098 box17503_1_gram938_run8_eq (box17503_1_gram938_run16_eq))

def box17503_1_gram938 : Tree 11 := .close 23 0xa932a251a9413290a38091802150913093a892a891a851a890a850a8a098a9439052a3814381a081508195418031
private theorem box17503_1_gram938_checked : box17503_1_gram938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram936_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram938_run (by decide +kernel)

def box17503_1_gram936 : Tree 11 := .split 15 0x928591a454a1a9419541503182a551a4918354a1a25193a853a851a8a941 1 8 (182548527105476) box17503_1_gram937 box17503_1_gram938
private theorem box17503_1_gram936_checked : box17503_1_gram936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram935_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram936_run box17503_1_gram936_left_eq box17503_1_gram936_right_eq box17503_1_gram937_checked box17503_1_gram938_checked

private def box17503_1_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram935_right.bind (run row17503Orientation.signs 8 0x849090a8409884a5905254a192a1a251a05140519541503195a853a891a851a89183a941))).map Grid.toRows)
private def box17503_1_gram939_run0 : Option (Grid 11) := box17503_1_gram939_run0Rows.map Grid.ofRows
private theorem box17503_1_gram939_run0_eq : (box17503_1_gram935_right.bind (run row17503Orientation.signs 8 0x849090a8409884a5905254a192a1a251a05140519541503195a853a891a851a89183a941)) = box17503_1_gram939_run0 := by decide +kernel

private def box17503_1_gram939_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram939_run0.bind (run row17503Orientation.signs 8 0x849090a8409884a5905254a192a1a251a0514051))).map Grid.toRows)
private def box17503_1_gram939_run8 : Option (Grid 11) := box17503_1_gram939_run8Rows.map Grid.ofRows
private theorem box17503_1_gram939_run8_eq : (box17503_1_gram939_run0.bind (run row17503Orientation.signs 8 0x849090a8409884a5905254a192a1a251a0514051)) = box17503_1_gram939_run8 := by decide +kernel

private def box17503_1_gram939_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram939_run8.bind (run row17503Orientation.signs 2 0x849090a8))).map Grid.toRows)
private def box17503_1_gram939_run16 : Option (Grid 11) := box17503_1_gram939_run16Rows.map Grid.ofRows
private theorem box17503_1_gram939_run16_eq : (box17503_1_gram939_run8.bind (run row17503Orientation.signs 2 0x849090a8)) = box17503_1_gram939_run16 := by decide +kernel

private theorem box17503_1_gram939_run : box17503_1_gram935_right.bind (run row17503Orientation.signs 18 0x849090a8409884a5905254a192a1a251a05140519541503195a853a891a851a89183a941) = box17503_1_gram939_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x849090a8409884a5905254a192a1a251a05140519541503195a853a891a851a89183a941 box17503_1_gram939_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x849090a8409884a5905254a192a1a251a0514051 box17503_1_gram939_run8_eq (box17503_1_gram939_run16_eq))

def box17503_1_gram939 : Tree 11 := .close 18 0x849090a8409884a5905254a192a1a251a05140519541503195a853a891a851a89183a941
private theorem box17503_1_gram939_checked : box17503_1_gram939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram935_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram939_run (by decide +kernel)

def box17503_1_gram935 : Tree 11 := .split 25 0x93a891a4918354a15081a94193a851a4918354a1a94193a891a451a4918354a1a94193a851a891a451a4918384a1a371a941 8 10 (-692250876852) box17503_1_gram936 box17503_1_gram939
private theorem box17503_1_gram935_checked : box17503_1_gram935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram929_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram935_run box17503_1_gram935_left_eq box17503_1_gram935_right_eq box17503_1_gram936_checked box17503_1_gram939_checked

def box17503_1_gram929 : Tree 11 := .split 3 0x903193819183 1 10 (156200421425244) box17503_1_gram930 box17503_1_gram935
private theorem box17503_1_gram929_checked : box17503_1_gram929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram921_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram929_run box17503_1_gram929_left_eq box17503_1_gram929_right_eq box17503_1_gram930_checked box17503_1_gram935_checked

def box17503_1_gram921 : Tree 11 := .split 5 0x84a554a151a451a8a083 1 8 (170019590148610) box17503_1_gram922 box17503_1_gram929
theorem box17503_1_gram921_checked : box17503_1_gram921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram895_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram921_run box17503_1_gram921_left_eq box17503_1_gram921_right_eq box17503_1_gram922_checked box17503_1_gram929_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
