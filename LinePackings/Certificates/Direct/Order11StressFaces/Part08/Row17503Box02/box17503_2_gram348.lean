module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_2_gram348_run : box17503_2_gram326_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram326_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram326_right

private def box17503_2_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram326_right 0 0 1 8 (45651524794667) false).map Grid.toRows)
private def box17503_2_gram348_left : Option (Grid 11) := box17503_2_gram348_leftRows.map Grid.ofRows
private theorem box17503_2_gram348_left_eq : splitChild? row17503Orientation.signs box17503_2_gram326_right 0 0 1 8 (45651524794667) false = box17503_2_gram348_left := by decide +kernel

private def box17503_2_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram326_right 0 0 1 8 (45651524794667) true).map Grid.toRows)
private def box17503_2_gram348_right : Option (Grid 11) := box17503_2_gram348_rightRows.map Grid.ofRows
private theorem box17503_2_gram348_right_eq : splitChild? row17503Orientation.signs box17503_2_gram326_right 0 0 1 8 (45651524794667) true = box17503_2_gram348_right := by decide +kernel

private def box17503_2_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram348_left.bind (run row17503Orientation.signs 4 0x4031438170818731))).map Grid.toRows)
private def box17503_2_gram349_run0 : Option (Grid 11) := box17503_2_gram349_run0Rows.map Grid.ofRows
private theorem box17503_2_gram349_run0_eq : (box17503_2_gram348_left.bind (run row17503Orientation.signs 4 0x4031438170818731)) = box17503_2_gram349_run0 := by decide +kernel

private theorem box17503_2_gram349_run : box17503_2_gram348_left.bind (run row17503Orientation.signs 4 0x4031438170818731) = box17503_2_gram349_run0 :=
  box17503_2_gram349_run0_eq

private def box17503_2_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram349_run0 0 0 1 10 (169684363381540) false).map Grid.toRows)
private def box17503_2_gram349_left : Option (Grid 11) := box17503_2_gram349_leftRows.map Grid.ofRows
private theorem box17503_2_gram349_left_eq : splitChild? row17503Orientation.signs box17503_2_gram349_run0 0 0 1 10 (169684363381540) false = box17503_2_gram349_left := by decide +kernel

private def box17503_2_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram349_run0 0 0 1 10 (169684363381540) true).map Grid.toRows)
private def box17503_2_gram349_right : Option (Grid 11) := box17503_2_gram349_rightRows.map Grid.ofRows
private theorem box17503_2_gram349_right_eq : splitChild? row17503Orientation.signs box17503_2_gram349_run0 0 0 1 10 (169684363381540) true = box17503_2_gram349_right := by decide +kernel

private def box17503_2_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram349_left.bind (run row17503Orientation.signs 4 0x4031438184a1a071))).map Grid.toRows)
private def box17503_2_gram350_run0 : Option (Grid 11) := box17503_2_gram350_run0Rows.map Grid.ofRows
private theorem box17503_2_gram350_run0_eq : (box17503_2_gram349_left.bind (run row17503Orientation.signs 4 0x4031438184a1a071)) = box17503_2_gram350_run0 := by decide +kernel

private theorem box17503_2_gram350_run : box17503_2_gram349_left.bind (run row17503Orientation.signs 4 0x4031438184a1a071) = box17503_2_gram350_run0 :=
  box17503_2_gram350_run0_eq

private def box17503_2_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram350_run0 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram350_left : Option (Grid 11) := box17503_2_gram350_leftRows.map Grid.ofRows
private theorem box17503_2_gram350_left_eq : splitChild? row17503Orientation.signs box17503_2_gram350_run0 0 0 8 10 (-118038431887948) false = box17503_2_gram350_left := by decide +kernel

private def box17503_2_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram350_run0 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram350_right : Option (Grid 11) := box17503_2_gram350_rightRows.map Grid.ofRows
private theorem box17503_2_gram350_right_eq : splitChild? row17503Orientation.signs box17503_2_gram350_run0 0 0 8 10 (-118038431887948) true = box17503_2_gram350_right := by decide +kernel

private def box17503_2_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram350_left.bind (run row17503Orientation.signs 8 0x619484314310421091a454a14031a980431051a85183904140312180431053a882a5a28591a4a34140314310))).map Grid.toRows)
private def box17503_2_gram351_run0 : Option (Grid 11) := box17503_2_gram351_run0Rows.map Grid.ofRows
private theorem box17503_2_gram351_run0_eq : (box17503_2_gram350_left.bind (run row17503Orientation.signs 8 0x619484314310421091a454a14031a980431051a85183904140312180431053a882a5a28591a4a34140314310)) = box17503_2_gram351_run0 := by decide +kernel

private def box17503_2_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram351_run0.bind (run row17503Orientation.signs 8 0x619484314310421091a454a14031a980431051a85183904140312180))).map Grid.toRows)
private def box17503_2_gram351_run8 : Option (Grid 11) := box17503_2_gram351_run8Rows.map Grid.ofRows
private theorem box17503_2_gram351_run8_eq : (box17503_2_gram351_run0.bind (run row17503Orientation.signs 8 0x619484314310421091a454a14031a980431051a85183904140312180)) = box17503_2_gram351_run8 := by decide +kernel

private def box17503_2_gram351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram351_run8.bind (run row17503Orientation.signs 6 0x619484314310421091a454a1))).map Grid.toRows)
private def box17503_2_gram351_run16 : Option (Grid 11) := box17503_2_gram351_run16Rows.map Grid.ofRows
private theorem box17503_2_gram351_run16_eq : (box17503_2_gram351_run8.bind (run row17503Orientation.signs 6 0x619484314310421091a454a1)) = box17503_2_gram351_run16 := by decide +kernel

private theorem box17503_2_gram351_run : box17503_2_gram350_left.bind (run row17503Orientation.signs 22 0x619484314310421091a454a14031a980431051a85183904140312180431053a882a5a28591a4a34140314310) = box17503_2_gram351_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x619484314310421091a454a14031a980431051a85183904140312180431053a882a5a28591a4a34140314310 box17503_2_gram351_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x619484314310421091a454a14031a980431051a85183904140312180 box17503_2_gram351_run8_eq (box17503_2_gram351_run16_eq))

private def box17503_2_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram351_run16 0 0 1 8 (20675557405722) false).map Grid.toRows)
private def box17503_2_gram351_left : Option (Grid 11) := box17503_2_gram351_leftRows.map Grid.ofRows
private theorem box17503_2_gram351_left_eq : splitChild? row17503Orientation.signs box17503_2_gram351_run16 0 0 1 8 (20675557405722) false = box17503_2_gram351_left := by decide +kernel

private def box17503_2_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram351_run16 0 0 1 8 (20675557405722) true).map Grid.toRows)
private def box17503_2_gram351_right : Option (Grid 11) := box17503_2_gram351_rightRows.map Grid.ofRows
private theorem box17503_2_gram351_right_eq : splitChild? row17503Orientation.signs box17503_2_gram351_run16 0 0 1 8 (20675557405722) true = box17503_2_gram351_right := by decide +kernel

private def box17503_2_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram351_left.bind (run row17503Orientation.signs 8 0x8420429692a484a180a164814281a08140818671873184312180))).map Grid.toRows)
private def box17503_2_gram352_run0 : Option (Grid 11) := box17503_2_gram352_run0Rows.map Grid.ofRows
private theorem box17503_2_gram352_run0_eq : (box17503_2_gram351_left.bind (run row17503Orientation.signs 8 0x8420429692a484a180a164814281a08140818671873184312180)) = box17503_2_gram352_run0 := by decide +kernel

private def box17503_2_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram352_run0.bind (run row17503Orientation.signs 5 0x8420429692a484a180a1))).map Grid.toRows)
private def box17503_2_gram352_run8 : Option (Grid 11) := box17503_2_gram352_run8Rows.map Grid.ofRows
private theorem box17503_2_gram352_run8_eq : (box17503_2_gram352_run0.bind (run row17503Orientation.signs 5 0x8420429692a484a180a1)) = box17503_2_gram352_run8 := by decide +kernel

private theorem box17503_2_gram352_run : box17503_2_gram351_left.bind (run row17503Orientation.signs 13 0x8420429692a484a180a164814281a08140818671873184312180) = box17503_2_gram352_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8420429692a484a180a164814281a08140818671873184312180 box17503_2_gram352_run0_eq (box17503_2_gram352_run8_eq)

def box17503_2_gram352 : Tree 11 := .close 13 0x8420429692a484a180a164814281a08140818671873184312180
private theorem box17503_2_gram352_checked : box17503_2_gram352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram351_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram352_run (by decide +kernel)

private def box17503_2_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram351_right.bind (run row17503Orientation.signs 8 0x108380a2a0929052a281928190819241804184a082a0958042802180a2504250a940421050a89076918450a284a19781a0819081408180312180))).map Grid.toRows)
private def box17503_2_gram353_run0 : Option (Grid 11) := box17503_2_gram353_run0Rows.map Grid.ofRows
private theorem box17503_2_gram353_run0_eq : (box17503_2_gram351_right.bind (run row17503Orientation.signs 8 0x108380a2a0929052a281928190819241804184a082a0958042802180a2504250a940421050a89076918450a284a19781a0819081408180312180)) = box17503_2_gram353_run0 := by decide +kernel

private def box17503_2_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram353_run0.bind (run row17503Orientation.signs 8 0x108380a2a0929052a281928190819241804184a082a0958042802180a2504250a940421050a890769184))).map Grid.toRows)
private def box17503_2_gram353_run8 : Option (Grid 11) := box17503_2_gram353_run8Rows.map Grid.ofRows
private theorem box17503_2_gram353_run8_eq : (box17503_2_gram353_run0.bind (run row17503Orientation.signs 8 0x108380a2a0929052a281928190819241804184a082a0958042802180a2504250a940421050a890769184)) = box17503_2_gram353_run8 := by decide +kernel

private def box17503_2_gram353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram353_run8.bind (run row17503Orientation.signs 8 0x108380a2a0929052a281928190819241804184a082a095804280))).map Grid.toRows)
private def box17503_2_gram353_run16 : Option (Grid 11) := box17503_2_gram353_run16Rows.map Grid.ofRows
private theorem box17503_2_gram353_run16_eq : (box17503_2_gram353_run8.bind (run row17503Orientation.signs 8 0x108380a2a0929052a281928190819241804184a082a095804280)) = box17503_2_gram353_run16 := by decide +kernel

private def box17503_2_gram353_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram353_run16.bind (run row17503Orientation.signs 5 0x108380a2a0929052a281))).map Grid.toRows)
private def box17503_2_gram353_run24 : Option (Grid 11) := box17503_2_gram353_run24Rows.map Grid.ofRows
private theorem box17503_2_gram353_run24_eq : (box17503_2_gram353_run16.bind (run row17503Orientation.signs 5 0x108380a2a0929052a281)) = box17503_2_gram353_run24 := by decide +kernel

private theorem box17503_2_gram353_run : box17503_2_gram351_right.bind (run row17503Orientation.signs 29 0x108380a2a0929052a281928190819241804184a082a0958042802180a2504250a940421050a89076918450a284a19781a0819081408180312180) = box17503_2_gram353_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x108380a2a0929052a281928190819241804184a082a0958042802180a2504250a940421050a89076918450a284a19781a0819081408180312180 box17503_2_gram353_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x108380a2a0929052a281928190819241804184a082a0958042802180a2504250a940421050a890769184 box17503_2_gram353_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x108380a2a0929052a281928190819241804184a082a095804280 box17503_2_gram353_run16_eq (box17503_2_gram353_run24_eq)))

def box17503_2_gram353 : Tree 11 := .close 29 0x108380a2a0929052a281928190819241804184a082a0958042802180a2504250a940421050a89076918450a284a19781a0819081408180312180
private theorem box17503_2_gram353_checked : box17503_2_gram353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram351_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram353_run (by decide +kernel)

def box17503_2_gram351 : Tree 11 := .split 22 0x619484314310421091a454a14031a980431051a85183904140312180431053a882a5a28591a4a34140314310 1 8 (20675557405722) box17503_2_gram352 box17503_2_gram353
private theorem box17503_2_gram351_checked : box17503_2_gram351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram350_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram351_run box17503_2_gram351_left_eq box17503_2_gram351_right_eq box17503_2_gram352_checked box17503_2_gram353_checked

private def box17503_2_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram350_right.bind (run row17503Orientation.signs 8 0x8041403184a043a0a310431040a1a081))).map Grid.toRows)
private def box17503_2_gram354_run0 : Option (Grid 11) := box17503_2_gram354_run0Rows.map Grid.ofRows
private theorem box17503_2_gram354_run0_eq : (box17503_2_gram350_right.bind (run row17503Orientation.signs 8 0x8041403184a043a0a310431040a1a081)) = box17503_2_gram354_run0 := by decide +kernel

private theorem box17503_2_gram354_run : box17503_2_gram350_right.bind (run row17503Orientation.signs 8 0x8041403184a043a0a310431040a1a081) = box17503_2_gram354_run0 :=
  box17503_2_gram354_run0_eq

def box17503_2_gram354 : Tree 11 := .close 8 0x8041403184a043a0a310431040a1a081
private theorem box17503_2_gram354_checked : box17503_2_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram350_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram354_run (by decide +kernel)

def box17503_2_gram350 : Tree 11 := .split 4 0x4031438184a1a071 8 10 (-118038431887948) box17503_2_gram351 box17503_2_gram354
private theorem box17503_2_gram350_checked : box17503_2_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram349_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram350_run box17503_2_gram350_left_eq box17503_2_gram350_right_eq box17503_2_gram351_checked box17503_2_gram354_checked

private def box17503_2_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram349_right.bind (run row17503Orientation.signs 8 0x904140818431431091a44081a071a04184314310))).map Grid.toRows)
private def box17503_2_gram355_run0 : Option (Grid 11) := box17503_2_gram355_run0Rows.map Grid.ofRows
private theorem box17503_2_gram355_run0_eq : (box17503_2_gram349_right.bind (run row17503Orientation.signs 8 0x904140818431431091a44081a071a04184314310)) = box17503_2_gram355_run0 := by decide +kernel

private def box17503_2_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram355_run0.bind (run row17503Orientation.signs 2 0x90414081))).map Grid.toRows)
private def box17503_2_gram355_run8 : Option (Grid 11) := box17503_2_gram355_run8Rows.map Grid.ofRows
private theorem box17503_2_gram355_run8_eq : (box17503_2_gram355_run0.bind (run row17503Orientation.signs 2 0x90414081)) = box17503_2_gram355_run8 := by decide +kernel

private theorem box17503_2_gram355_run : box17503_2_gram349_right.bind (run row17503Orientation.signs 10 0x904140818431431091a44081a071a04184314310) = box17503_2_gram355_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x904140818431431091a44081a071a04184314310 box17503_2_gram355_run0_eq (box17503_2_gram355_run8_eq)

private def box17503_2_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram355_run8 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram355_left : Option (Grid 11) := box17503_2_gram355_leftRows.map Grid.ofRows
private theorem box17503_2_gram355_left_eq : splitChild? row17503Orientation.signs box17503_2_gram355_run8 0 0 8 10 (-118038431887948) false = box17503_2_gram355_left := by decide +kernel

private def box17503_2_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram355_run8 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram355_right : Option (Grid 11) := box17503_2_gram355_rightRows.map Grid.ofRows
private theorem box17503_2_gram355_right_eq : splitChild? row17503Orientation.signs box17503_2_gram355_run8 0 0 8 10 (-118038431887948) true = box17503_2_gram355_right := by decide +kernel

private def box17503_2_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram355_left.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a9804310908140818431431040818431431053a891a440818431a9804310408184316120431032104081a341904184312180431082a5a28591a440818431a9804310))).map Grid.toRows)
private def box17503_2_gram356_run0 : Option (Grid 11) := box17503_2_gram356_run0Rows.map Grid.ofRows
private theorem box17503_2_gram356_run0_eq : (box17503_2_gram355_left.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a9804310908140818431431040818431431053a891a440818431a9804310408184316120431032104081a341904184312180431082a5a28591a440818431a9804310)) = box17503_2_gram356_run0 := by decide +kernel

private def box17503_2_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram356_run0.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a9804310908140818431431040818431431053a891a440818431a9804310408184316120431032104081a341904184312180))).map Grid.toRows)
private def box17503_2_gram356_run8 : Option (Grid 11) := box17503_2_gram356_run8Rows.map Grid.ofRows
private theorem box17503_2_gram356_run8_eq : (box17503_2_gram356_run0.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a9804310908140818431431040818431431053a891a440818431a9804310408184316120431032104081a341904184312180)) = box17503_2_gram356_run8 := by decide +kernel

private def box17503_2_gram356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram356_run8.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a9804310908140818431431040818431431053a891a440818431a980431040818431))).map Grid.toRows)
private def box17503_2_gram356_run16 : Option (Grid 11) := box17503_2_gram356_run16Rows.map Grid.ofRows
private theorem box17503_2_gram356_run16_eq : (box17503_2_gram356_run8.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a9804310908140818431431040818431431053a891a440818431a980431040818431)) = box17503_2_gram356_run16 := by decide +kernel

private def box17503_2_gram356_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram356_run16.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a98043109081408184314310408184314310))).map Grid.toRows)
private def box17503_2_gram356_run24 : Option (Grid 11) := box17503_2_gram356_run24Rows.map Grid.ofRows
private theorem box17503_2_gram356_run24_eq : (box17503_2_gram356_run16.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a98043109081408184314310408184314310)) = box17503_2_gram356_run24 := by decide +kernel

private def box17503_2_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram356_run24.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a980))).map Grid.toRows)
private def box17503_2_gram356_run32 : Option (Grid 11) := box17503_2_gram356_run32Rows.map Grid.ofRows
private theorem box17503_2_gram356_run32_eq : (box17503_2_gram356_run24.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a980)) = box17503_2_gram356_run32 := by decide +kernel

private theorem box17503_2_gram356_run : box17503_2_gram355_left.bind (run row17503Orientation.signs 40 0x619440818431431091a440818431a9804310908140818431431040818431431053a891a440818431a9804310408184316120431032104081a341904184312180431082a5a28591a440818431a9804310) = box17503_2_gram356_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x619440818431431091a440818431a9804310908140818431431040818431431053a891a440818431a9804310408184316120431032104081a341904184312180431082a5a28591a440818431a9804310 box17503_2_gram356_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x619440818431431091a440818431a9804310908140818431431040818431431053a891a440818431a9804310408184316120431032104081a341904184312180 box17503_2_gram356_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x619440818431431091a440818431a9804310908140818431431040818431431053a891a440818431a980431040818431 box17503_2_gram356_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x619440818431431091a440818431a98043109081408184314310408184314310 box17503_2_gram356_run24_eq (box17503_2_gram356_run32_eq))))

private def box17503_2_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram356_run32 0 0 1 8 (20675557405722) false).map Grid.toRows)
private def box17503_2_gram356_left : Option (Grid 11) := box17503_2_gram356_leftRows.map Grid.ofRows
private theorem box17503_2_gram356_left_eq : splitChild? row17503Orientation.signs box17503_2_gram356_run32 0 0 1 8 (20675557405722) false = box17503_2_gram356_left := by decide +kernel

private def box17503_2_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram356_run32 0 0 1 8 (20675557405722) true).map Grid.toRows)
private def box17503_2_gram356_right : Option (Grid 11) := box17503_2_gram356_rightRows.map Grid.ofRows
private theorem box17503_2_gram356_right_eq : splitChild? row17503Orientation.signs box17503_2_gram356_run32 0 0 1 8 (20675557405722) true = box17503_2_gram356_right := by decide +kernel

private def box17503_2_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram356_left.bind (run row17503Orientation.signs 6 0x8041403184a080a14381a081))).map Grid.toRows)
private def box17503_2_gram357_run0 : Option (Grid 11) := box17503_2_gram357_run0Rows.map Grid.ofRows
private theorem box17503_2_gram357_run0_eq : (box17503_2_gram356_left.bind (run row17503Orientation.signs 6 0x8041403184a080a14381a081)) = box17503_2_gram357_run0 := by decide +kernel

private theorem box17503_2_gram357_run : box17503_2_gram356_left.bind (run row17503Orientation.signs 6 0x8041403184a080a14381a081) = box17503_2_gram357_run0 :=
  box17503_2_gram357_run0_eq

def box17503_2_gram357 : Tree 11 := .close 6 0x8041403184a080a14381a081
private theorem box17503_2_gram357_checked : box17503_2_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram356_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram357_run (by decide +kernel)

private def box17503_2_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram356_right.bind (run row17503Orientation.signs 8 0x809490626052928140819241843184a082a042a0a28021806520431050a8608482a3a25384a1a381a08140818671843180314310))).map Grid.toRows)
private def box17503_2_gram358_run0 : Option (Grid 11) := box17503_2_gram358_run0Rows.map Grid.ofRows
private theorem box17503_2_gram358_run0_eq : (box17503_2_gram356_right.bind (run row17503Orientation.signs 8 0x809490626052928140819241843184a082a042a0a28021806520431050a8608482a3a25384a1a381a08140818671843180314310)) = box17503_2_gram358_run0 := by decide +kernel

private def box17503_2_gram358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram358_run0.bind (run row17503Orientation.signs 8 0x809490626052928140819241843184a082a042a0a28021806520431050a8608482a3a253))).map Grid.toRows)
private def box17503_2_gram358_run8 : Option (Grid 11) := box17503_2_gram358_run8Rows.map Grid.ofRows
private theorem box17503_2_gram358_run8_eq : (box17503_2_gram358_run0.bind (run row17503Orientation.signs 8 0x809490626052928140819241843184a082a042a0a28021806520431050a8608482a3a253)) = box17503_2_gram358_run8 := by decide +kernel

private def box17503_2_gram358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram358_run8.bind (run row17503Orientation.signs 8 0x809490626052928140819241843184a082a042a0))).map Grid.toRows)
private def box17503_2_gram358_run16 : Option (Grid 11) := box17503_2_gram358_run16Rows.map Grid.ofRows
private theorem box17503_2_gram358_run16_eq : (box17503_2_gram358_run8.bind (run row17503Orientation.signs 8 0x809490626052928140819241843184a082a042a0)) = box17503_2_gram358_run16 := by decide +kernel

private def box17503_2_gram358_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram358_run16.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_2_gram358_run24 : Option (Grid 11) := box17503_2_gram358_run24Rows.map Grid.ofRows
private theorem box17503_2_gram358_run24_eq : (box17503_2_gram358_run16.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_2_gram358_run24 := by decide +kernel

private theorem box17503_2_gram358_run : box17503_2_gram356_right.bind (run row17503Orientation.signs 26 0x809490626052928140819241843184a082a042a0a28021806520431050a8608482a3a25384a1a381a08140818671843180314310) = box17503_2_gram358_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490626052928140819241843184a082a042a0a28021806520431050a8608482a3a25384a1a381a08140818671843180314310 box17503_2_gram358_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490626052928140819241843184a082a042a0a28021806520431050a8608482a3a253 box17503_2_gram358_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490626052928140819241843184a082a042a0 box17503_2_gram358_run16_eq (box17503_2_gram358_run24_eq)))

def box17503_2_gram358 : Tree 11 := .close 26 0x809490626052928140819241843184a082a042a0a28021806520431050a8608482a3a25384a1a381a08140818671843180314310
private theorem box17503_2_gram358_checked : box17503_2_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram356_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram358_run (by decide +kernel)

def box17503_2_gram356 : Tree 11 := .split 40 0x619440818431431091a440818431a9804310908140818431431040818431431053a891a440818431a9804310408184316120431032104081a341904184312180431082a5a28591a440818431a9804310 1 8 (20675557405722) box17503_2_gram357 box17503_2_gram358
private theorem box17503_2_gram356_checked : box17503_2_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram355_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram356_run box17503_2_gram356_left_eq box17503_2_gram356_right_eq box17503_2_gram357_checked box17503_2_gram358_checked

private def box17503_2_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram355_right.bind (run row17503Orientation.signs 8 0x431040989076605297814381804184a050a880a140a1a081))).map Grid.toRows)
private def box17503_2_gram359_run0 : Option (Grid 11) := box17503_2_gram359_run0Rows.map Grid.ofRows
private theorem box17503_2_gram359_run0_eq : (box17503_2_gram355_right.bind (run row17503Orientation.signs 8 0x431040989076605297814381804184a050a880a140a1a081)) = box17503_2_gram359_run0 := by decide +kernel

private def box17503_2_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram359_run0.bind (run row17503Orientation.signs 4 0x4310409890766052))).map Grid.toRows)
private def box17503_2_gram359_run8 : Option (Grid 11) := box17503_2_gram359_run8Rows.map Grid.ofRows
private theorem box17503_2_gram359_run8_eq : (box17503_2_gram359_run0.bind (run row17503Orientation.signs 4 0x4310409890766052)) = box17503_2_gram359_run8 := by decide +kernel

private theorem box17503_2_gram359_run : box17503_2_gram355_right.bind (run row17503Orientation.signs 12 0x431040989076605297814381804184a050a880a140a1a081) = box17503_2_gram359_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x431040989076605297814381804184a050a880a140a1a081 box17503_2_gram359_run0_eq (box17503_2_gram359_run8_eq)

def box17503_2_gram359 : Tree 11 := .close 12 0x431040989076605297814381804184a050a880a140a1a081
private theorem box17503_2_gram359_checked : box17503_2_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram355_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram359_run (by decide +kernel)

def box17503_2_gram355 : Tree 11 := .split 10 0x904140818431431091a44081a071a04184314310 8 10 (-118038431887948) box17503_2_gram356 box17503_2_gram359
private theorem box17503_2_gram355_checked : box17503_2_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram349_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram355_run box17503_2_gram355_left_eq box17503_2_gram355_right_eq box17503_2_gram356_checked box17503_2_gram359_checked

def box17503_2_gram349 : Tree 11 := .split 4 0x4031438170818731 1 10 (169684363381540) box17503_2_gram350 box17503_2_gram355
private theorem box17503_2_gram349_checked : box17503_2_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram348_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram349_run box17503_2_gram349_left_eq box17503_2_gram349_right_eq box17503_2_gram350_checked box17503_2_gram355_checked

private theorem box17503_2_gram360_run : box17503_2_gram348_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram348_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram348_right

private def box17503_2_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram348_right 0 0 1 10 (169684363381540) false).map Grid.toRows)
private def box17503_2_gram360_left : Option (Grid 11) := box17503_2_gram360_leftRows.map Grid.ofRows
private theorem box17503_2_gram360_left_eq : splitChild? row17503Orientation.signs box17503_2_gram348_right 0 0 1 10 (169684363381540) false = box17503_2_gram360_left := by decide +kernel

private def box17503_2_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram348_right 0 0 1 10 (169684363381540) true).map Grid.toRows)
private def box17503_2_gram360_right : Option (Grid 11) := box17503_2_gram360_rightRows.map Grid.ofRows
private theorem box17503_2_gram360_right_eq : splitChild? row17503Orientation.signs box17503_2_gram348_right 0 0 1 10 (169684363381540) true = box17503_2_gram360_right := by decide +kernel

private theorem box17503_2_gram361_run : box17503_2_gram360_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram360_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram360_left

private def box17503_2_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram360_left 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram361_left : Option (Grid 11) := box17503_2_gram361_leftRows.map Grid.ofRows
private theorem box17503_2_gram361_left_eq : splitChild? row17503Orientation.signs box17503_2_gram360_left 0 0 8 10 (-118038431887948) false = box17503_2_gram361_left := by decide +kernel

private def box17503_2_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram360_left 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram361_right : Option (Grid 11) := box17503_2_gram361_rightRows.map Grid.ofRows
private theorem box17503_2_gram361_right_eq : splitChild? row17503Orientation.signs box17503_2_gram360_left 0 0 8 10 (-118038431887948) true = box17503_2_gram361_right := by decide +kernel

private def box17503_2_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram361_left.bind (run row17503Orientation.signs 6 0x91a4a981408182a591a484a1))).map Grid.toRows)
private def box17503_2_gram362_run0 : Option (Grid 11) := box17503_2_gram362_run0Rows.map Grid.ofRows
private theorem box17503_2_gram362_run0_eq : (box17503_2_gram361_left.bind (run row17503Orientation.signs 6 0x91a4a981408182a591a484a1)) = box17503_2_gram362_run0 := by decide +kernel

private theorem box17503_2_gram362_run : box17503_2_gram361_left.bind (run row17503Orientation.signs 6 0x91a4a981408182a591a484a1) = box17503_2_gram362_run0 :=
  box17503_2_gram362_run0_eq

private def box17503_2_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram362_run0 0 0 1 8 (70627492183612) false).map Grid.toRows)
private def box17503_2_gram362_left : Option (Grid 11) := box17503_2_gram362_leftRows.map Grid.ofRows
private theorem box17503_2_gram362_left_eq : splitChild? row17503Orientation.signs box17503_2_gram362_run0 0 0 1 8 (70627492183612) false = box17503_2_gram362_left := by decide +kernel

private def box17503_2_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram362_run0 0 0 1 8 (70627492183612) true).map Grid.toRows)
private def box17503_2_gram362_right : Option (Grid 11) := box17503_2_gram362_rightRows.map Grid.ofRows
private theorem box17503_2_gram362_right_eq : splitChild? row17503Orientation.signs box17503_2_gram362_run0 0 0 1 8 (70627492183612) true = box17503_2_gram362_right := by decide +kernel

private def box17503_2_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram362_left.bind (run row17503Orientation.signs 8 0x8064869260929281908182a0a28592a4918482546052428184a050a8a081a04142104081218084a190418031))).map Grid.toRows)
private def box17503_2_gram363_run0 : Option (Grid 11) := box17503_2_gram363_run0Rows.map Grid.ofRows
private theorem box17503_2_gram363_run0_eq : (box17503_2_gram362_left.bind (run row17503Orientation.signs 8 0x8064869260929281908182a0a28592a4918482546052428184a050a8a081a04142104081218084a190418031)) = box17503_2_gram363_run0 := by decide +kernel

private def box17503_2_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram363_run0.bind (run row17503Orientation.signs 8 0x8064869260929281908182a0a28592a4918482546052428184a050a8))).map Grid.toRows)
private def box17503_2_gram363_run8 : Option (Grid 11) := box17503_2_gram363_run8Rows.map Grid.ofRows
private theorem box17503_2_gram363_run8_eq : (box17503_2_gram363_run0.bind (run row17503Orientation.signs 8 0x8064869260929281908182a0a28592a4918482546052428184a050a8)) = box17503_2_gram363_run8 := by decide +kernel

private def box17503_2_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram363_run8.bind (run row17503Orientation.signs 6 0x8064869260929281908182a0))).map Grid.toRows)
private def box17503_2_gram363_run16 : Option (Grid 11) := box17503_2_gram363_run16Rows.map Grid.ofRows
private theorem box17503_2_gram363_run16_eq : (box17503_2_gram363_run8.bind (run row17503Orientation.signs 6 0x8064869260929281908182a0)) = box17503_2_gram363_run16 := by decide +kernel

private theorem box17503_2_gram363_run : box17503_2_gram362_left.bind (run row17503Orientation.signs 22 0x8064869260929281908182a0a28592a4918482546052428184a050a8a081a04142104081218084a190418031) = box17503_2_gram363_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8064869260929281908182a0a28592a4918482546052428184a050a8a081a04142104081218084a190418031 box17503_2_gram363_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8064869260929281908182a0a28592a4918482546052428184a050a8 box17503_2_gram363_run8_eq (box17503_2_gram363_run16_eq))

def box17503_2_gram363 : Tree 11 := .close 22 0x8064869260929281908182a0a28592a4918482546052428184a050a8a081a04142104081218084a190418031
private theorem box17503_2_gram363_checked : box17503_2_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram362_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram363_run (by decide +kernel)

private def box17503_2_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram362_right.bind (run row17503Orientation.signs 8 0x908182313210a28591a4a0828231a98021809081823132102180a28582314210321040819041218091a484a1a98140818031))).map Grid.toRows)
private def box17503_2_gram364_run0 : Option (Grid 11) := box17503_2_gram364_run0Rows.map Grid.ofRows
private theorem box17503_2_gram364_run0_eq : (box17503_2_gram362_right.bind (run row17503Orientation.signs 8 0x908182313210a28591a4a0828231a98021809081823132102180a28582314210321040819041218091a484a1a98140818031)) = box17503_2_gram364_run0 := by decide +kernel

private def box17503_2_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram364_run0.bind (run row17503Orientation.signs 8 0x908182313210a28591a4a0828231a98021809081823132102180a285823142103210))).map Grid.toRows)
private def box17503_2_gram364_run8 : Option (Grid 11) := box17503_2_gram364_run8Rows.map Grid.ofRows
private theorem box17503_2_gram364_run8_eq : (box17503_2_gram364_run0.bind (run row17503Orientation.signs 8 0x908182313210a28591a4a0828231a98021809081823132102180a285823142103210)) = box17503_2_gram364_run8 := by decide +kernel

private def box17503_2_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram364_run8.bind (run row17503Orientation.signs 8 0x908182313210a28591a4a0828231a9802180))).map Grid.toRows)
private def box17503_2_gram364_run16 : Option (Grid 11) := box17503_2_gram364_run16Rows.map Grid.ofRows
private theorem box17503_2_gram364_run16_eq : (box17503_2_gram364_run8.bind (run row17503Orientation.signs 8 0x908182313210a28591a4a0828231a9802180)) = box17503_2_gram364_run16 := by decide +kernel

private def box17503_2_gram364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram364_run16.bind (run row17503Orientation.signs 1 0x9081))).map Grid.toRows)
private def box17503_2_gram364_run24 : Option (Grid 11) := box17503_2_gram364_run24Rows.map Grid.ofRows
private theorem box17503_2_gram364_run24_eq : (box17503_2_gram364_run16.bind (run row17503Orientation.signs 1 0x9081)) = box17503_2_gram364_run24 := by decide +kernel

private theorem box17503_2_gram364_run : box17503_2_gram362_right.bind (run row17503Orientation.signs 25 0x908182313210a28591a4a0828231a98021809081823132102180a28582314210321040819041218091a484a1a98140818031) = box17503_2_gram364_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x908182313210a28591a4a0828231a98021809081823132102180a28582314210321040819041218091a484a1a98140818031 box17503_2_gram364_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x908182313210a28591a4a0828231a98021809081823132102180a285823142103210 box17503_2_gram364_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x908182313210a28591a4a0828231a9802180 box17503_2_gram364_run16_eq (box17503_2_gram364_run24_eq)))

private def box17503_2_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram364_run24 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram364_left : Option (Grid 11) := box17503_2_gram364_leftRows.map Grid.ofRows
private theorem box17503_2_gram364_left_eq : splitChild? row17503Orientation.signs box17503_2_gram364_run24 0 0 1 10 (156772880508141) false = box17503_2_gram364_left := by decide +kernel

private def box17503_2_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram364_run24 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram364_right : Option (Grid 11) := box17503_2_gram364_rightRows.map Grid.ofRows
private theorem box17503_2_gram364_right_eq : splitChild? row17503Orientation.signs box17503_2_gram364_run24 0 0 1 10 (156772880508141) true = box17503_2_gram364_right := by decide +kernel

private def box17503_2_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram364_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a98095802180a92050a8a28591a4a082906292a182a1a081a041a9802180))).map Grid.toRows)
private def box17503_2_gram365_run0 : Option (Grid 11) := box17503_2_gram365_run0Rows.map Grid.ofRows
private theorem box17503_2_gram365_run0_eq : (box17503_2_gram364_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a98095802180a92050a8a28591a4a082906292a182a1a081a041a9802180)) = box17503_2_gram365_run0 := by decide +kernel

private def box17503_2_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram365_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a98095802180a92050a8a28591a4))).map Grid.toRows)
private def box17503_2_gram365_run8 : Option (Grid 11) := box17503_2_gram365_run8Rows.map Grid.ofRows
private theorem box17503_2_gram365_run8_eq : (box17503_2_gram365_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a98095802180a92050a8a28591a4)) = box17503_2_gram365_run8 := by decide +kernel

private def box17503_2_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram365_run8.bind (run row17503Orientation.signs 4 0x90a2a092905292a1))).map Grid.toRows)
private def box17503_2_gram365_run16 : Option (Grid 11) := box17503_2_gram365_run16Rows.map Grid.ofRows
private theorem box17503_2_gram365_run16_eq : (box17503_2_gram365_run8.bind (run row17503Orientation.signs 4 0x90a2a092905292a1)) = box17503_2_gram365_run16 := by decide +kernel

private theorem box17503_2_gram365_run : box17503_2_gram364_left.bind (run row17503Orientation.signs 20 0x90a2a092905292a19081a98095802180a92050a8a28591a4a082906292a182a1a081a041a9802180) = box17503_2_gram365_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90a2a092905292a19081a98095802180a92050a8a28591a4a082906292a182a1a081a041a9802180 box17503_2_gram365_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2a092905292a19081a98095802180a92050a8a28591a4 box17503_2_gram365_run8_eq (box17503_2_gram365_run16_eq))

def box17503_2_gram365 : Tree 11 := .close 20 0x90a2a092905292a19081a98095802180a92050a8a28591a4a082906292a182a1a081a041a9802180
private theorem box17503_2_gram365_checked : box17503_2_gram365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram364_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram365_run (by decide +kernel)

private def box17503_2_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram364_right.bind (run row17503Orientation.signs 8 0x321032a921a991a49381a9419180905292a150a8a28595a3504354a242a19381438153a891a484a1a321a980))).map Grid.toRows)
private def box17503_2_gram366_run0 : Option (Grid 11) := box17503_2_gram366_run0Rows.map Grid.ofRows
private theorem box17503_2_gram366_run0_eq : (box17503_2_gram364_right.bind (run row17503Orientation.signs 8 0x321032a921a991a49381a9419180905292a150a8a28595a3504354a242a19381438153a891a484a1a321a980)) = box17503_2_gram366_run0 := by decide +kernel

private def box17503_2_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram366_run0.bind (run row17503Orientation.signs 8 0x321032a921a991a49381a9419180905292a150a8a28595a3504354a2))).map Grid.toRows)
private def box17503_2_gram366_run8 : Option (Grid 11) := box17503_2_gram366_run8Rows.map Grid.ofRows
private theorem box17503_2_gram366_run8_eq : (box17503_2_gram366_run0.bind (run row17503Orientation.signs 8 0x321032a921a991a49381a9419180905292a150a8a28595a3504354a2)) = box17503_2_gram366_run8 := by decide +kernel

private def box17503_2_gram366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram366_run8.bind (run row17503Orientation.signs 6 0x321032a921a991a49381a941))).map Grid.toRows)
private def box17503_2_gram366_run16 : Option (Grid 11) := box17503_2_gram366_run16Rows.map Grid.ofRows
private theorem box17503_2_gram366_run16_eq : (box17503_2_gram366_run8.bind (run row17503Orientation.signs 6 0x321032a921a991a49381a941)) = box17503_2_gram366_run16 := by decide +kernel

private theorem box17503_2_gram366_run : box17503_2_gram364_right.bind (run row17503Orientation.signs 22 0x321032a921a991a49381a9419180905292a150a8a28595a3504354a242a19381438153a891a484a1a321a980) = box17503_2_gram366_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a991a49381a9419180905292a150a8a28595a3504354a242a19381438153a891a484a1a321a980 box17503_2_gram366_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a991a49381a9419180905292a150a8a28595a3504354a2 box17503_2_gram366_run8_eq (box17503_2_gram366_run16_eq))

def box17503_2_gram366 : Tree 11 := .close 22 0x321032a921a991a49381a9419180905292a150a8a28595a3504354a242a19381438153a891a484a1a321a980
private theorem box17503_2_gram366_checked : box17503_2_gram366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram364_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram366_run (by decide +kernel)

def box17503_2_gram364 : Tree 11 := .split 25 0x908182313210a28591a4a0828231a98021809081823132102180a28582314210321040819041218091a484a1a98140818031 1 10 (156772880508141) box17503_2_gram365 box17503_2_gram366
private theorem box17503_2_gram364_checked : box17503_2_gram364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram362_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram364_run box17503_2_gram364_left_eq box17503_2_gram364_right_eq box17503_2_gram365_checked box17503_2_gram366_checked

def box17503_2_gram362 : Tree 11 := .split 6 0x91a4a981408182a591a484a1 1 8 (70627492183612) box17503_2_gram363 box17503_2_gram364
private theorem box17503_2_gram362_checked : box17503_2_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram361_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram362_run box17503_2_gram362_left_eq box17503_2_gram362_right_eq box17503_2_gram363_checked box17503_2_gram364_checked

private theorem box17503_2_gram367_run : box17503_2_gram361_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram361_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram361_right

private def box17503_2_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram361_right 0 0 1 8 (70627492183612) false).map Grid.toRows)
private def box17503_2_gram367_left : Option (Grid 11) := box17503_2_gram367_leftRows.map Grid.ofRows
private theorem box17503_2_gram367_left_eq : splitChild? row17503Orientation.signs box17503_2_gram361_right 0 0 1 8 (70627492183612) false = box17503_2_gram367_left := by decide +kernel

private def box17503_2_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram361_right 0 0 1 8 (70627492183612) true).map Grid.toRows)
private def box17503_2_gram367_right : Option (Grid 11) := box17503_2_gram367_rightRows.map Grid.ofRows
private theorem box17503_2_gram367_right_eq : splitChild? row17503Orientation.signs box17503_2_gram361_right 0 0 1 8 (70627492183612) true = box17503_2_gram367_right := by decide +kernel

private def box17503_2_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram367_left.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a340a285938491844381408184a082a0a25050a8a08140818031))).map Grid.toRows)
private def box17503_2_gram368_run0 : Option (Grid 11) := box17503_2_gram368_run0Rows.map Grid.ofRows
private theorem box17503_2_gram368_run0_eq : (box17503_2_gram367_left.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a340a285938491844381408184a082a0a25050a8a08140818031)) = box17503_2_gram368_run0 := by decide +kernel

private def box17503_2_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram368_run0.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a340a285938491844381))).map Grid.toRows)
private def box17503_2_gram368_run8 : Option (Grid 11) := box17503_2_gram368_run8Rows.map Grid.ofRows
private theorem box17503_2_gram368_run8_eq : (box17503_2_gram368_run0.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a340a285938491844381)) = box17503_2_gram368_run8 := by decide +kernel

private def box17503_2_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram368_run8.bind (run row17503Orientation.signs 3 0x829192819231))).map Grid.toRows)
private def box17503_2_gram368_run16 : Option (Grid 11) := box17503_2_gram368_run16Rows.map Grid.ofRows
private theorem box17503_2_gram368_run16_eq : (box17503_2_gram368_run8.bind (run row17503Orientation.signs 3 0x829192819231)) = box17503_2_gram368_run16 := by decide +kernel

private theorem box17503_2_gram368_run : box17503_2_gram367_left.bind (run row17503Orientation.signs 19 0x82919281923182a032a021a0a340a285938491844381408184a082a0a25050a8a08140818031) = box17503_2_gram368_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x82919281923182a032a021a0a340a285938491844381408184a082a0a25050a8a08140818031 box17503_2_gram368_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x82919281923182a032a021a0a340a285938491844381 box17503_2_gram368_run8_eq (box17503_2_gram368_run16_eq))

def box17503_2_gram368 : Tree 11 := .close 19 0x82919281923182a032a021a0a340a285938491844381408184a082a0a25050a8a08140818031
private theorem box17503_2_gram368_checked : box17503_2_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram367_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram368_run (by decide +kernel)

private def box17503_2_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram367_right.bind (run row17503Orientation.signs 8 0x908140819031918490626052938184a050a891a440a1a0818031))).map Grid.toRows)
private def box17503_2_gram369_run0 : Option (Grid 11) := box17503_2_gram369_run0Rows.map Grid.ofRows
private theorem box17503_2_gram369_run0_eq : (box17503_2_gram367_right.bind (run row17503Orientation.signs 8 0x908140819031918490626052938184a050a891a440a1a0818031)) = box17503_2_gram369_run0 := by decide +kernel

private def box17503_2_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram369_run0.bind (run row17503Orientation.signs 5 0x90814081903191849062))).map Grid.toRows)
private def box17503_2_gram369_run8 : Option (Grid 11) := box17503_2_gram369_run8Rows.map Grid.ofRows
private theorem box17503_2_gram369_run8_eq : (box17503_2_gram369_run0.bind (run row17503Orientation.signs 5 0x90814081903191849062)) = box17503_2_gram369_run8 := by decide +kernel

private theorem box17503_2_gram369_run : box17503_2_gram367_right.bind (run row17503Orientation.signs 13 0x908140819031918490626052938184a050a891a440a1a0818031) = box17503_2_gram369_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x908140819031918490626052938184a050a891a440a1a0818031 box17503_2_gram369_run0_eq (box17503_2_gram369_run8_eq)

private def box17503_2_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram369_run8 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram369_left : Option (Grid 11) := box17503_2_gram369_leftRows.map Grid.ofRows
private theorem box17503_2_gram369_left_eq : splitChild? row17503Orientation.signs box17503_2_gram369_run8 0 0 1 10 (156772880508141) false = box17503_2_gram369_left := by decide +kernel

private def box17503_2_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram369_run8 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram369_right : Option (Grid 11) := box17503_2_gram369_rightRows.map Grid.ofRows
private theorem box17503_2_gram369_right_eq : splitChild? row17503Orientation.signs box17503_2_gram369_run8 0 0 1 10 (156772880508141) true = box17503_2_gram369_right := by decide +kernel

private def box17503_2_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram369_left.bind (run row17503Orientation.signs 8 0x905292a195802180a9402130321021a9a28591849084408184a082a0a980a25050a8a081))).map Grid.toRows)
private def box17503_2_gram370_run0 : Option (Grid 11) := box17503_2_gram370_run0Rows.map Grid.ofRows
private theorem box17503_2_gram370_run0_eq : (box17503_2_gram369_left.bind (run row17503Orientation.signs 8 0x905292a195802180a9402130321021a9a28591849084408184a082a0a980a25050a8a081)) = box17503_2_gram370_run0 := by decide +kernel

private def box17503_2_gram370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram370_run0.bind (run row17503Orientation.signs 8 0x905292a195802180a9402130321021a9a2859184))).map Grid.toRows)
private def box17503_2_gram370_run8 : Option (Grid 11) := box17503_2_gram370_run8Rows.map Grid.ofRows
private theorem box17503_2_gram370_run8_eq : (box17503_2_gram370_run0.bind (run row17503Orientation.signs 8 0x905292a195802180a9402130321021a9a2859184)) = box17503_2_gram370_run8 := by decide +kernel

private def box17503_2_gram370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram370_run8.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_2_gram370_run16 : Option (Grid 11) := box17503_2_gram370_run16Rows.map Grid.ofRows
private theorem box17503_2_gram370_run16_eq : (box17503_2_gram370_run8.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_2_gram370_run16 := by decide +kernel

private theorem box17503_2_gram370_run : box17503_2_gram369_left.bind (run row17503Orientation.signs 18 0x905292a195802180a9402130321021a9a28591849084408184a082a0a980a25050a8a081) = box17503_2_gram370_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x905292a195802180a9402130321021a9a28591849084408184a082a0a980a25050a8a081 box17503_2_gram370_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a195802180a9402130321021a9a2859184 box17503_2_gram370_run8_eq (box17503_2_gram370_run16_eq))

def box17503_2_gram370 : Tree 11 := .close 18 0x905292a195802180a9402130321021a9a28591849084408184a082a0a980a25050a8a081
private theorem box17503_2_gram370_checked : box17503_2_gram370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram369_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram370_run (by decide +kernel)

private def box17503_2_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram369_right.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a285918484a082a0a9809580a25050a8a041))).map Grid.toRows)
private def box17503_2_gram371_run0 : Option (Grid 11) := box17503_2_gram371_run0Rows.map Grid.ofRows
private theorem box17503_2_gram371_run0_eq : (box17503_2_gram369_right.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a285918484a082a0a9809580a25050a8a041)) = box17503_2_gram371_run0 := by decide +kernel

private def box17503_2_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram371_run0.bind (run row17503Orientation.signs 6 0x90a2905292a1908121a0a285))).map Grid.toRows)
private def box17503_2_gram371_run8 : Option (Grid 11) := box17503_2_gram371_run8Rows.map Grid.ofRows
private theorem box17503_2_gram371_run8_eq : (box17503_2_gram371_run0.bind (run row17503Orientation.signs 6 0x90a2905292a1908121a0a285)) = box17503_2_gram371_run8 := by decide +kernel

private theorem box17503_2_gram371_run : box17503_2_gram369_right.bind (run row17503Orientation.signs 14 0x90a2905292a1908121a0a285918484a082a0a9809580a25050a8a041) = box17503_2_gram371_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x90a2905292a1908121a0a285918484a082a0a9809580a25050a8a041 box17503_2_gram371_run0_eq (box17503_2_gram371_run8_eq)

def box17503_2_gram371 : Tree 11 := .close 14 0x90a2905292a1908121a0a285918484a082a0a9809580a25050a8a041
private theorem box17503_2_gram371_checked : box17503_2_gram371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram369_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram371_run (by decide +kernel)

def box17503_2_gram369 : Tree 11 := .split 13 0x908140819031918490626052938184a050a891a440a1a0818031 1 10 (156772880508141) box17503_2_gram370 box17503_2_gram371
private theorem box17503_2_gram369_checked : box17503_2_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram367_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram369_run box17503_2_gram369_left_eq box17503_2_gram369_right_eq box17503_2_gram370_checked box17503_2_gram371_checked

def box17503_2_gram367 : Tree 11 := .split 0 0x0 1 8 (70627492183612) box17503_2_gram368 box17503_2_gram369
private theorem box17503_2_gram367_checked : box17503_2_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram361_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram367_run box17503_2_gram367_left_eq box17503_2_gram367_right_eq box17503_2_gram368_checked box17503_2_gram369_checked

def box17503_2_gram361 : Tree 11 := .split 0 0x0 8 10 (-118038431887948) box17503_2_gram362 box17503_2_gram367
private theorem box17503_2_gram361_checked : box17503_2_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram360_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram361_run box17503_2_gram361_left_eq box17503_2_gram361_right_eq box17503_2_gram362_checked box17503_2_gram367_checked

private def box17503_2_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram360_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_2_gram372_run0 : Option (Grid 11) := box17503_2_gram372_run0Rows.map Grid.ofRows
private theorem box17503_2_gram372_run0_eq : (box17503_2_gram360_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_2_gram372_run0 := by decide +kernel

private theorem box17503_2_gram372_run : box17503_2_gram360_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_2_gram372_run0 :=
  box17503_2_gram372_run0_eq

private def box17503_2_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram372_run0 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram372_left : Option (Grid 11) := box17503_2_gram372_leftRows.map Grid.ofRows
private theorem box17503_2_gram372_left_eq : splitChild? row17503Orientation.signs box17503_2_gram372_run0 0 0 8 10 (-118038431887948) false = box17503_2_gram372_left := by decide +kernel

private def box17503_2_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram372_run0 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram372_right : Option (Grid 11) := box17503_2_gram372_rightRows.map Grid.ofRows
private theorem box17503_2_gram372_right_eq : splitChild? row17503Orientation.signs box17503_2_gram372_run0 0 0 8 10 (-118038431887948) true = box17503_2_gram372_right := by decide +kernel

private def box17503_2_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram372_left.bind (run row17503Orientation.signs 6 0x91a4a98191a482a5a285a981))).map Grid.toRows)
private def box17503_2_gram373_run0 : Option (Grid 11) := box17503_2_gram373_run0Rows.map Grid.ofRows
private theorem box17503_2_gram373_run0_eq : (box17503_2_gram372_left.bind (run row17503Orientation.signs 6 0x91a4a98191a482a5a285a981)) = box17503_2_gram373_run0 := by decide +kernel

private theorem box17503_2_gram373_run : box17503_2_gram372_left.bind (run row17503Orientation.signs 6 0x91a4a98191a482a5a285a981) = box17503_2_gram373_run0 :=
  box17503_2_gram373_run0_eq

private def box17503_2_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram373_run0 0 0 1 8 (70627492183612) false).map Grid.toRows)
private def box17503_2_gram373_left : Option (Grid 11) := box17503_2_gram373_leftRows.map Grid.ofRows
private theorem box17503_2_gram373_left_eq : splitChild? row17503Orientation.signs box17503_2_gram373_run0 0 0 1 8 (70627492183612) false = box17503_2_gram373_left := by decide +kernel

private def box17503_2_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram373_run0 0 0 1 8 (70627492183612) true).map Grid.toRows)
private def box17503_2_gram373_right : Option (Grid 11) := box17503_2_gram373_rightRows.map Grid.ofRows
private theorem box17503_2_gram373_right_eq : splitChild? row17503Orientation.signs box17503_2_gram373_run0 0 0 1 8 (70627492183612) true = box17503_2_gram373_right := by decide +kernel

private def box17503_2_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram373_left.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321a9802180321053a8a28591a482a3a25392a19081a321a9802180321091a482a3a253a9819081a0719041a3212180321053a891a4a981a3817081408180312180))).map Grid.toRows)
private def box17503_2_gram374_run0 : Option (Grid 11) := box17503_2_gram374_run0Rows.map Grid.ofRows
private theorem box17503_2_gram374_run0_eq : (box17503_2_gram373_left.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321a9802180321053a8a28591a482a3a25392a19081a321a9802180321091a482a3a253a9819081a0719041a3212180321053a891a4a981a3817081408180312180)) = box17503_2_gram374_run0 := by decide +kernel

private def box17503_2_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram374_run0.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321a9802180321053a8a28591a482a3a25392a19081a321a9802180321091a482a3a253a9819081a0719041a32121803210))).map Grid.toRows)
private def box17503_2_gram374_run8 : Option (Grid 11) := box17503_2_gram374_run8Rows.map Grid.ofRows
private theorem box17503_2_gram374_run8_eq : (box17503_2_gram374_run0.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321a9802180321053a8a28591a482a3a25392a19081a321a9802180321091a482a3a253a9819081a0719041a32121803210)) = box17503_2_gram374_run8 := by decide +kernel

private def box17503_2_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram374_run8.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321a9802180321053a8a28591a482a3a25392a19081a321a9802180321091a482a3))).map Grid.toRows)
private def box17503_2_gram374_run16 : Option (Grid 11) := box17503_2_gram374_run16Rows.map Grid.ofRows
private theorem box17503_2_gram374_run16_eq : (box17503_2_gram374_run8.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321a9802180321053a8a28591a482a3a25392a19081a321a9802180321091a482a3)) = box17503_2_gram374_run16 := by decide +kernel

private def box17503_2_gram374_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram374_run16.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321a9802180321053a8a28591a482a3a253))).map Grid.toRows)
private def box17503_2_gram374_run24 : Option (Grid 11) := box17503_2_gram374_run24Rows.map Grid.ofRows
private theorem box17503_2_gram374_run24_eq : (box17503_2_gram374_run16.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321a9802180321053a8a28591a482a3a253)) = box17503_2_gram374_run24 := by decide +kernel

private def box17503_2_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram374_run24.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321))).map Grid.toRows)
private def box17503_2_gram374_run32 : Option (Grid 11) := box17503_2_gram374_run32Rows.map Grid.ofRows
private theorem box17503_2_gram374_run32_eq : (box17503_2_gram374_run24.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321)) = box17503_2_gram374_run32 := by decide +kernel

private def box17503_2_gram374_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram374_run32.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a4))).map Grid.toRows)
private def box17503_2_gram374_run40 : Option (Grid 11) := box17503_2_gram374_run40Rows.map Grid.ofRows
private theorem box17503_2_gram374_run40_eq : (box17503_2_gram374_run32.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a4)) = box17503_2_gram374_run40 := by decide +kernel

private def box17503_2_gram374_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram374_run40.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281))).map Grid.toRows)
private def box17503_2_gram374_run48 : Option (Grid 11) := box17503_2_gram374_run48Rows.map Grid.ofRows
private theorem box17503_2_gram374_run48_eq : (box17503_2_gram374_run40.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281)) = box17503_2_gram374_run48 := by decide +kernel

private def box17503_2_gram374_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram374_run48.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a3219180))).map Grid.toRows)
private def box17503_2_gram374_run56 : Option (Grid 11) := box17503_2_gram374_run56Rows.map Grid.ofRows
private theorem box17503_2_gram374_run56_eq : (box17503_2_gram374_run48.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a3219180)) = box17503_2_gram374_run56 := by decide +kernel

private def box17503_2_gram374_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram374_run56.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a285))).map Grid.toRows)
private def box17503_2_gram374_run64 : Option (Grid 11) := box17503_2_gram374_run64Rows.map Grid.ofRows
private theorem box17503_2_gram374_run64_eq : (box17503_2_gram374_run56.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a285)) = box17503_2_gram374_run64 := by decide +kernel

private theorem box17503_2_gram374_run : box17503_2_gram373_left.bind (run row17503Orientation.signs 72 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321a9802180321053a8a28591a482a3a25392a19081a321a9802180321091a482a3a253a9819081a0719041a3212180321053a891a4a981a3817081408180312180) = box17503_2_gram374_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321a9802180321053a8a28591a482a3a25392a19081a321a9802180321091a482a3a253a9819081a0719041a3212180321053a891a4a981a3817081408180312180 box17503_2_gram374_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321a9802180321053a8a28591a482a3a25392a19081a321a9802180321091a482a3a253a9819081a0719041a32121803210 box17503_2_gram374_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321a9802180321053a8a28591a482a3a25392a19081a321a9802180321091a482a3 box17503_2_gram374_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321a9802180321053a8a28591a482a3a253 box17503_2_gram374_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321 box17503_2_gram374_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a4 box17503_2_gram374_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281 box17503_2_gram374_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x9231932191802130321032a921a9a28591a482a3905293819281a941a3219180 box17503_2_gram374_run56_eq (box17503_2_gram374_run64_eq))))))))

def box17503_2_gram374 : Tree 11 := .close 72 0x9231932191802130321032a921a9a28591a482a3905293819281a941a321918021803210a28591a495a382a390529281a321a9802180321053a850a8a28591a495a382a350a29062938192819081a321a9802180321053a8a28591a482a3a25392a19081a321a9802180321091a482a3a253a9819081a0719041a3212180321053a891a4a981a3817081408180312180
private theorem box17503_2_gram374_checked : box17503_2_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram373_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram374_run (by decide +kernel)

private def box17503_2_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram373_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a39381a941a321918090529281218050a8a28591a495a382a35083321053a8a321a9802180a285923182313210938190819031218091a891a4a98193818031))).map Grid.toRows)
private def box17503_2_gram375_run0 : Option (Grid 11) := box17503_2_gram375_run0Rows.map Grid.ofRows
private theorem box17503_2_gram375_run0_eq : (box17503_2_gram373_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a39381a941a321918090529281218050a8a28591a495a382a35083321053a8a321a9802180a285923182313210938190819031218091a891a4a98193818031)) = box17503_2_gram375_run0 := by decide +kernel

private def box17503_2_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram375_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a39381a941a321918090529281218050a8a28591a495a382a35083321053a8a321a9802180a2859231823132109381))).map Grid.toRows)
private def box17503_2_gram375_run8 : Option (Grid 11) := box17503_2_gram375_run8Rows.map Grid.ofRows
private theorem box17503_2_gram375_run8_eq : (box17503_2_gram375_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a39381a941a321918090529281218050a8a28591a495a382a35083321053a8a321a9802180a2859231823132109381)) = box17503_2_gram375_run8 := by decide +kernel

private def box17503_2_gram375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram375_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a39381a941a321918090529281218050a8a28591a495a382a35083321053a8))).map Grid.toRows)
private def box17503_2_gram375_run16 : Option (Grid 11) := box17503_2_gram375_run16Rows.map Grid.ofRows
private theorem box17503_2_gram375_run16_eq : (box17503_2_gram375_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a39381a941a321918090529281218050a8a28591a495a382a35083321053a8)) = box17503_2_gram375_run16 := by decide +kernel

private def box17503_2_gram375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram375_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a39381a941a3219180905292812180))).map Grid.toRows)
private def box17503_2_gram375_run24 : Option (Grid 11) := box17503_2_gram375_run24Rows.map Grid.ofRows
private theorem box17503_2_gram375_run24_eq : (box17503_2_gram375_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a39381a941a3219180905292812180)) = box17503_2_gram375_run24 := by decide +kernel

private def box17503_2_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram375_run24.bind (run row17503Orientation.signs 5 0x321032a921a9a28591a4))).map Grid.toRows)
private def box17503_2_gram375_run32 : Option (Grid 11) := box17503_2_gram375_run32Rows.map Grid.ofRows
private theorem box17503_2_gram375_run32_eq : (box17503_2_gram375_run24.bind (run row17503Orientation.signs 5 0x321032a921a9a28591a4)) = box17503_2_gram375_run32 := by decide +kernel

private theorem box17503_2_gram375_run : box17503_2_gram373_right.bind (run row17503Orientation.signs 37 0x321032a921a9a28591a482a39381a941a321918090529281218050a8a28591a495a382a35083321053a8a321a9802180a285923182313210938190819031218091a891a4a98193818031) = box17503_2_gram375_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x321032a921a9a28591a482a39381a941a321918090529281218050a8a28591a495a382a35083321053a8a321a9802180a285923182313210938190819031218091a891a4a98193818031 box17503_2_gram375_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a921a9a28591a482a39381a941a321918090529281218050a8a28591a495a382a35083321053a8a321a9802180a2859231823132109381 box17503_2_gram375_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a921a9a28591a482a39381a941a321918090529281218050a8a28591a495a382a35083321053a8 box17503_2_gram375_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a9a28591a482a39381a941a3219180905292812180 box17503_2_gram375_run24_eq (box17503_2_gram375_run32_eq))))

def box17503_2_gram375 : Tree 11 := .close 37 0x321032a921a9a28591a482a39381a941a321918090529281218050a8a28591a495a382a35083321053a8a321a9802180a285923182313210938190819031218091a891a4a98193818031
private theorem box17503_2_gram375_checked : box17503_2_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram373_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram375_run (by decide +kernel)

def box17503_2_gram373 : Tree 11 := .split 6 0x91a4a98191a482a5a285a981 1 8 (70627492183612) box17503_2_gram374 box17503_2_gram375
private theorem box17503_2_gram373_checked : box17503_2_gram373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram372_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram373_run box17503_2_gram373_left_eq box17503_2_gram373_right_eq box17503_2_gram374_checked box17503_2_gram375_checked

private theorem box17503_2_gram376_run : box17503_2_gram372_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram372_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram372_right

private def box17503_2_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram372_right 0 0 1 8 (70627492183612) false).map Grid.toRows)
private def box17503_2_gram376_left : Option (Grid 11) := box17503_2_gram376_leftRows.map Grid.ofRows
private theorem box17503_2_gram376_left_eq : splitChild? row17503Orientation.signs box17503_2_gram372_right 0 0 1 8 (70627492183612) false = box17503_2_gram376_left := by decide +kernel

private def box17503_2_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram372_right 0 0 1 8 (70627492183612) true).map Grid.toRows)
private def box17503_2_gram376_right : Option (Grid 11) := box17503_2_gram376_rightRows.map Grid.ofRows
private theorem box17503_2_gram376_right_eq : splitChild? row17503Orientation.signs box17503_2_gram372_right 0 0 1 8 (70627492183612) true = box17503_2_gram376_right := by decide +kernel

private def box17503_2_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram376_left.bind (run row17503Orientation.signs 8 0x609490a290529281908140818431a98064802180642043109184954392a19381438190814081843184a054a082a042a0a98021802130431053a8a28590a491846052408184a082a032a0a980a250a31050a890a440a1a0818031))).map Grid.toRows)
private def box17503_2_gram377_run0 : Option (Grid 11) := box17503_2_gram377_run0Rows.map Grid.ofRows
private theorem box17503_2_gram377_run0_eq : (box17503_2_gram376_left.bind (run row17503Orientation.signs 8 0x609490a290529281908140818431a98064802180642043109184954392a19381438190814081843184a054a082a042a0a98021802130431053a8a28590a491846052408184a082a032a0a980a250a31050a890a440a1a0818031)) = box17503_2_gram377_run0 := by decide +kernel

private def box17503_2_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram377_run0.bind (run row17503Orientation.signs 8 0x609490a290529281908140818431a98064802180642043109184954392a19381438190814081843184a054a082a042a0a98021802130431053a8a28590a491846052408184a082a032a0))).map Grid.toRows)
private def box17503_2_gram377_run8 : Option (Grid 11) := box17503_2_gram377_run8Rows.map Grid.ofRows
private theorem box17503_2_gram377_run8_eq : (box17503_2_gram377_run0.bind (run row17503Orientation.signs 8 0x609490a290529281908140818431a98064802180642043109184954392a19381438190814081843184a054a082a042a0a98021802130431053a8a28590a491846052408184a082a032a0)) = box17503_2_gram377_run8 := by decide +kernel

private def box17503_2_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram377_run8.bind (run row17503Orientation.signs 8 0x609490a290529281908140818431a98064802180642043109184954392a19381438190814081843184a054a082a042a0a98021802130431053a8))).map Grid.toRows)
private def box17503_2_gram377_run16 : Option (Grid 11) := box17503_2_gram377_run16Rows.map Grid.ofRows
private theorem box17503_2_gram377_run16_eq : (box17503_2_gram377_run8.bind (run row17503Orientation.signs 8 0x609490a290529281908140818431a98064802180642043109184954392a19381438190814081843184a054a082a042a0a98021802130431053a8)) = box17503_2_gram377_run16 := by decide +kernel

private def box17503_2_gram377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram377_run16.bind (run row17503Orientation.signs 8 0x609490a290529281908140818431a98064802180642043109184954392a19381438190814081843184a0))).map Grid.toRows)
private def box17503_2_gram377_run24 : Option (Grid 11) := box17503_2_gram377_run24Rows.map Grid.ofRows
private theorem box17503_2_gram377_run24_eq : (box17503_2_gram377_run16.bind (run row17503Orientation.signs 8 0x609490a290529281908140818431a98064802180642043109184954392a19381438190814081843184a0)) = box17503_2_gram377_run24 := by decide +kernel

private def box17503_2_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram377_run24.bind (run row17503Orientation.signs 8 0x609490a290529281908140818431a98064802180642043109184))).map Grid.toRows)
private def box17503_2_gram377_run32 : Option (Grid 11) := box17503_2_gram377_run32Rows.map Grid.ofRows
private theorem box17503_2_gram377_run32_eq : (box17503_2_gram377_run24.bind (run row17503Orientation.signs 8 0x609490a290529281908140818431a98064802180642043109184)) = box17503_2_gram377_run32 := by decide +kernel

private def box17503_2_gram377_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram377_run32.bind (run row17503Orientation.signs 5 0x609490a2905292819081))).map Grid.toRows)
private def box17503_2_gram377_run40 : Option (Grid 11) := box17503_2_gram377_run40Rows.map Grid.ofRows
private theorem box17503_2_gram377_run40_eq : (box17503_2_gram377_run32.bind (run row17503Orientation.signs 5 0x609490a2905292819081)) = box17503_2_gram377_run40 := by decide +kernel

private theorem box17503_2_gram377_run : box17503_2_gram376_left.bind (run row17503Orientation.signs 45 0x609490a290529281908140818431a98064802180642043109184954392a19381438190814081843184a054a082a042a0a98021802130431053a8a28590a491846052408184a082a032a0a980a250a31050a890a440a1a0818031) = box17503_2_gram377_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x609490a290529281908140818431a98064802180642043109184954392a19381438190814081843184a054a082a042a0a98021802130431053a8a28590a491846052408184a082a032a0a980a250a31050a890a440a1a0818031 box17503_2_gram377_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x609490a290529281908140818431a98064802180642043109184954392a19381438190814081843184a054a082a042a0a98021802130431053a8a28590a491846052408184a082a032a0 box17503_2_gram377_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x609490a290529281908140818431a98064802180642043109184954392a19381438190814081843184a054a082a042a0a98021802130431053a8 box17503_2_gram377_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x609490a290529281908140818431a98064802180642043109184954392a19381438190814081843184a0 box17503_2_gram377_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x609490a290529281908140818431a98064802180642043109184 box17503_2_gram377_run32_eq (box17503_2_gram377_run40_eq)))))

def box17503_2_gram377 : Tree 11 := .close 45 0x609490a290529281908140818431a98064802180642043109184954392a19381438190814081843184a054a082a042a0a98021802130431053a8a28590a491846052408184a082a032a0a980a250a31050a890a440a1a0818031
private theorem box17503_2_gram377_checked : box17503_2_gram377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram376_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram377_run (by decide +kernel)

private def box17503_2_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram376_right.bind (run row17503Orientation.signs 4 0x91a4a98191a48031))).map Grid.toRows)
private def box17503_2_gram378_run0 : Option (Grid 11) := box17503_2_gram378_run0Rows.map Grid.ofRows
private theorem box17503_2_gram378_run0_eq : (box17503_2_gram376_right.bind (run row17503Orientation.signs 4 0x91a4a98191a48031)) = box17503_2_gram378_run0 := by decide +kernel

private theorem box17503_2_gram378_run : box17503_2_gram376_right.bind (run row17503Orientation.signs 4 0x91a4a98191a48031) = box17503_2_gram378_run0 :=
  box17503_2_gram378_run0_eq

private def box17503_2_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram378_run0 0 0 1 10 (182595846254938) false).map Grid.toRows)
private def box17503_2_gram378_left : Option (Grid 11) := box17503_2_gram378_leftRows.map Grid.ofRows
private theorem box17503_2_gram378_left_eq : splitChild? row17503Orientation.signs box17503_2_gram378_run0 0 0 1 10 (182595846254938) false = box17503_2_gram378_left := by decide +kernel

private def box17503_2_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram378_run0 0 0 1 10 (182595846254938) true).map Grid.toRows)
private def box17503_2_gram378_right : Option (Grid 11) := box17503_2_gram378_rightRows.map Grid.ofRows
private theorem box17503_2_gram378_right_eq : splitChild? row17503Orientation.signs box17503_2_gram378_run0 0 0 1 10 (182595846254938) true = box17503_2_gram378_right := by decide +kernel

private def box17503_2_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram378_left.bind (run row17503Orientation.signs 8 0xa940a92090529281908191802180a28591a4906292a182a021a0a9809580a28591a46052a9819081904182a0a25050a891a440a1a981a081))).map Grid.toRows)
private def box17503_2_gram379_run0 : Option (Grid 11) := box17503_2_gram379_run0Rows.map Grid.ofRows
private theorem box17503_2_gram379_run0_eq : (box17503_2_gram378_left.bind (run row17503Orientation.signs 8 0xa940a92090529281908191802180a28591a4906292a182a021a0a9809580a28591a46052a9819081904182a0a25050a891a440a1a981a081)) = box17503_2_gram379_run0 := by decide +kernel

private def box17503_2_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram379_run0.bind (run row17503Orientation.signs 8 0xa940a92090529281908191802180a28591a4906292a182a021a0a9809580a28591a46052a9819081))).map Grid.toRows)
private def box17503_2_gram379_run8 : Option (Grid 11) := box17503_2_gram379_run8Rows.map Grid.ofRows
private theorem box17503_2_gram379_run8_eq : (box17503_2_gram379_run0.bind (run row17503Orientation.signs 8 0xa940a92090529281908191802180a28591a4906292a182a021a0a9809580a28591a46052a9819081)) = box17503_2_gram379_run8 := by decide +kernel

private def box17503_2_gram379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram379_run8.bind (run row17503Orientation.signs 8 0xa940a92090529281908191802180a28591a4906292a182a0))).map Grid.toRows)
private def box17503_2_gram379_run16 : Option (Grid 11) := box17503_2_gram379_run16Rows.map Grid.ofRows
private theorem box17503_2_gram379_run16_eq : (box17503_2_gram379_run8.bind (run row17503Orientation.signs 8 0xa940a92090529281908191802180a28591a4906292a182a0)) = box17503_2_gram379_run16 := by decide +kernel

private def box17503_2_gram379_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram379_run16.bind (run row17503Orientation.signs 4 0xa940a92090529281))).map Grid.toRows)
private def box17503_2_gram379_run24 : Option (Grid 11) := box17503_2_gram379_run24Rows.map Grid.ofRows
private theorem box17503_2_gram379_run24_eq : (box17503_2_gram379_run16.bind (run row17503Orientation.signs 4 0xa940a92090529281)) = box17503_2_gram379_run24 := by decide +kernel

private theorem box17503_2_gram379_run : box17503_2_gram378_left.bind (run row17503Orientation.signs 28 0xa940a92090529281908191802180a28591a4906292a182a021a0a9809580a28591a46052a9819081904182a0a25050a891a440a1a981a081) = box17503_2_gram379_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa940a92090529281908191802180a28591a4906292a182a021a0a9809580a28591a46052a9819081904182a0a25050a891a440a1a981a081 box17503_2_gram379_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa940a92090529281908191802180a28591a4906292a182a021a0a9809580a28591a46052a9819081 box17503_2_gram379_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa940a92090529281908191802180a28591a4906292a182a0 box17503_2_gram379_run16_eq (box17503_2_gram379_run24_eq)))

def box17503_2_gram379 : Tree 11 := .close 28 0xa940a92090529281908191802180a28591a4906292a182a021a0a9809580a28591a46052a9819081904182a0a25050a891a440a1a981a081
private theorem box17503_2_gram379_checked : box17503_2_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram378_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram379_run (by decide +kernel)

private def box17503_2_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram378_right.bind (run row17503Orientation.signs 8 0x9081431090a4508354a1a981408153a891a451a484a1a981a381a041))).map Grid.toRows)
private def box17503_2_gram380_run0 : Option (Grid 11) := box17503_2_gram380_run0Rows.map Grid.ofRows
private theorem box17503_2_gram380_run0_eq : (box17503_2_gram378_right.bind (run row17503Orientation.signs 8 0x9081431090a4508354a1a981408153a891a451a484a1a981a381a041)) = box17503_2_gram380_run0 := by decide +kernel

private def box17503_2_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram380_run0.bind (run row17503Orientation.signs 6 0x9081431090a4508354a1a981))).map Grid.toRows)
private def box17503_2_gram380_run8 : Option (Grid 11) := box17503_2_gram380_run8Rows.map Grid.ofRows
private theorem box17503_2_gram380_run8_eq : (box17503_2_gram380_run0.bind (run row17503Orientation.signs 6 0x9081431090a4508354a1a981)) = box17503_2_gram380_run8 := by decide +kernel

private theorem box17503_2_gram380_run : box17503_2_gram378_right.bind (run row17503Orientation.signs 14 0x9081431090a4508354a1a981408153a891a451a484a1a981a381a041) = box17503_2_gram380_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9081431090a4508354a1a981408153a891a451a484a1a981a381a041 box17503_2_gram380_run0_eq (box17503_2_gram380_run8_eq)

private def box17503_2_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram380_run8 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram380_left : Option (Grid 11) := box17503_2_gram380_leftRows.map Grid.ofRows
private theorem box17503_2_gram380_left_eq : splitChild? row17503Orientation.signs box17503_2_gram380_run8 0 0 8 10 (-105126949014550) false = box17503_2_gram380_left := by decide +kernel

private def box17503_2_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram380_run8 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram380_right : Option (Grid 11) := box17503_2_gram380_rightRows.map Grid.ofRows
private theorem box17503_2_gram380_right_eq : splitChild? row17503Orientation.signs box17503_2_gram380_run8 0 0 8 10 (-105126949014550) true = box17503_2_gram380_right := by decide +kernel

private def box17503_2_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram380_left.bind (run row17503Orientation.signs 8 0x918393a2a941a321918032102198a28591a482a390529281a321a9802180a28595a392a382a3a253938190813210218053a850a882a591a4a381a980))).map Grid.toRows)
private def box17503_2_gram381_run0 : Option (Grid 11) := box17503_2_gram381_run0Rows.map Grid.ofRows
private theorem box17503_2_gram381_run0_eq : (box17503_2_gram380_left.bind (run row17503Orientation.signs 8 0x918393a2a941a321918032102198a28591a482a390529281a321a9802180a28595a392a382a3a253938190813210218053a850a882a591a4a381a980)) = box17503_2_gram381_run0 := by decide +kernel

private def box17503_2_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram381_run0.bind (run row17503Orientation.signs 8 0x918393a2a941a321918032102198a28591a482a390529281a321a9802180a28595a392a382a3a25393819081))).map Grid.toRows)
private def box17503_2_gram381_run8 : Option (Grid 11) := box17503_2_gram381_run8Rows.map Grid.ofRows
private theorem box17503_2_gram381_run8_eq : (box17503_2_gram381_run0.bind (run row17503Orientation.signs 8 0x918393a2a941a321918032102198a28591a482a390529281a321a9802180a28595a392a382a3a25393819081)) = box17503_2_gram381_run8 := by decide +kernel

private def box17503_2_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram381_run8.bind (run row17503Orientation.signs 8 0x918393a2a941a321918032102198a28591a482a390529281a321a980))).map Grid.toRows)
private def box17503_2_gram381_run16 : Option (Grid 11) := box17503_2_gram381_run16Rows.map Grid.ofRows
private theorem box17503_2_gram381_run16_eq : (box17503_2_gram381_run8.bind (run row17503Orientation.signs 8 0x918393a2a941a321918032102198a28591a482a390529281a321a980)) = box17503_2_gram381_run16 := by decide +kernel

private def box17503_2_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram381_run16.bind (run row17503Orientation.signs 6 0x918393a2a941a32191803210))).map Grid.toRows)
private def box17503_2_gram381_run24 : Option (Grid 11) := box17503_2_gram381_run24Rows.map Grid.ofRows
private theorem box17503_2_gram381_run24_eq : (box17503_2_gram381_run16.bind (run row17503Orientation.signs 6 0x918393a2a941a32191803210)) = box17503_2_gram381_run24 := by decide +kernel

private theorem box17503_2_gram381_run : box17503_2_gram380_left.bind (run row17503Orientation.signs 30 0x918393a2a941a321918032102198a28591a482a390529281a321a9802180a28595a392a382a3a253938190813210218053a850a882a591a4a381a980) = box17503_2_gram381_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x918393a2a941a321918032102198a28591a482a390529281a321a9802180a28595a392a382a3a253938190813210218053a850a882a591a4a381a980 box17503_2_gram381_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x918393a2a941a321918032102198a28591a482a390529281a321a9802180a28595a392a382a3a25393819081 box17503_2_gram381_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x918393a2a941a321918032102198a28591a482a390529281a321a980 box17503_2_gram381_run16_eq (box17503_2_gram381_run24_eq)))

def box17503_2_gram381 : Tree 11 := .close 30 0x918393a2a941a321918032102198a28591a482a390529281a321a9802180a28595a392a382a3a253938190813210218053a850a882a591a4a381a980
private theorem box17503_2_gram381_checked : box17503_2_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram380_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram381_run (by decide +kernel)

private def box17503_2_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram380_right.bind (run row17503Orientation.signs 8 0x90a29081a941a9809180905292812180a2859285954354a19381438182a0a2502150431053a851a850a891a451a454a384a140a1a381a081a980))).map Grid.toRows)
private def box17503_2_gram382_run0 : Option (Grid 11) := box17503_2_gram382_run0Rows.map Grid.ofRows
private theorem box17503_2_gram382_run0_eq : (box17503_2_gram380_right.bind (run row17503Orientation.signs 8 0x90a29081a941a9809180905292812180a2859285954354a19381438182a0a2502150431053a851a850a891a451a454a384a140a1a381a081a980)) = box17503_2_gram382_run0 := by decide +kernel

private def box17503_2_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram382_run0.bind (run row17503Orientation.signs 8 0x90a29081a941a9809180905292812180a2859285954354a19381438182a0a2502150431053a851a850a8))).map Grid.toRows)
private def box17503_2_gram382_run8 : Option (Grid 11) := box17503_2_gram382_run8Rows.map Grid.ofRows
private theorem box17503_2_gram382_run8_eq : (box17503_2_gram382_run0.bind (run row17503Orientation.signs 8 0x90a29081a941a9809180905292812180a2859285954354a19381438182a0a2502150431053a851a850a8)) = box17503_2_gram382_run8 := by decide +kernel

private def box17503_2_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram382_run8.bind (run row17503Orientation.signs 8 0x90a29081a941a9809180905292812180a2859285954354a19381))).map Grid.toRows)
private def box17503_2_gram382_run16 : Option (Grid 11) := box17503_2_gram382_run16Rows.map Grid.ofRows
private theorem box17503_2_gram382_run16_eq : (box17503_2_gram382_run8.bind (run row17503Orientation.signs 8 0x90a29081a941a9809180905292812180a2859285954354a19381)) = box17503_2_gram382_run16 := by decide +kernel

private def box17503_2_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram382_run16.bind (run row17503Orientation.signs 5 0x90a29081a941a9809180))).map Grid.toRows)
private def box17503_2_gram382_run24 : Option (Grid 11) := box17503_2_gram382_run24Rows.map Grid.ofRows
private theorem box17503_2_gram382_run24_eq : (box17503_2_gram382_run16.bind (run row17503Orientation.signs 5 0x90a29081a941a9809180)) = box17503_2_gram382_run24 := by decide +kernel

private theorem box17503_2_gram382_run : box17503_2_gram380_right.bind (run row17503Orientation.signs 29 0x90a29081a941a9809180905292812180a2859285954354a19381438182a0a2502150431053a851a850a891a451a454a384a140a1a381a081a980) = box17503_2_gram382_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90a29081a941a9809180905292812180a2859285954354a19381438182a0a2502150431053a851a850a891a451a454a384a140a1a381a081a980 box17503_2_gram382_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90a29081a941a9809180905292812180a2859285954354a19381438182a0a2502150431053a851a850a8 box17503_2_gram382_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90a29081a941a9809180905292812180a2859285954354a19381 box17503_2_gram382_run16_eq (box17503_2_gram382_run24_eq)))

def box17503_2_gram382 : Tree 11 := .close 29 0x90a29081a941a9809180905292812180a2859285954354a19381438182a0a2502150431053a851a850a891a451a454a384a140a1a381a081a980
private theorem box17503_2_gram382_checked : box17503_2_gram382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram380_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram382_run (by decide +kernel)

def box17503_2_gram380 : Tree 11 := .split 14 0x9081431090a4508354a1a981408153a891a451a484a1a981a381a041 8 10 (-105126949014550) box17503_2_gram381 box17503_2_gram382
private theorem box17503_2_gram380_checked : box17503_2_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram378_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram380_run box17503_2_gram380_left_eq box17503_2_gram380_right_eq box17503_2_gram381_checked box17503_2_gram382_checked

def box17503_2_gram378 : Tree 11 := .split 4 0x91a4a98191a48031 1 10 (182595846254938) box17503_2_gram379 box17503_2_gram380
private theorem box17503_2_gram378_checked : box17503_2_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram376_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram378_run box17503_2_gram378_left_eq box17503_2_gram378_right_eq box17503_2_gram379_checked box17503_2_gram380_checked

def box17503_2_gram376 : Tree 11 := .split 0 0x0 1 8 (70627492183612) box17503_2_gram377 box17503_2_gram378
private theorem box17503_2_gram376_checked : box17503_2_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram372_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram376_run box17503_2_gram376_left_eq box17503_2_gram376_right_eq box17503_2_gram377_checked box17503_2_gram378_checked

def box17503_2_gram372 : Tree 11 := .split 1 0xa041 8 10 (-118038431887948) box17503_2_gram373 box17503_2_gram376
private theorem box17503_2_gram372_checked : box17503_2_gram372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram360_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram372_run box17503_2_gram372_left_eq box17503_2_gram372_right_eq box17503_2_gram373_checked box17503_2_gram376_checked

def box17503_2_gram360 : Tree 11 := .split 0 0x0 1 10 (169684363381540) box17503_2_gram361 box17503_2_gram372
private theorem box17503_2_gram360_checked : box17503_2_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram348_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram360_run box17503_2_gram360_left_eq box17503_2_gram360_right_eq box17503_2_gram361_checked box17503_2_gram372_checked

def box17503_2_gram348 : Tree 11 := .split 0 0x0 1 8 (45651524794667) box17503_2_gram349 box17503_2_gram360
theorem box17503_2_gram348_checked : box17503_2_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram326_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram348_run box17503_2_gram348_left_eq box17503_2_gram348_right_eq box17503_2_gram349_checked box17503_2_gram360_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
