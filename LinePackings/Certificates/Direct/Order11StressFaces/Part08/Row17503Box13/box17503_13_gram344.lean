module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram343_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram344_run0 : Option (Grid 11) := box17503_13_gram344_run0Rows.map Grid.ofRows
private theorem box17503_13_gram344_run0_eq : (box17503_13_gram343_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram344_run0 := by decide +kernel

private theorem box17503_13_gram344_run : box17503_13_gram343_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_13_gram344_run0 :=
  box17503_13_gram344_run0_eq

private def box17503_13_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram344_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram344_left : Option (Grid 11) := box17503_13_gram344_leftRows.map Grid.ofRows
private theorem box17503_13_gram344_left_eq : splitChild? row17503Orientation.signs box17503_13_gram344_run0 0 0 1 8 (176191523173517) false = box17503_13_gram344_left := by decide +kernel

private def box17503_13_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram344_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram344_right : Option (Grid 11) := box17503_13_gram344_rightRows.map Grid.ofRows
private theorem box17503_13_gram344_right_eq : splitChild? row17503Orientation.signs box17503_13_gram344_run0 0 0 1 8 (176191523173517) true = box17503_13_gram344_right := by decide +kernel

private def box17503_13_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram344_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_13_gram345_run0 : Option (Grid 11) := box17503_13_gram345_run0Rows.map Grid.ofRows
private theorem box17503_13_gram345_run0_eq : (box17503_13_gram344_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_13_gram345_run0 := by decide +kernel

private theorem box17503_13_gram345_run : box17503_13_gram344_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_13_gram345_run0 :=
  box17503_13_gram345_run0_eq

private def box17503_13_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram345_run0 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram345_left : Option (Grid 11) := box17503_13_gram345_leftRows.map Grid.ofRows
private theorem box17503_13_gram345_left_eq : splitChild? row17503Orientation.signs box17503_13_gram345_run0 0 0 1 10 (64079977208826) false = box17503_13_gram345_left := by decide +kernel

private def box17503_13_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram345_run0 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram345_right : Option (Grid 11) := box17503_13_gram345_rightRows.map Grid.ofRows
private theorem box17503_13_gram345_right_eq : splitChild? row17503Orientation.signs box17503_13_gram345_run0 0 0 1 10 (64079977208826) true = box17503_13_gram345_right := by decide +kernel

private def box17503_13_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram345_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_13_gram346_run0 : Option (Grid 11) := box17503_13_gram346_run0Rows.map Grid.ofRows
private theorem box17503_13_gram346_run0_eq : (box17503_13_gram345_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram346_run0 := by decide +kernel

private theorem box17503_13_gram346_run : box17503_13_gram345_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_13_gram346_run0 :=
  box17503_13_gram346_run0_eq

private def box17503_13_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram346_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram346_left : Option (Grid 11) := box17503_13_gram346_leftRows.map Grid.ofRows
private theorem box17503_13_gram346_left_eq : splitChild? row17503Orientation.signs box17503_13_gram346_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram346_left := by decide +kernel

private def box17503_13_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram346_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram346_right : Option (Grid 11) := box17503_13_gram346_rightRows.map Grid.ofRows
private theorem box17503_13_gram346_right_eq : splitChild? row17503Orientation.signs box17503_13_gram346_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram346_right := by decide +kernel

private def box17503_13_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram346_left.bind (run row17503Orientation.signs 8 0x90839381512050a882a5a285918484a1a081))).map Grid.toRows)
private def box17503_13_gram347_run0 : Option (Grid 11) := box17503_13_gram347_run0Rows.map Grid.ofRows
private theorem box17503_13_gram347_run0_eq : (box17503_13_gram346_left.bind (run row17503Orientation.signs 8 0x90839381512050a882a5a285918484a1a081)) = box17503_13_gram347_run0 := by decide +kernel

private def box17503_13_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram347_run0.bind (run row17503Orientation.signs 1 0x9083))).map Grid.toRows)
private def box17503_13_gram347_run8 : Option (Grid 11) := box17503_13_gram347_run8Rows.map Grid.ofRows
private theorem box17503_13_gram347_run8_eq : (box17503_13_gram347_run0.bind (run row17503Orientation.signs 1 0x9083)) = box17503_13_gram347_run8 := by decide +kernel

private theorem box17503_13_gram347_run : box17503_13_gram346_left.bind (run row17503Orientation.signs 9 0x90839381512050a882a5a285918484a1a081) = box17503_13_gram347_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x90839381512050a882a5a285918484a1a081 box17503_13_gram347_run0_eq (box17503_13_gram347_run8_eq)

private def box17503_13_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram347_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram347_left : Option (Grid 11) := box17503_13_gram347_leftRows.map Grid.ofRows
private theorem box17503_13_gram347_left_eq : splitChild? row17503Orientation.signs box17503_13_gram347_run8 0 0 1 8 (164169362333132) false = box17503_13_gram347_left := by decide +kernel

private def box17503_13_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram347_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram347_right : Option (Grid 11) := box17503_13_gram347_rightRows.map Grid.ofRows
private theorem box17503_13_gram347_right_eq : splitChild? row17503Orientation.signs box17503_13_gram347_run8 0 0 1 8 (164169362333132) true = box17503_13_gram347_right := by decide +kernel

private def box17503_13_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram347_left.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230321021a9927697a172a1a25121a0a98051a89184908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_13_gram348_run0 : Option (Grid 11) := box17503_13_gram348_run0Rows.map Grid.ofRows
private theorem box17503_13_gram348_run0_eq : (box17503_13_gram347_left.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230321021a9927697a172a1a25121a0a98051a89184908484a190a140a1a981a0818031)) = box17503_13_gram348_run0 := by decide +kernel

private def box17503_13_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram348_run0.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230321021a9927697a172a1a25121a0a98051a8))).map Grid.toRows)
private def box17503_13_gram348_run8 : Option (Grid 11) := box17503_13_gram348_run8Rows.map Grid.ofRows
private theorem box17503_13_gram348_run8_eq : (box17503_13_gram348_run0.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230321021a9927697a172a1a25121a0a98051a8)) = box17503_13_gram348_run8 := by decide +kernel

private def box17503_13_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram348_run8.bind (run row17503Orientation.signs 6 0x802182a021a0a28082303210))).map Grid.toRows)
private def box17503_13_gram348_run16 : Option (Grid 11) := box17503_13_gram348_run16Rows.map Grid.ofRows
private theorem box17503_13_gram348_run16_eq : (box17503_13_gram348_run8.bind (run row17503Orientation.signs 6 0x802182a021a0a28082303210)) = box17503_13_gram348_run16 := by decide +kernel

private theorem box17503_13_gram348_run : box17503_13_gram347_left.bind (run row17503Orientation.signs 22 0x802182a021a0a2808230321021a9927697a172a1a25121a0a98051a89184908484a190a140a1a981a0818031) = box17503_13_gram348_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x802182a021a0a2808230321021a9927697a172a1a25121a0a98051a89184908484a190a140a1a981a0818031 box17503_13_gram348_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x802182a021a0a2808230321021a9927697a172a1a25121a0a98051a8 box17503_13_gram348_run8_eq (box17503_13_gram348_run16_eq))

def box17503_13_gram348 : Tree 11 := .close 22 0x802182a021a0a2808230321021a9927697a172a1a25121a0a98051a89184908484a190a140a1a981a0818031
private theorem box17503_13_gram348_checked : box17503_13_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram347_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram348_run (by decide +kernel)

private def box17503_13_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram347_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a28582a0512050a8918484a190a1a981a0818031))).map Grid.toRows)
private def box17503_13_gram349_run0 : Option (Grid 11) := box17503_13_gram349_run0Rows.map Grid.ofRows
private theorem box17503_13_gram349_run0_eq : (box17503_13_gram347_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a28582a0512050a8918484a190a1a981a0818031)) = box17503_13_gram349_run0 := by decide +kernel

private def box17503_13_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram349_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a28582a0))).map Grid.toRows)
private def box17503_13_gram349_run8 : Option (Grid 11) := box17503_13_gram349_run8Rows.map Grid.ofRows
private theorem box17503_13_gram349_run8_eq : (box17503_13_gram349_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a28582a0)) = box17503_13_gram349_run8 := by decide +kernel

private def box17503_13_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram349_run8.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_13_gram349_run16 : Option (Grid 11) := box17503_13_gram349_run16Rows.map Grid.ofRows
private theorem box17503_13_gram349_run16_eq : (box17503_13_gram349_run8.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_13_gram349_run16 := by decide +kernel

private theorem box17503_13_gram349_run : box17503_13_gram347_right.bind (run row17503Orientation.signs 18 0x927697a192a172a1a25121a0a98051a8a28582a0512050a8918484a190a1a981a0818031) = box17503_13_gram349_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x927697a192a172a1a25121a0a98051a8a28582a0512050a8918484a190a1a981a0818031 box17503_13_gram349_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a25121a0a98051a8a28582a0 box17503_13_gram349_run8_eq (box17503_13_gram349_run16_eq))

def box17503_13_gram349 : Tree 11 := .close 18 0x927697a192a172a1a25121a0a98051a8a28582a0512050a8918484a190a1a981a0818031
private theorem box17503_13_gram349_checked : box17503_13_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram347_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram349_run (by decide +kernel)

def box17503_13_gram347 : Tree 11 := .split 9 0x90839381512050a882a5a285918484a1a081 1 8 (164169362333132) box17503_13_gram348 box17503_13_gram349
private theorem box17503_13_gram347_checked : box17503_13_gram347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram346_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram347_run box17503_13_gram347_left_eq box17503_13_gram347_right_eq box17503_13_gram348_checked box17503_13_gram349_checked

private def box17503_13_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram346_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a94191a221a09276a28572a182a0a28582a021a0a28582a0a28582a0a28582a0a25151a8518353a8a98484a1a381a081))).map Grid.toRows)
private def box17503_13_gram350_run0 : Option (Grid 11) := box17503_13_gram350_run0Rows.map Grid.ofRows
private theorem box17503_13_gram350_run0_eq : (box17503_13_gram346_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a94191a221a09276a28572a182a0a28582a021a0a28582a0a28582a0a28582a0a25151a8518353a8a98484a1a381a081)) = box17503_13_gram350_run0 := by decide +kernel

private def box17503_13_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram350_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a94191a221a09276a28572a182a0a28582a021a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram350_run8 : Option (Grid 11) := box17503_13_gram350_run8Rows.map Grid.ofRows
private theorem box17503_13_gram350_run8_eq : (box17503_13_gram350_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a94191a221a09276a28572a182a0a28582a021a0a28582a0a28582a0a28582a0)) = box17503_13_gram350_run8 := by decide +kernel

private def box17503_13_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram350_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a94191a221a09276a28572a182a0a285))).map Grid.toRows)
private def box17503_13_gram350_run16 : Option (Grid 11) := box17503_13_gram350_run16Rows.map Grid.ofRows
private theorem box17503_13_gram350_run16_eq : (box17503_13_gram350_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a94191a221a09276a28572a182a0a285)) = box17503_13_gram350_run16 := by decide +kernel

private def box17503_13_gram350_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram350_run16.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1))).map Grid.toRows)
private def box17503_13_gram350_run24 : Option (Grid 11) := box17503_13_gram350_run24Rows.map Grid.ofRows
private theorem box17503_13_gram350_run24_eq : (box17503_13_gram350_run16.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1)) = box17503_13_gram350_run24 := by decide +kernel

private theorem box17503_13_gram350_run : box17503_13_gram346_right.bind (run row17503Orientation.signs 29 0x9276976297a192a172a1a94191a221a09276a28572a182a0a28582a021a0a28582a0a28582a0a28582a0a25151a8518353a8a98484a1a381a081) = box17503_13_gram350_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9276976297a192a172a1a94191a221a09276a28572a182a0a28582a021a0a28582a0a28582a0a28582a0a25151a8518353a8a98484a1a381a081 box17503_13_gram350_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9276976297a192a172a1a94191a221a09276a28572a182a0a28582a021a0a28582a0a28582a0a28582a0 box17503_13_gram350_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9276976297a192a172a1a94191a221a09276a28572a182a0a285 box17503_13_gram350_run16_eq (box17503_13_gram350_run24_eq)))

def box17503_13_gram350 : Tree 11 := .close 29 0x9276976297a192a172a1a94191a221a09276a28572a182a0a28582a021a0a28582a0a28582a0a28582a0a25151a8518353a8a98484a1a381a081
private theorem box17503_13_gram350_checked : box17503_13_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram346_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram350_run (by decide +kernel)

def box17503_13_gram346 : Tree 11 := .split 1 0xa041 8 10 (-138346814106351) box17503_13_gram347 box17503_13_gram350
private theorem box17503_13_gram346_checked : box17503_13_gram346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram345_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram346_run box17503_13_gram346_left_eq box17503_13_gram346_right_eq box17503_13_gram347_checked box17503_13_gram350_checked

private def box17503_13_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram345_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_13_gram351_run0 : Option (Grid 11) := box17503_13_gram351_run0Rows.map Grid.ofRows
private theorem box17503_13_gram351_run0_eq : (box17503_13_gram345_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram351_run0 := by decide +kernel

private theorem box17503_13_gram351_run : box17503_13_gram345_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_13_gram351_run0 :=
  box17503_13_gram351_run0_eq

private def box17503_13_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram351_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram351_left : Option (Grid 11) := box17503_13_gram351_leftRows.map Grid.ofRows
private theorem box17503_13_gram351_left_eq : splitChild? row17503Orientation.signs box17503_13_gram351_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram351_left := by decide +kernel

private def box17503_13_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram351_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram351_right : Option (Grid 11) := box17503_13_gram351_rightRows.map Grid.ofRows
private theorem box17503_13_gram351_right_eq : splitChild? row17503Orientation.signs box17503_13_gram351_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram351_right := by decide +kernel

private def box17503_13_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram351_left.bind (run row17503Orientation.signs 4 0x9083938191a8a285))).map Grid.toRows)
private def box17503_13_gram352_run0 : Option (Grid 11) := box17503_13_gram352_run0Rows.map Grid.ofRows
private theorem box17503_13_gram352_run0_eq : (box17503_13_gram351_left.bind (run row17503Orientation.signs 4 0x9083938191a8a285)) = box17503_13_gram352_run0 := by decide +kernel

private theorem box17503_13_gram352_run : box17503_13_gram351_left.bind (run row17503Orientation.signs 4 0x9083938191a8a285) = box17503_13_gram352_run0 :=
  box17503_13_gram352_run0_eq

private def box17503_13_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram352_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram352_left : Option (Grid 11) := box17503_13_gram352_leftRows.map Grid.ofRows
private theorem box17503_13_gram352_left_eq : splitChild? row17503Orientation.signs box17503_13_gram352_run0 0 0 1 8 (164169362333132) false = box17503_13_gram352_left := by decide +kernel

private def box17503_13_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram352_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram352_right : Option (Grid 11) := box17503_13_gram352_rightRows.map Grid.ofRows
private theorem box17503_13_gram352_right_eq : splitChild? row17503Orientation.signs box17503_13_gram352_run0 0 0 1 8 (164169362333132) true = box17503_13_gram352_right := by decide +kernel

private def box17503_13_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram352_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a28590a182a0a980512050a8a0818031))).map Grid.toRows)
private def box17503_13_gram353_run0 : Option (Grid 11) := box17503_13_gram353_run0Rows.map Grid.ofRows
private theorem box17503_13_gram353_run0_eq : (box17503_13_gram352_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a28590a182a0a980512050a8a0818031)) = box17503_13_gram353_run0 := by decide +kernel

private def box17503_13_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram353_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8))).map Grid.toRows)
private def box17503_13_gram353_run8 : Option (Grid 11) := box17503_13_gram353_run8Rows.map Grid.ofRows
private theorem box17503_13_gram353_run8_eq : (box17503_13_gram353_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8)) = box17503_13_gram353_run8 := by decide +kernel

private theorem box17503_13_gram353_run : box17503_13_gram352_left.bind (run row17503Orientation.signs 16 0x927697a192a172a1a25121a0a98051a8a28590a182a0a980512050a8a0818031) = box17503_13_gram353_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a25121a0a98051a8a28590a182a0a980512050a8a0818031 box17503_13_gram353_run0_eq (box17503_13_gram353_run8_eq)

def box17503_13_gram353 : Tree 11 := .close 16 0x927697a192a172a1a25121a0a98051a8a28590a182a0a980512050a8a0818031
private theorem box17503_13_gram353_checked : box17503_13_gram353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram352_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram353_run (by decide +kernel)

private def box17503_13_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram352_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a0927697a175a172a1a251a98051a8908121a0512050a8918484a190a1a981a0818031))).map Grid.toRows)
private def box17503_13_gram354_run0 : Option (Grid 11) := box17503_13_gram354_run0Rows.map Grid.ofRows
private theorem box17503_13_gram354_run0_eq : (box17503_13_gram352_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a0927697a175a172a1a251a98051a8908121a0512050a8918484a190a1a981a0818031)) = box17503_13_gram354_run0 := by decide +kernel

private def box17503_13_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram354_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a0927697a175a172a1a251a98051a8908121a0))).map Grid.toRows)
private def box17503_13_gram354_run8 : Option (Grid 11) := box17503_13_gram354_run8Rows.map Grid.ofRows
private theorem box17503_13_gram354_run8_eq : (box17503_13_gram354_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a0927697a175a172a1a251a98051a8908121a0)) = box17503_13_gram354_run8 := by decide +kernel

private def box17503_13_gram354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram354_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a09276))).map Grid.toRows)
private def box17503_13_gram354_run16 : Option (Grid 11) := box17503_13_gram354_run16Rows.map Grid.ofRows
private theorem box17503_13_gram354_run16_eq : (box17503_13_gram354_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a09276)) = box17503_13_gram354_run16 := by decide +kernel

private def box17503_13_gram354_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram354_run16.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_13_gram354_run24 : Option (Grid 11) := box17503_13_gram354_run24Rows.map Grid.ofRows
private theorem box17503_13_gram354_run24_eq : (box17503_13_gram354_run16.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_13_gram354_run24 := by decide +kernel

private theorem box17503_13_gram354_run : box17503_13_gram352_right.bind (run row17503Orientation.signs 26 0x21a7219772969276976292a1a251725121a0927697a175a172a1a251a98051a8908121a0512050a8918484a190a1a981a0818031) = box17503_13_gram354_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276976292a1a251725121a0927697a175a172a1a251a98051a8908121a0512050a8918484a190a1a981a0818031 box17503_13_gram354_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276976292a1a251725121a0927697a175a172a1a251a98051a8908121a0 box17503_13_gram354_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276976292a1a251725121a09276 box17503_13_gram354_run16_eq (box17503_13_gram354_run24_eq)))

def box17503_13_gram354 : Tree 11 := .close 26 0x21a7219772969276976292a1a251725121a0927697a175a172a1a251a98051a8908121a0512050a8918484a190a1a981a0818031
private theorem box17503_13_gram354_checked : box17503_13_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram352_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram354_run (by decide +kernel)

def box17503_13_gram352 : Tree 11 := .split 4 0x9083938191a8a285 1 8 (164169362333132) box17503_13_gram353 box17503_13_gram354
private theorem box17503_13_gram352_checked : box17503_13_gram352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram351_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram352_run box17503_13_gram352_left_eq box17503_13_gram352_right_eq box17503_13_gram353_checked box17503_13_gram354_checked

private def box17503_13_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram351_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_13_gram355_run0 : Option (Grid 11) := box17503_13_gram355_run0Rows.map Grid.ofRows
private theorem box17503_13_gram355_run0_eq : (box17503_13_gram351_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_13_gram355_run0 := by decide +kernel

private theorem box17503_13_gram355_run : box17503_13_gram351_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_13_gram355_run0 :=
  box17503_13_gram355_run0_eq

private def box17503_13_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram355_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram355_left : Option (Grid 11) := box17503_13_gram355_leftRows.map Grid.ofRows
private theorem box17503_13_gram355_left_eq : splitChild? row17503Orientation.signs box17503_13_gram355_run0 0 0 1 8 (164169362333132) false = box17503_13_gram355_left := by decide +kernel

private def box17503_13_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram355_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram355_right : Option (Grid 11) := box17503_13_gram355_rightRows.map Grid.ofRows
private theorem box17503_13_gram355_right_eq : splitChild? row17503Orientation.signs box17503_13_gram355_run0 0 0 1 8 (164169362333132) true = box17503_13_gram355_right := by decide +kernel

private def box17503_13_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram355_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a980927697a172a190a14081a2519041215051a850a8a9849184518384a1a0818031))).map Grid.toRows)
private def box17503_13_gram356_run0 : Option (Grid 11) := box17503_13_gram356_run0Rows.map Grid.ofRows
private theorem box17503_13_gram356_run0_eq : (box17503_13_gram355_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a980927697a172a190a14081a2519041215051a850a8a9849184518384a1a0818031)) = box17503_13_gram356_run0 := by decide +kernel

private def box17503_13_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram356_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a980927697a172a190a14081a25190412150))).map Grid.toRows)
private def box17503_13_gram356_run8 : Option (Grid 11) := box17503_13_gram356_run8Rows.map Grid.ofRows
private theorem box17503_13_gram356_run8_eq : (box17503_13_gram356_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a980927697a172a190a14081a25190412150)) = box17503_13_gram356_run8 := by decide +kernel

private def box17503_13_gram356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram356_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a25121a0a980))).map Grid.toRows)
private def box17503_13_gram356_run16 : Option (Grid 11) := box17503_13_gram356_run16Rows.map Grid.ofRows
private theorem box17503_13_gram356_run16_eq : (box17503_13_gram356_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a25121a0a980)) = box17503_13_gram356_run16 := by decide +kernel

private theorem box17503_13_gram356_run : box17503_13_gram355_left.bind (run row17503Orientation.signs 23 0x809490a2905292a1a25121a0a980927697a172a190a14081a2519041215051a850a8a9849184518384a1a0818031) = box17503_13_gram356_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a1a25121a0a980927697a172a190a14081a2519041215051a850a8a9849184518384a1a0818031 box17503_13_gram356_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a25121a0a980927697a172a190a14081a25190412150 box17503_13_gram356_run8_eq (box17503_13_gram356_run16_eq))

def box17503_13_gram356 : Tree 11 := .close 23 0x809490a2905292a1a25121a0a980927697a172a190a14081a2519041215051a850a8a9849184518384a1a0818031
private theorem box17503_13_gram356_checked : box17503_13_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram355_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram356_run (by decide +kernel)

private def box17503_13_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram355_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_13_gram357_run0 : Option (Grid 11) := box17503_13_gram357_run0Rows.map Grid.ofRows
private theorem box17503_13_gram357_run0_eq : (box17503_13_gram355_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031)) = box17503_13_gram357_run0 := by decide +kernel

private def box17503_13_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram357_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a9419041))).map Grid.toRows)
private def box17503_13_gram357_run8 : Option (Grid 11) := box17503_13_gram357_run8Rows.map Grid.ofRows
private theorem box17503_13_gram357_run8_eq : (box17503_13_gram357_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a9419041)) = box17503_13_gram357_run8 := by decide +kernel

private def box17503_13_gram357_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram357_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a097a1))).map Grid.toRows)
private def box17503_13_gram357_run16 : Option (Grid 11) := box17503_13_gram357_run16Rows.map Grid.ofRows
private theorem box17503_13_gram357_run16_eq : (box17503_13_gram357_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a097a1)) = box17503_13_gram357_run16 := by decide +kernel

private def box17503_13_gram357_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram357_run16.bind (run row17503Orientation.signs 3 0x21a921a77296))).map Grid.toRows)
private def box17503_13_gram357_run24 : Option (Grid 11) := box17503_13_gram357_run24Rows.map Grid.ofRows
private theorem box17503_13_gram357_run24_eq : (box17503_13_gram357_run16.bind (run row17503Orientation.signs 3 0x21a921a77296)) = box17503_13_gram357_run24 := by decide +kernel

private theorem box17503_13_gram357_run : box17503_13_gram355_right.bind (run row17503Orientation.signs 27 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031) = box17503_13_gram357_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031 box17503_13_gram357_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a9419041 box17503_13_gram357_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a921a772969276a28592a1a251725182a021a097a1 box17503_13_gram357_run16_eq (box17503_13_gram357_run24_eq)))

def box17503_13_gram357 : Tree 11 := .close 27 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031
private theorem box17503_13_gram357_checked : box17503_13_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram355_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram357_run (by decide +kernel)

def box17503_13_gram355 : Tree 11 := .split 2 0x53a8a381 1 8 (164169362333132) box17503_13_gram356 box17503_13_gram357
private theorem box17503_13_gram355_checked : box17503_13_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram351_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram355_run box17503_13_gram355_left_eq box17503_13_gram355_right_eq box17503_13_gram356_checked box17503_13_gram357_checked

def box17503_13_gram351 : Tree 11 := .split 1 0xa041 8 10 (-138346814106351) box17503_13_gram352 box17503_13_gram355
private theorem box17503_13_gram351_checked : box17503_13_gram351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram345_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram351_run box17503_13_gram351_left_eq box17503_13_gram351_right_eq box17503_13_gram352_checked box17503_13_gram355_checked

def box17503_13_gram345 : Tree 11 := .split 4 0x4031438184a18031 1 10 (64079977208826) box17503_13_gram346 box17503_13_gram351
private theorem box17503_13_gram345_checked : box17503_13_gram345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram344_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram345_run box17503_13_gram345_left_eq box17503_13_gram345_right_eq box17503_13_gram346_checked box17503_13_gram351_checked

private def box17503_13_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram344_right.bind (run row17503Orientation.signs 3 0x91a8a0818431))).map Grid.toRows)
private def box17503_13_gram358_run0 : Option (Grid 11) := box17503_13_gram358_run0Rows.map Grid.ofRows
private theorem box17503_13_gram358_run0_eq : (box17503_13_gram344_right.bind (run row17503Orientation.signs 3 0x91a8a0818431)) = box17503_13_gram358_run0 := by decide +kernel

private theorem box17503_13_gram358_run : box17503_13_gram344_right.bind (run row17503Orientation.signs 3 0x91a8a0818431) = box17503_13_gram358_run0 :=
  box17503_13_gram358_run0_eq

private def box17503_13_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram358_run0 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram358_left : Option (Grid 11) := box17503_13_gram358_leftRows.map Grid.ofRows
private theorem box17503_13_gram358_left_eq : splitChild? row17503Orientation.signs box17503_13_gram358_run0 0 0 1 10 (64079977208826) false = box17503_13_gram358_left := by decide +kernel

private def box17503_13_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram358_run0 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram358_right : Option (Grid 11) := box17503_13_gram358_rightRows.map Grid.ofRows
private theorem box17503_13_gram358_right_eq : splitChild? row17503Orientation.signs box17503_13_gram358_run0 0 0 1 10 (64079977208826) true = box17503_13_gram358_right := by decide +kernel

private def box17503_13_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram358_left.bind (run row17503Orientation.signs 6 0xa04140314381904184a140a1))).map Grid.toRows)
private def box17503_13_gram359_run0 : Option (Grid 11) := box17503_13_gram359_run0Rows.map Grid.ofRows
private theorem box17503_13_gram359_run0_eq : (box17503_13_gram358_left.bind (run row17503Orientation.signs 6 0xa04140314381904184a140a1)) = box17503_13_gram359_run0 := by decide +kernel

private theorem box17503_13_gram359_run : box17503_13_gram358_left.bind (run row17503Orientation.signs 6 0xa04140314381904184a140a1) = box17503_13_gram359_run0 :=
  box17503_13_gram359_run0_eq

private def box17503_13_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram359_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram359_left : Option (Grid 11) := box17503_13_gram359_leftRows.map Grid.ofRows
private theorem box17503_13_gram359_left_eq : splitChild? row17503Orientation.signs box17503_13_gram359_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram359_left := by decide +kernel

private def box17503_13_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram359_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram359_right : Option (Grid 11) := box17503_13_gram359_rightRows.map Grid.ofRows
private theorem box17503_13_gram359_right_eq : splitChild? row17503Orientation.signs box17503_13_gram359_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram359_right := by decide +kernel

private def box17503_13_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram359_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram360_run0 : Option (Grid 11) := box17503_13_gram360_run0Rows.map Grid.ofRows
private theorem box17503_13_gram360_run0_eq : (box17503_13_gram359_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram360_run0 := by decide +kernel

private theorem box17503_13_gram360_run : box17503_13_gram359_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_13_gram360_run0 :=
  box17503_13_gram360_run0_eq

private def box17503_13_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram360_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram360_left : Option (Grid 11) := box17503_13_gram360_leftRows.map Grid.ofRows
private theorem box17503_13_gram360_left_eq : splitChild? row17503Orientation.signs box17503_13_gram360_run0 0 0 1 8 (188213684013902) false = box17503_13_gram360_left := by decide +kernel

private def box17503_13_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram360_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram360_right : Option (Grid 11) := box17503_13_gram360_rightRows.map Grid.ofRows
private theorem box17503_13_gram360_right_eq : splitChild? row17503Orientation.signs box17503_13_gram360_run0 0 0 1 8 (188213684013902) true = box17503_13_gram360_right := by decide +kernel

private def box17503_13_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram360_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980512050a884a140a14381a0818031))).map Grid.toRows)
private def box17503_13_gram361_run0 : Option (Grid 11) := box17503_13_gram361_run0Rows.map Grid.ofRows
private theorem box17503_13_gram361_run0_eq : (box17503_13_gram360_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980512050a884a140a14381a0818031)) = box17503_13_gram361_run0 := by decide +kernel

private def box17503_13_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram361_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031))).map Grid.toRows)
private def box17503_13_gram361_run8 : Option (Grid 11) := box17503_13_gram361_run8Rows.map Grid.ofRows
private theorem box17503_13_gram361_run8_eq : (box17503_13_gram361_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031)) = box17503_13_gram361_run8 := by decide +kernel

private def box17503_13_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram361_run8.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1))).map Grid.toRows)
private def box17503_13_gram361_run16 : Option (Grid 11) := box17503_13_gram361_run16Rows.map Grid.ofRows
private theorem box17503_13_gram361_run16_eq : (box17503_13_gram361_run8.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1)) = box17503_13_gram361_run16 := by decide +kernel

private theorem box17503_13_gram361_run : box17503_13_gram360_left.bind (run row17503Orientation.signs 21 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980512050a884a140a14381a0818031) = box17503_13_gram361_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980512050a884a140a14381a0818031 box17503_13_gram361_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031 box17503_13_gram361_run8_eq (box17503_13_gram361_run16_eq))

def box17503_13_gram361 : Tree 11 := .close 21 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980512050a884a140a14381a0818031
private theorem box17503_13_gram361_checked : box17503_13_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram360_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram361_run (by decide +kernel)

private def box17503_13_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram360_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031))).map Grid.toRows)
private def box17503_13_gram362_run0 : Option (Grid 11) := box17503_13_gram362_run0Rows.map Grid.ofRows
private theorem box17503_13_gram362_run0_eq : (box17503_13_gram360_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031)) = box17503_13_gram362_run0 := by decide +kernel

private def box17503_13_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram362_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120))).map Grid.toRows)
private def box17503_13_gram362_run8 : Option (Grid 11) := box17503_13_gram362_run8Rows.map Grid.ofRows
private theorem box17503_13_gram362_run8_eq : (box17503_13_gram362_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120)) = box17503_13_gram362_run8 := by decide +kernel

private theorem box17503_13_gram362_run : box17503_13_gram360_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031) = box17503_13_gram362_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031 box17503_13_gram362_run0_eq (box17503_13_gram362_run8_eq)

def box17503_13_gram362 : Tree 11 := .close 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031
private theorem box17503_13_gram362_checked : box17503_13_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram360_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram362_run (by decide +kernel)

def box17503_13_gram360 : Tree 11 := .split 1 0xa285 1 8 (188213684013902) box17503_13_gram361 box17503_13_gram362
private theorem box17503_13_gram360_checked : box17503_13_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram359_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram360_run box17503_13_gram360_left_eq box17503_13_gram360_right_eq box17503_13_gram361_checked box17503_13_gram362_checked

private theorem box17503_13_gram363_run : box17503_13_gram359_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram359_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram359_right

private def box17503_13_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram359_right 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram363_left : Option (Grid 11) := box17503_13_gram363_leftRows.map Grid.ofRows
private theorem box17503_13_gram363_left_eq : splitChild? row17503Orientation.signs box17503_13_gram359_right 0 0 1 8 (188213684013902) false = box17503_13_gram363_left := by decide +kernel

private def box17503_13_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram359_right 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram363_right : Option (Grid 11) := box17503_13_gram363_rightRows.map Grid.ofRows
private theorem box17503_13_gram363_right_eq : splitChild? row17503Orientation.signs box17503_13_gram359_right 0 0 1 8 (188213684013902) true = box17503_13_gram363_right := by decide +kernel

private def box17503_13_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram363_left.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a0a980908475a190a1a2514031a98051a890a14381a9802150512051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram364_run0 : Option (Grid 11) := box17503_13_gram364_run0Rows.map Grid.ofRows
private theorem box17503_13_gram364_run0_eq : (box17503_13_gram363_left.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a0a980908475a190a1a2514031a98051a890a14381a9802150512051a850a8918484a1a0818031)) = box17503_13_gram364_run0 := by decide +kernel

private def box17503_13_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram364_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a0a980908475a190a1a2514031a98051a890a14381a980))).map Grid.toRows)
private def box17503_13_gram364_run8 : Option (Grid 11) := box17503_13_gram364_run8Rows.map Grid.ofRows
private theorem box17503_13_gram364_run8_eq : (box17503_13_gram364_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a0a980908475a190a1a2514031a98051a890a14381a980)) = box17503_13_gram364_run8 := by decide +kernel

private def box17503_13_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram364_run8.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a0a980908475a1))).map Grid.toRows)
private def box17503_13_gram364_run16 : Option (Grid 11) := box17503_13_gram364_run16Rows.map Grid.ofRows
private theorem box17503_13_gram364_run16_eq : (box17503_13_gram364_run8.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a0a980908475a1)) = box17503_13_gram364_run16 := by decide +kernel

private def box17503_13_gram364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram364_run16.bind (run row17503Orientation.signs 4 0x21a921a772969276))).map Grid.toRows)
private def box17503_13_gram364_run24 : Option (Grid 11) := box17503_13_gram364_run24Rows.map Grid.ofRows
private theorem box17503_13_gram364_run24_eq : (box17503_13_gram364_run16.bind (run row17503Orientation.signs 4 0x21a921a772969276)) = box17503_13_gram364_run24 := by decide +kernel

private theorem box17503_13_gram364_run : box17503_13_gram363_left.bind (run row17503Orientation.signs 28 0x21a921a77296927697a192a1a251725121a0a980908475a190a1a2514031a98051a890a14381a9802150512051a850a8918484a1a0818031) = box17503_13_gram364_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a921a77296927697a192a1a251725121a0a980908475a190a1a2514031a98051a890a14381a9802150512051a850a8918484a1a0818031 box17503_13_gram364_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a921a77296927697a192a1a251725121a0a980908475a190a1a2514031a98051a890a14381a980 box17503_13_gram364_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a921a77296927697a192a1a251725121a0a980908475a1 box17503_13_gram364_run16_eq (box17503_13_gram364_run24_eq)))

def box17503_13_gram364 : Tree 11 := .close 28 0x21a921a77296927697a192a1a251725121a0a980908475a190a1a2514031a98051a890a14381a9802150512051a850a8918484a1a0818031
private theorem box17503_13_gram364_checked : box17503_13_gram364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram363_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram364_run (by decide +kernel)

private def box17503_13_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram363_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a172a1a25121a0a98051a8908490a1a0414031512050a8a984918484a14381a08184318031))).map Grid.toRows)
private def box17503_13_gram365_run0 : Option (Grid 11) := box17503_13_gram365_run0Rows.map Grid.ofRows
private theorem box17503_13_gram365_run0_eq : (box17503_13_gram363_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a172a1a25121a0a98051a8908490a1a0414031512050a8a984918484a14381a08184318031)) = box17503_13_gram365_run0 := by decide +kernel

private def box17503_13_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram365_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a172a1a25121a0a98051a8908490a1a04140315120))).map Grid.toRows)
private def box17503_13_gram365_run8 : Option (Grid 11) := box17503_13_gram365_run8Rows.map Grid.ofRows
private theorem box17503_13_gram365_run8_eq : (box17503_13_gram365_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a172a1a25121a0a98051a8908490a1a04140315120)) = box17503_13_gram365_run8 := by decide +kernel

private def box17503_13_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram365_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a172a1a251))).map Grid.toRows)
private def box17503_13_gram365_run16 : Option (Grid 11) := box17503_13_gram365_run16Rows.map Grid.ofRows
private theorem box17503_13_gram365_run16_eq : (box17503_13_gram365_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a172a1a251)) = box17503_13_gram365_run16 := by decide +kernel

private def box17503_13_gram365_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram365_run16.bind (run row17503Orientation.signs 1 0xa521))).map Grid.toRows)
private def box17503_13_gram365_run24 : Option (Grid 11) := box17503_13_gram365_run24Rows.map Grid.ofRows
private theorem box17503_13_gram365_run24_eq : (box17503_13_gram365_run16.bind (run row17503Orientation.signs 1 0xa521)) = box17503_13_gram365_run24 := by decide +kernel

private theorem box17503_13_gram365_run : box17503_13_gram363_right.bind (run row17503Orientation.signs 25 0xa52121a05120a21021a9927697a172a1a25121a0a98051a8908490a1a0414031512050a8a984918484a14381a08184318031) = box17503_13_gram365_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa52121a05120a21021a9927697a172a1a25121a0a98051a8908490a1a0414031512050a8a984918484a14381a08184318031 box17503_13_gram365_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa52121a05120a21021a9927697a172a1a25121a0a98051a8908490a1a04140315120 box17503_13_gram365_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa52121a05120a21021a9927697a172a1a251 box17503_13_gram365_run16_eq (box17503_13_gram365_run24_eq)))

def box17503_13_gram365 : Tree 11 := .close 25 0xa52121a05120a21021a9927697a172a1a25121a0a98051a8908490a1a0414031512050a8a984918484a14381a08184318031
private theorem box17503_13_gram365_checked : box17503_13_gram365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram363_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram365_run (by decide +kernel)

def box17503_13_gram363 : Tree 11 := .split 0 0x0 1 8 (188213684013902) box17503_13_gram364 box17503_13_gram365
private theorem box17503_13_gram363_checked : box17503_13_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram359_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram363_run box17503_13_gram363_left_eq box17503_13_gram363_right_eq box17503_13_gram364_checked box17503_13_gram365_checked

def box17503_13_gram359 : Tree 11 := .split 6 0xa04140314381904184a140a1 8 10 (-138346814106351) box17503_13_gram360 box17503_13_gram363
private theorem box17503_13_gram359_checked : box17503_13_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram358_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram359_run box17503_13_gram359_left_eq box17503_13_gram359_right_eq box17503_13_gram360_checked box17503_13_gram363_checked

private def box17503_13_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram358_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_13_gram366_run0 : Option (Grid 11) := box17503_13_gram366_run0Rows.map Grid.ofRows
private theorem box17503_13_gram366_run0_eq : (box17503_13_gram358_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_13_gram366_run0 := by decide +kernel

private theorem box17503_13_gram366_run : box17503_13_gram358_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_13_gram366_run0 :=
  box17503_13_gram366_run0_eq

private def box17503_13_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram366_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram366_left : Option (Grid 11) := box17503_13_gram366_leftRows.map Grid.ofRows
private theorem box17503_13_gram366_left_eq : splitChild? row17503Orientation.signs box17503_13_gram366_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram366_left := by decide +kernel

private def box17503_13_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram366_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram366_right : Option (Grid 11) := box17503_13_gram366_rightRows.map Grid.ofRows
private theorem box17503_13_gram366_right_eq : splitChild? row17503Orientation.signs box17503_13_gram366_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram366_right := by decide +kernel

private def box17503_13_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram366_left.bind (run row17503Orientation.signs 8 0xa041403132104381a94121a091a8a28584a1a081))).map Grid.toRows)
private def box17503_13_gram367_run0 : Option (Grid 11) := box17503_13_gram367_run0Rows.map Grid.ofRows
private theorem box17503_13_gram367_run0_eq : (box17503_13_gram366_left.bind (run row17503Orientation.signs 8 0xa041403132104381a94121a091a8a28584a1a081)) = box17503_13_gram367_run0 := by decide +kernel

private def box17503_13_gram367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram367_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_13_gram367_run8 : Option (Grid 11) := box17503_13_gram367_run8Rows.map Grid.ofRows
private theorem box17503_13_gram367_run8_eq : (box17503_13_gram367_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_13_gram367_run8 := by decide +kernel

private theorem box17503_13_gram367_run : box17503_13_gram366_left.bind (run row17503Orientation.signs 10 0xa041403132104381a94121a091a8a28584a1a081) = box17503_13_gram367_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa041403132104381a94121a091a8a28584a1a081 box17503_13_gram367_run0_eq (box17503_13_gram367_run8_eq)

private def box17503_13_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram367_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram367_left : Option (Grid 11) := box17503_13_gram367_leftRows.map Grid.ofRows
private theorem box17503_13_gram367_left_eq : splitChild? row17503Orientation.signs box17503_13_gram367_run8 0 0 1 8 (188213684013902) false = box17503_13_gram367_left := by decide +kernel

private def box17503_13_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram367_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram367_right : Option (Grid 11) := box17503_13_gram367_rightRows.map Grid.ofRows
private theorem box17503_13_gram367_right_eq : splitChild? row17503Orientation.signs box17503_13_gram367_run8 0 0 1 8 (188213684013902) true = box17503_13_gram367_right := by decide +kernel

private def box17503_13_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram367_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1823121a03210a285a0418231403121a04381a0818031))).map Grid.toRows)
private def box17503_13_gram368_run0 : Option (Grid 11) := box17503_13_gram368_run0Rows.map Grid.ofRows
private theorem box17503_13_gram368_run0_eq : (box17503_13_gram367_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1823121a03210a285a0418231403121a04381a0818031)) = box17503_13_gram368_run0 := by decide +kernel

private def box17503_13_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram368_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1823121a03210))).map Grid.toRows)
private def box17503_13_gram368_run8 : Option (Grid 11) := box17503_13_gram368_run8Rows.map Grid.ofRows
private theorem box17503_13_gram368_run8_eq : (box17503_13_gram368_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1823121a03210)) = box17503_13_gram368_run8 := by decide +kernel

private theorem box17503_13_gram368_run : box17503_13_gram367_left.bind (run row17503Orientation.signs 16 0x21a77296a28597a192a1823121a03210a285a0418231403121a04381a0818031) = box17503_13_gram368_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a28597a192a1823121a03210a285a0418231403121a04381a0818031 box17503_13_gram368_run0_eq (box17503_13_gram368_run8_eq)

def box17503_13_gram368 : Tree 11 := .close 16 0x21a77296a28597a192a1823121a03210a285a0418231403121a04381a0818031
private theorem box17503_13_gram368_checked : box17503_13_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram367_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram368_run (by decide +kernel)

private def box17503_13_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram367_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a05120a21091a851a850a89184a084a08184318031))).map Grid.toRows)
private def box17503_13_gram369_run0 : Option (Grid 11) := box17503_13_gram369_run0Rows.map Grid.ofRows
private theorem box17503_13_gram369_run0_eq : (box17503_13_gram367_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a05120a21091a851a850a89184a084a08184318031)) = box17503_13_gram369_run0 := by decide +kernel

private def box17503_13_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram369_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a05120a210))).map Grid.toRows)
private def box17503_13_gram369_run8 : Option (Grid 11) := box17503_13_gram369_run8Rows.map Grid.ofRows
private theorem box17503_13_gram369_run8_eq : (box17503_13_gram369_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a05120a210)) = box17503_13_gram369_run8 := by decide +kernel

private def box17503_13_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram369_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_13_gram369_run16 : Option (Grid 11) := box17503_13_gram369_run16Rows.map Grid.ofRows
private theorem box17503_13_gram369_run16_eq : (box17503_13_gram369_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_13_gram369_run16 := by decide +kernel

private theorem box17503_13_gram369_run : box17503_13_gram367_right.bind (run row17503Orientation.signs 17 0x927697a192a172a1a251a94121a05120a21091a851a850a89184a084a08184318031) = box17503_13_gram369_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927697a192a172a1a251a94121a05120a21091a851a850a89184a084a08184318031 box17503_13_gram369_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a192a172a1a251a94121a05120a210 box17503_13_gram369_run8_eq (box17503_13_gram369_run16_eq))

def box17503_13_gram369 : Tree 11 := .close 17 0x927697a192a172a1a251a94121a05120a21091a851a850a89184a084a08184318031
private theorem box17503_13_gram369_checked : box17503_13_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram367_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram369_run (by decide +kernel)

def box17503_13_gram367 : Tree 11 := .split 10 0xa041403132104381a94121a091a8a28584a1a081 1 8 (188213684013902) box17503_13_gram368 box17503_13_gram369
private theorem box17503_13_gram367_checked : box17503_13_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram366_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram367_run box17503_13_gram367_left_eq box17503_13_gram367_right_eq box17503_13_gram368_checked box17503_13_gram369_checked

private def box17503_13_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram366_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8))).map Grid.toRows)
private def box17503_13_gram370_run0 : Option (Grid 11) := box17503_13_gram370_run0Rows.map Grid.ofRows
private theorem box17503_13_gram370_run0_eq : (box17503_13_gram366_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8)) = box17503_13_gram370_run0 := by decide +kernel

private theorem box17503_13_gram370_run : box17503_13_gram366_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8) = box17503_13_gram370_run0 :=
  box17503_13_gram370_run0_eq

private def box17503_13_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram370_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram370_left : Option (Grid 11) := box17503_13_gram370_leftRows.map Grid.ofRows
private theorem box17503_13_gram370_left_eq : splitChild? row17503Orientation.signs box17503_13_gram370_run0 0 0 1 8 (188213684013902) false = box17503_13_gram370_left := by decide +kernel

private def box17503_13_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram370_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram370_right : Option (Grid 11) := box17503_13_gram370_rightRows.map Grid.ofRows
private theorem box17503_13_gram370_right_eq : splitChild? row17503Orientation.signs box17503_13_gram370_run0 0 0 1 8 (188213684013902) true = box17503_13_gram370_right := by decide +kernel

private def box17503_13_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram370_left.bind (run row17503Orientation.signs 8 0x93529342953292a142a1532121a0321021a99276a2517251425121a0954375a154a1a25151a821a0512050a8a0414031438153a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram371_run0 : Option (Grid 11) := box17503_13_gram371_run0Rows.map Grid.ofRows
private theorem box17503_13_gram371_run0_eq : (box17503_13_gram370_left.bind (run row17503Orientation.signs 8 0x93529342953292a142a1532121a0321021a99276a2517251425121a0954375a154a1a25151a821a0512050a8a0414031438153a884a1a3819381a0818031)) = box17503_13_gram371_run0 := by decide +kernel

private def box17503_13_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram371_run0.bind (run row17503Orientation.signs 8 0x93529342953292a142a1532121a0321021a99276a2517251425121a0954375a154a1a25151a821a0512050a8a041))).map Grid.toRows)
private def box17503_13_gram371_run8 : Option (Grid 11) := box17503_13_gram371_run8Rows.map Grid.ofRows
private theorem box17503_13_gram371_run8_eq : (box17503_13_gram371_run0.bind (run row17503Orientation.signs 8 0x93529342953292a142a1532121a0321021a99276a2517251425121a0954375a154a1a25151a821a0512050a8a041)) = box17503_13_gram371_run8 := by decide +kernel

private def box17503_13_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram371_run8.bind (run row17503Orientation.signs 8 0x93529342953292a142a1532121a0321021a99276a2517251425121a09543))).map Grid.toRows)
private def box17503_13_gram371_run16 : Option (Grid 11) := box17503_13_gram371_run16Rows.map Grid.ofRows
private theorem box17503_13_gram371_run16_eq : (box17503_13_gram371_run8.bind (run row17503Orientation.signs 8 0x93529342953292a142a1532121a0321021a99276a2517251425121a09543)) = box17503_13_gram371_run16 := by decide +kernel

private def box17503_13_gram371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram371_run16.bind (run row17503Orientation.signs 7 0x93529342953292a142a1532121a0))).map Grid.toRows)
private def box17503_13_gram371_run24 : Option (Grid 11) := box17503_13_gram371_run24Rows.map Grid.ofRows
private theorem box17503_13_gram371_run24_eq : (box17503_13_gram371_run16.bind (run row17503Orientation.signs 7 0x93529342953292a142a1532121a0)) = box17503_13_gram371_run24 := by decide +kernel

private theorem box17503_13_gram371_run : box17503_13_gram370_left.bind (run row17503Orientation.signs 31 0x93529342953292a142a1532121a0321021a99276a2517251425121a0954375a154a1a25151a821a0512050a8a0414031438153a884a1a3819381a0818031) = box17503_13_gram371_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x93529342953292a142a1532121a0321021a99276a2517251425121a0954375a154a1a25151a821a0512050a8a0414031438153a884a1a3819381a0818031 box17503_13_gram371_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x93529342953292a142a1532121a0321021a99276a2517251425121a0954375a154a1a25151a821a0512050a8a041 box17503_13_gram371_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x93529342953292a142a1532121a0321021a99276a2517251425121a09543 box17503_13_gram371_run16_eq (box17503_13_gram371_run24_eq)))

def box17503_13_gram371 : Tree 11 := .close 31 0x93529342953292a142a1532121a0321021a99276a2517251425121a0954375a154a1a25151a821a0512050a8a0414031438153a884a1a3819381a0818031
private theorem box17503_13_gram371_checked : box17503_13_gram371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram370_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram371_run (by decide +kernel)

private def box17503_13_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram370_right.bind (run row17503Orientation.signs 8 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a04182314031502121a0a310321051987296954397a175a154a192a14381a251a941a041403121a0512053a891a851a850a8a3849384918484a1a3814381a08184318031))).map Grid.toRows)
private def box17503_13_gram372_run0 : Option (Grid 11) := box17503_13_gram372_run0Rows.map Grid.ofRows
private theorem box17503_13_gram372_run0_eq : (box17503_13_gram370_right.bind (run row17503Orientation.signs 8 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a04182314031502121a0a310321051987296954397a175a154a192a14381a251a941a041403121a0512053a891a851a850a8a3849384918484a1a3814381a08184318031)) = box17503_13_gram372_run0 := by decide +kernel

private def box17503_13_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram372_run0.bind (run row17503Orientation.signs 8 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a04182314031502121a0a310321051987296954397a175a154a192a14381a251a941a041403121a0512053a891a851a850a8a384))).map Grid.toRows)
private def box17503_13_gram372_run8 : Option (Grid 11) := box17503_13_gram372_run8Rows.map Grid.ofRows
private theorem box17503_13_gram372_run8_eq : (box17503_13_gram372_run0.bind (run row17503Orientation.signs 8 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a04182314031502121a0a310321051987296954397a175a154a192a14381a251a941a041403121a0512053a891a851a850a8a384)) = box17503_13_gram372_run8 := by decide +kernel

private def box17503_13_gram372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram372_run8.bind (run row17503Orientation.signs 8 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a04182314031502121a0a310321051987296954397a175a154a192a14381a251a941a041))).map Grid.toRows)
private def box17503_13_gram372_run16 : Option (Grid 11) := box17503_13_gram372_run16Rows.map Grid.ofRows
private theorem box17503_13_gram372_run16_eq : (box17503_13_gram372_run8.bind (run row17503Orientation.signs 8 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a04182314031502121a0a310321051987296954397a175a154a192a14381a251a941a041)) = box17503_13_gram372_run16 := by decide +kernel

private def box17503_13_gram372_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram372_run16.bind (run row17503Orientation.signs 8 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a04182314031502121a0a3103210519872969543))).map Grid.toRows)
private def box17503_13_gram372_run24 : Option (Grid 11) := box17503_13_gram372_run24Rows.map Grid.ofRows
private theorem box17503_13_gram372_run24_eq : (box17503_13_gram372_run16.bind (run row17503Orientation.signs 8 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a04182314031502121a0a3103210519872969543)) = box17503_13_gram372_run24 := by decide +kernel

private def box17503_13_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram372_run24.bind (run row17503Orientation.signs 8 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a0418231))).map Grid.toRows)
private def box17503_13_gram372_run32 : Option (Grid 11) := box17503_13_gram372_run32Rows.map Grid.ofRows
private theorem box17503_13_gram372_run32_eq : (box17503_13_gram372_run24.bind (run row17503Orientation.signs 8 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a0418231)) = box17503_13_gram372_run32 := by decide +kernel

private def box17503_13_gram372_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram372_run32.bind (run row17503Orientation.signs 8 0xa751752121305120321021a932a850a821a77296927682a5a285))).map Grid.toRows)
private def box17503_13_gram372_run40 : Option (Grid 11) := box17503_13_gram372_run40Rows.map Grid.ofRows
private theorem box17503_13_gram372_run40_eq : (box17503_13_gram372_run32.bind (run row17503Orientation.signs 8 0xa751752121305120321021a932a850a821a77296927682a5a285)) = box17503_13_gram372_run40 := by decide +kernel

private def box17503_13_gram372_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram372_run40.bind (run row17503Orientation.signs 5 0xa7517521213051203210))).map Grid.toRows)
private def box17503_13_gram372_run48 : Option (Grid 11) := box17503_13_gram372_run48Rows.map Grid.ofRows
private theorem box17503_13_gram372_run48_eq : (box17503_13_gram372_run40.bind (run row17503Orientation.signs 5 0xa7517521213051203210)) = box17503_13_gram372_run48 := by decide +kernel

private theorem box17503_13_gram372_run : box17503_13_gram370_right.bind (run row17503Orientation.signs 53 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a04182314031502121a0a310321051987296954397a175a154a192a14381a251a941a041403121a0512053a891a851a850a8a3849384918484a1a3814381a08184318031) = box17503_13_gram372_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a04182314031502121a0a310321051987296954397a175a154a192a14381a251a941a041403121a0512053a891a851a850a8a3849384918484a1a3814381a08184318031 box17503_13_gram372_run0_eq (run_from_eq row17503Orientation.signs 8 37 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a04182314031502121a0a310321051987296954397a175a154a192a14381a251a941a041403121a0512053a891a851a850a8a384 box17503_13_gram372_run8_eq (run_from_eq row17503Orientation.signs 8 29 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a04182314031502121a0a310321051987296954397a175a154a192a14381a251a941a041 box17503_13_gram372_run16_eq (run_from_eq row17503Orientation.signs 8 21 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a04182314031502121a0a3103210519872969543 box17503_13_gram372_run24_eq (run_from_eq row17503Orientation.signs 8 13 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a0418231 box17503_13_gram372_run32_eq (run_from_eq row17503Orientation.signs 8 5 0xa751752121305120321021a932a850a821a77296927682a5a285 box17503_13_gram372_run40_eq (box17503_13_gram372_run48_eq))))))

def box17503_13_gram372 : Tree 11 := .close 53 0xa751752121305120321021a932a850a821a77296927682a5a28575a192a172a1a271a2517251a04182314031502121a0a310321051987296954397a175a154a192a14381a251a941a041403121a0512053a891a851a850a8a3849384918484a1a3814381a08184318031
private theorem box17503_13_gram372_checked : box17503_13_gram372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram370_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram372_run (by decide +kernel)

def box17503_13_gram370 : Tree 11 := .split 3 0x97a1a94191a8 1 8 (188213684013902) box17503_13_gram371 box17503_13_gram372
private theorem box17503_13_gram370_checked : box17503_13_gram370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram366_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram370_run box17503_13_gram370_left_eq box17503_13_gram370_right_eq box17503_13_gram371_checked box17503_13_gram372_checked

def box17503_13_gram366 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-138346814106351) box17503_13_gram367 box17503_13_gram370
private theorem box17503_13_gram366_checked : box17503_13_gram366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram358_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram366_run box17503_13_gram366_left_eq box17503_13_gram366_right_eq box17503_13_gram367_checked box17503_13_gram370_checked

def box17503_13_gram358 : Tree 11 := .split 3 0x91a8a0818431 1 10 (64079977208826) box17503_13_gram359 box17503_13_gram366
private theorem box17503_13_gram358_checked : box17503_13_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram344_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram358_run box17503_13_gram358_left_eq box17503_13_gram358_right_eq box17503_13_gram359_checked box17503_13_gram366_checked

def box17503_13_gram344 : Tree 11 := .split 1 0xa285 1 8 (176191523173517) box17503_13_gram345 box17503_13_gram358
theorem box17503_13_gram344_checked : box17503_13_gram344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram343_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram344_run box17503_13_gram344_left_eq box17503_13_gram344_right_eq box17503_13_gram345_checked box17503_13_gram358_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
