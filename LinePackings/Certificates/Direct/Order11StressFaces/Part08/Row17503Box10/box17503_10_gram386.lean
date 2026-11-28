module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram386_run : box17503_10_gram352_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram352_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram352_right

private def box17503_10_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram352_right 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram386_left : Option (Grid 11) := box17503_10_gram386_leftRows.map Grid.ofRows
private theorem box17503_10_gram386_left_eq : splitChild? row17503Orientation.signs box17503_10_gram352_right 0 0 1 8 (174642295447019) false = box17503_10_gram386_left := by decide +kernel

private def box17503_10_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram352_right 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram386_right : Option (Grid 11) := box17503_10_gram386_rightRows.map Grid.ofRows
private theorem box17503_10_gram386_right_eq : splitChild? row17503Orientation.signs box17503_10_gram352_right 0 0 1 8 (174642295447019) true = box17503_10_gram386_right := by decide +kernel

private def box17503_10_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram386_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram387_run0 : Option (Grid 11) := box17503_10_gram387_run0Rows.map Grid.ofRows
private theorem box17503_10_gram387_run0_eq : (box17503_10_gram386_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram387_run0 := by decide +kernel

private theorem box17503_10_gram387_run : box17503_10_gram386_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram387_run0 :=
  box17503_10_gram387_run0_eq

private def box17503_10_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram387_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram387_left : Option (Grid 11) := box17503_10_gram387_leftRows.map Grid.ofRows
private theorem box17503_10_gram387_left_eq : splitChild? row17503Orientation.signs box17503_10_gram387_run0 0 0 1 10 (86218335450390) false = box17503_10_gram387_left := by decide +kernel

private def box17503_10_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram387_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram387_right : Option (Grid 11) := box17503_10_gram387_rightRows.map Grid.ofRows
private theorem box17503_10_gram387_right_eq : splitChild? row17503Orientation.signs box17503_10_gram387_run0 0 0 1 10 (86218335450390) true = box17503_10_gram387_right := by decide +kernel

private def box17503_10_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram387_left.bind (run row17503Orientation.signs 3 0xa031a381a371))).map Grid.toRows)
private def box17503_10_gram388_run0 : Option (Grid 11) := box17503_10_gram388_run0Rows.map Grid.ofRows
private theorem box17503_10_gram388_run0_eq : (box17503_10_gram387_left.bind (run row17503Orientation.signs 3 0xa031a381a371)) = box17503_10_gram388_run0 := by decide +kernel

private theorem box17503_10_gram388_run : box17503_10_gram387_left.bind (run row17503Orientation.signs 3 0xa031a381a371) = box17503_10_gram388_run0 :=
  box17503_10_gram388_run0_eq

private def box17503_10_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram388_run0 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram388_left : Option (Grid 11) := box17503_10_gram388_leftRows.map Grid.ofRows
private theorem box17503_10_gram388_left_eq : splitChild? row17503Orientation.signs box17503_10_gram388_run0 0 0 8 10 (-111268983051704) false = box17503_10_gram388_left := by decide +kernel

private def box17503_10_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram388_run0 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram388_right : Option (Grid 11) := box17503_10_gram388_rightRows.map Grid.ofRows
private theorem box17503_10_gram388_right_eq : splitChild? row17503Orientation.signs box17503_10_gram388_run0 0 0 8 10 (-111268983051704) true = box17503_10_gram388_right := by decide +kernel

private def box17503_10_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram388_left.bind (run row17503Orientation.signs 8 0x91a2a94191a2a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8518353a8a98484a1a081))).map Grid.toRows)
private def box17503_10_gram389_run0 : Option (Grid 11) := box17503_10_gram389_run0Rows.map Grid.ofRows
private theorem box17503_10_gram389_run0_eq : (box17503_10_gram388_left.bind (run row17503Orientation.signs 8 0x91a2a94191a2a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8518353a8a98484a1a081)) = box17503_10_gram389_run0 := by decide +kernel

private def box17503_10_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram389_run0.bind (run row17503Orientation.signs 8 0x91a2a94191a2a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_10_gram389_run8 : Option (Grid 11) := box17503_10_gram389_run8Rows.map Grid.ofRows
private theorem box17503_10_gram389_run8_eq : (box17503_10_gram389_run0.bind (run row17503Orientation.signs 8 0x91a2a94191a2a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_10_gram389_run8 := by decide +kernel

private def box17503_10_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram389_run8.bind (run row17503Orientation.signs 8 0x91a2a94191a2a94191a221a09276a28572a182a021a0a285))).map Grid.toRows)
private def box17503_10_gram389_run16 : Option (Grid 11) := box17503_10_gram389_run16Rows.map Grid.ofRows
private theorem box17503_10_gram389_run16_eq : (box17503_10_gram389_run8.bind (run row17503Orientation.signs 8 0x91a2a94191a2a94191a221a09276a28572a182a021a0a285)) = box17503_10_gram389_run16 := by decide +kernel

private def box17503_10_gram389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram389_run16.bind (run row17503Orientation.signs 4 0x91a2a94191a2a941))).map Grid.toRows)
private def box17503_10_gram389_run24 : Option (Grid 11) := box17503_10_gram389_run24Rows.map Grid.ofRows
private theorem box17503_10_gram389_run24_eq : (box17503_10_gram389_run16.bind (run row17503Orientation.signs 4 0x91a2a94191a2a941)) = box17503_10_gram389_run24 := by decide +kernel

private theorem box17503_10_gram389_run : box17503_10_gram388_left.bind (run row17503Orientation.signs 28 0x91a2a94191a2a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8518353a8a98484a1a081) = box17503_10_gram389_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x91a2a94191a2a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8518353a8a98484a1a081 box17503_10_gram389_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x91a2a94191a2a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a285 box17503_10_gram389_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x91a2a94191a2a94191a221a09276a28572a182a021a0a285 box17503_10_gram389_run16_eq (box17503_10_gram389_run24_eq)))

private def box17503_10_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram389_run24 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram389_left : Option (Grid 11) := box17503_10_gram389_leftRows.map Grid.ofRows
private theorem box17503_10_gram389_left_eq : splitChild? row17503Orientation.signs box17503_10_gram389_run24 0 0 1 8 (162490318342379) false = box17503_10_gram389_left := by decide +kernel

private def box17503_10_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram389_run24 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram389_right : Option (Grid 11) := box17503_10_gram389_rightRows.map Grid.ofRows
private theorem box17503_10_gram389_right_eq : splitChild? row17503Orientation.signs box17503_10_gram389_run24 0 0 1 8 (162490318342379) true = box17503_10_gram389_right := by decide +kernel

private def box17503_10_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram389_left.bind (run row17503Orientation.signs 8 0xa21021a99276918497a184a1a081a9418031))).map Grid.toRows)
private def box17503_10_gram390_run0 : Option (Grid 11) := box17503_10_gram390_run0Rows.map Grid.ofRows
private theorem box17503_10_gram390_run0_eq : (box17503_10_gram389_left.bind (run row17503Orientation.signs 8 0xa21021a99276918497a184a1a081a9418031)) = box17503_10_gram390_run0 := by decide +kernel

private def box17503_10_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram390_run0.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_10_gram390_run8 : Option (Grid 11) := box17503_10_gram390_run8Rows.map Grid.ofRows
private theorem box17503_10_gram390_run8_eq : (box17503_10_gram390_run0.bind (run row17503Orientation.signs 1 0xa210)) = box17503_10_gram390_run8 := by decide +kernel

private theorem box17503_10_gram390_run : box17503_10_gram389_left.bind (run row17503Orientation.signs 9 0xa21021a99276918497a184a1a081a9418031) = box17503_10_gram390_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa21021a99276918497a184a1a081a9418031 box17503_10_gram390_run0_eq (box17503_10_gram390_run8_eq)

def box17503_10_gram390 : Tree 11 := .close 9 0xa21021a99276918497a184a1a081a9418031
private theorem box17503_10_gram390_checked : box17503_10_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram389_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram390_run (by decide +kernel)

private def box17503_10_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram389_right.bind (run row17503Orientation.signs 8 0xa21021a99276918497a184a1a081a9418031))).map Grid.toRows)
private def box17503_10_gram391_run0 : Option (Grid 11) := box17503_10_gram391_run0Rows.map Grid.ofRows
private theorem box17503_10_gram391_run0_eq : (box17503_10_gram389_right.bind (run row17503Orientation.signs 8 0xa21021a99276918497a184a1a081a9418031)) = box17503_10_gram391_run0 := by decide +kernel

private def box17503_10_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram391_run0.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_10_gram391_run8 : Option (Grid 11) := box17503_10_gram391_run8Rows.map Grid.ofRows
private theorem box17503_10_gram391_run8_eq : (box17503_10_gram391_run0.bind (run row17503Orientation.signs 1 0xa210)) = box17503_10_gram391_run8 := by decide +kernel

private theorem box17503_10_gram391_run : box17503_10_gram389_right.bind (run row17503Orientation.signs 9 0xa21021a99276918497a184a1a081a9418031) = box17503_10_gram391_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa21021a99276918497a184a1a081a9418031 box17503_10_gram391_run0_eq (box17503_10_gram391_run8_eq)

def box17503_10_gram391 : Tree 11 := .close 9 0xa21021a99276918497a184a1a081a9418031
private theorem box17503_10_gram391_checked : box17503_10_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram389_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram391_run (by decide +kernel)

def box17503_10_gram389 : Tree 11 := .split 28 0x91a2a94191a2a94191a221a09276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8518353a8a98484a1a081 1 8 (162490318342379) box17503_10_gram390 box17503_10_gram391
private theorem box17503_10_gram389_checked : box17503_10_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram388_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram389_run box17503_10_gram389_left_eq box17503_10_gram389_right_eq box17503_10_gram390_checked box17503_10_gram391_checked

private def box17503_10_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram388_right.bind (run row17503Orientation.signs 8 0x4298927692a172a142a19781a28591a2976292a172a182a021a09276a28572a182a021a0a28582a0a285425182a054a1a25151a8a0875183708387a1a98153a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_10_gram392_run0 : Option (Grid 11) := box17503_10_gram392_run0Rows.map Grid.ofRows
private theorem box17503_10_gram392_run0_eq : (box17503_10_gram388_right.bind (run row17503Orientation.signs 8 0x4298927692a172a142a19781a28591a2976292a172a182a021a09276a28572a182a021a0a28582a0a285425182a054a1a25151a8a0875183708387a1a98153a8918487a384a1a381a081)) = box17503_10_gram392_run0 := by decide +kernel

private def box17503_10_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram392_run0.bind (run row17503Orientation.signs 8 0x4298927692a172a142a19781a28591a2976292a172a182a021a09276a28572a182a021a0a28582a0a285425182a054a1a25151a8a08751837083))).map Grid.toRows)
private def box17503_10_gram392_run8 : Option (Grid 11) := box17503_10_gram392_run8Rows.map Grid.ofRows
private theorem box17503_10_gram392_run8_eq : (box17503_10_gram392_run0.bind (run row17503Orientation.signs 8 0x4298927692a172a142a19781a28591a2976292a172a182a021a09276a28572a182a021a0a28582a0a285425182a054a1a25151a8a08751837083)) = box17503_10_gram392_run8 := by decide +kernel

private def box17503_10_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram392_run8.bind (run row17503Orientation.signs 8 0x4298927692a172a142a19781a28591a2976292a172a182a021a09276a28572a182a021a0a28582a0a285))).map Grid.toRows)
private def box17503_10_gram392_run16 : Option (Grid 11) := box17503_10_gram392_run16Rows.map Grid.ofRows
private theorem box17503_10_gram392_run16_eq : (box17503_10_gram392_run8.bind (run row17503Orientation.signs 8 0x4298927692a172a142a19781a28591a2976292a172a182a021a09276a28572a182a021a0a28582a0a285)) = box17503_10_gram392_run16 := by decide +kernel

private def box17503_10_gram392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram392_run16.bind (run row17503Orientation.signs 8 0x4298927692a172a142a19781a28591a2976292a172a182a021a0))).map Grid.toRows)
private def box17503_10_gram392_run24 : Option (Grid 11) := box17503_10_gram392_run24Rows.map Grid.ofRows
private theorem box17503_10_gram392_run24_eq : (box17503_10_gram392_run16.bind (run row17503Orientation.signs 8 0x4298927692a172a142a19781a28591a2976292a172a182a021a0)) = box17503_10_gram392_run24 := by decide +kernel

private def box17503_10_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram392_run24.bind (run row17503Orientation.signs 5 0x4298927692a172a142a1))).map Grid.toRows)
private def box17503_10_gram392_run32 : Option (Grid 11) := box17503_10_gram392_run32Rows.map Grid.ofRows
private theorem box17503_10_gram392_run32_eq : (box17503_10_gram392_run24.bind (run row17503Orientation.signs 5 0x4298927692a172a142a1)) = box17503_10_gram392_run32 := by decide +kernel

private theorem box17503_10_gram392_run : box17503_10_gram388_right.bind (run row17503Orientation.signs 37 0x4298927692a172a142a19781a28591a2976292a172a182a021a09276a28572a182a021a0a28582a0a285425182a054a1a25151a8a0875183708387a1a98153a8918487a384a1a381a081) = box17503_10_gram392_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x4298927692a172a142a19781a28591a2976292a172a182a021a09276a28572a182a021a0a28582a0a285425182a054a1a25151a8a0875183708387a1a98153a8918487a384a1a381a081 box17503_10_gram392_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x4298927692a172a142a19781a28591a2976292a172a182a021a09276a28572a182a021a0a28582a0a285425182a054a1a25151a8a08751837083 box17503_10_gram392_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x4298927692a172a142a19781a28591a2976292a172a182a021a09276a28572a182a021a0a28582a0a285 box17503_10_gram392_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x4298927692a172a142a19781a28591a2976292a172a182a021a0 box17503_10_gram392_run24_eq (box17503_10_gram392_run32_eq))))

def box17503_10_gram392 : Tree 11 := .close 37 0x4298927692a172a142a19781a28591a2976292a172a182a021a09276a28572a182a021a0a28582a0a285425182a054a1a25151a8a0875183708387a1a98153a8918487a384a1a381a081
private theorem box17503_10_gram392_checked : box17503_10_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram388_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram392_run (by decide +kernel)

def box17503_10_gram388 : Tree 11 := .split 3 0xa031a381a371 8 10 (-111268983051704) box17503_10_gram389 box17503_10_gram392
private theorem box17503_10_gram388_checked : box17503_10_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram387_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram388_run box17503_10_gram388_left_eq box17503_10_gram388_right_eq box17503_10_gram389_checked box17503_10_gram392_checked

private def box17503_10_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram387_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_10_gram393_run0 : Option (Grid 11) := box17503_10_gram393_run0Rows.map Grid.ofRows
private theorem box17503_10_gram393_run0_eq : (box17503_10_gram387_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_10_gram393_run0 := by decide +kernel

private theorem box17503_10_gram393_run : box17503_10_gram387_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_10_gram393_run0 :=
  box17503_10_gram393_run0_eq

private def box17503_10_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram393_run0 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram393_left : Option (Grid 11) := box17503_10_gram393_leftRows.map Grid.ofRows
private theorem box17503_10_gram393_left_eq : splitChild? row17503Orientation.signs box17503_10_gram393_run0 0 0 8 10 (-111268983051704) false = box17503_10_gram393_left := by decide +kernel

private def box17503_10_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram393_run0 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram393_right : Option (Grid 11) := box17503_10_gram393_rightRows.map Grid.ofRows
private theorem box17503_10_gram393_right_eq : splitChild? row17503Orientation.signs box17503_10_gram393_run0 0 0 8 10 (-111268983051704) true = box17503_10_gram393_right := by decide +kernel

private def box17503_10_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram393_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_10_gram394_run0 : Option (Grid 11) := box17503_10_gram394_run0Rows.map Grid.ofRows
private theorem box17503_10_gram394_run0_eq : (box17503_10_gram393_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_10_gram394_run0 := by decide +kernel

private theorem box17503_10_gram394_run : box17503_10_gram393_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_10_gram394_run0 :=
  box17503_10_gram394_run0_eq

private def box17503_10_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram394_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram394_left : Option (Grid 11) := box17503_10_gram394_leftRows.map Grid.ofRows
private theorem box17503_10_gram394_left_eq : splitChild? row17503Orientation.signs box17503_10_gram394_run0 0 0 1 8 (162490318342379) false = box17503_10_gram394_left := by decide +kernel

private def box17503_10_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram394_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram394_right : Option (Grid 11) := box17503_10_gram394_rightRows.map Grid.ofRows
private theorem box17503_10_gram394_right_eq : splitChild? row17503Orientation.signs box17503_10_gram394_run0 0 0 1 8 (162490318342379) true = box17503_10_gram394_right := by decide +kernel

private def box17503_10_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram394_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a9809276908497a172a1a9814081a2519031215051a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_10_gram395_run0 : Option (Grid 11) := box17503_10_gram395_run0Rows.map Grid.ofRows
private theorem box17503_10_gram395_run0_eq : (box17503_10_gram394_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a9809276908497a172a1a9814081a2519031215051a850a89384918484a14381a0818031)) = box17503_10_gram395_run0 := by decide +kernel

private def box17503_10_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram395_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a9809276908497a172a1a9814081a25190312150))).map Grid.toRows)
private def box17503_10_gram395_run8 : Option (Grid 11) := box17503_10_gram395_run8Rows.map Grid.ofRows
private theorem box17503_10_gram395_run8_eq : (box17503_10_gram395_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a9809276908497a172a1a9814081a25190312150)) = box17503_10_gram395_run8 := by decide +kernel

private def box17503_10_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram395_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a9809276))).map Grid.toRows)
private def box17503_10_gram395_run16 : Option (Grid 11) := box17503_10_gram395_run16Rows.map Grid.ofRows
private theorem box17503_10_gram395_run16_eq : (box17503_10_gram395_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a9809276)) = box17503_10_gram395_run16 := by decide +kernel

private theorem box17503_10_gram395_run : box17503_10_gram394_left.bind (run row17503Orientation.signs 24 0x809490a2905292a1a25121a0a9809276908497a172a1a9814081a2519031215051a850a89384918484a14381a0818031) = box17503_10_gram395_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a2905292a1a25121a0a9809276908497a172a1a9814081a2519031215051a850a89384918484a14381a0818031 box17503_10_gram395_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a25121a0a9809276908497a172a1a9814081a25190312150 box17503_10_gram395_run8_eq (box17503_10_gram395_run16_eq))

def box17503_10_gram395 : Tree 11 := .close 24 0x809490a2905292a1a25121a0a9809276908497a172a1a9814081a2519031215051a850a89384918484a14381a0818031
private theorem box17503_10_gram395_checked : box17503_10_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram394_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram395_run (by decide +kernel)

private def box17503_10_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram394_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1a25121a09276a251725121a097a175a1a251a98051a8908490a19041512050a8918484a140a1a981a0818031))).map Grid.toRows)
private def box17503_10_gram396_run0 : Option (Grid 11) := box17503_10_gram396_run0Rows.map Grid.ofRows
private theorem box17503_10_gram396_run0_eq : (box17503_10_gram394_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1a25121a09276a251725121a097a175a1a251a98051a8908490a19041512050a8918484a140a1a981a0818031)) = box17503_10_gram396_run0 := by decide +kernel

private def box17503_10_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram396_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a25121a09276a251725121a097a175a1a251a98051a8908490a19041))).map Grid.toRows)
private def box17503_10_gram396_run8 : Option (Grid 11) := box17503_10_gram396_run8Rows.map Grid.ofRows
private theorem box17503_10_gram396_run8_eq : (box17503_10_gram396_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a25121a09276a251725121a097a175a1a251a98051a8908490a19041)) = box17503_10_gram396_run8 := by decide +kernel

private def box17503_10_gram396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram396_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a1a25121a09276a251725121a0))).map Grid.toRows)
private def box17503_10_gram396_run16 : Option (Grid 11) := box17503_10_gram396_run16Rows.map Grid.ofRows
private theorem box17503_10_gram396_run16_eq : (box17503_10_gram396_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a1a25121a09276a251725121a0)) = box17503_10_gram396_run16 := by decide +kernel

private def box17503_10_gram396_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram396_run16.bind (run row17503Orientation.signs 2 0x409890a2))).map Grid.toRows)
private def box17503_10_gram396_run24 : Option (Grid 11) := box17503_10_gram396_run24Rows.map Grid.ofRows
private theorem box17503_10_gram396_run24_eq : (box17503_10_gram396_run16.bind (run row17503Orientation.signs 2 0x409890a2)) = box17503_10_gram396_run24 := by decide +kernel

private theorem box17503_10_gram396_run : box17503_10_gram394_right.bind (run row17503Orientation.signs 26 0x409890a2905292a1a25121a09276a251725121a097a175a1a251a98051a8908490a19041512050a8918484a140a1a981a0818031) = box17503_10_gram396_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x409890a2905292a1a25121a09276a251725121a097a175a1a251a98051a8908490a19041512050a8918484a140a1a981a0818031 box17503_10_gram396_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x409890a2905292a1a25121a09276a251725121a097a175a1a251a98051a8908490a19041 box17503_10_gram396_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x409890a2905292a1a25121a09276a251725121a0 box17503_10_gram396_run16_eq (box17503_10_gram396_run24_eq)))

def box17503_10_gram396 : Tree 11 := .close 26 0x409890a2905292a1a25121a09276a251725121a097a175a1a251a98051a8908490a19041512050a8918484a140a1a981a0818031
private theorem box17503_10_gram396_checked : box17503_10_gram396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram394_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram396_run (by decide +kernel)

def box17503_10_gram394 : Tree 11 := .split 2 0xa031a381 1 8 (162490318342379) box17503_10_gram395 box17503_10_gram396
private theorem box17503_10_gram394_checked : box17503_10_gram394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram393_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram394_run box17503_10_gram394_left_eq box17503_10_gram394_right_eq box17503_10_gram395_checked box17503_10_gram396_checked

private def box17503_10_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram393_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a075a154a1a25151a8938451834381a081a03153a884a1a381))).map Grid.toRows)
private def box17503_10_gram397_run0 : Option (Grid 11) := box17503_10_gram397_run0Rows.map Grid.ofRows
private theorem box17503_10_gram397_run0_eq : (box17503_10_gram393_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a075a154a1a25151a8938451834381a081a03153a884a1a381)) = box17503_10_gram397_run0 := by decide +kernel

private def box17503_10_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram397_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a075a154a1a25151a8))).map Grid.toRows)
private def box17503_10_gram397_run8 : Option (Grid 11) := box17503_10_gram397_run8Rows.map Grid.ofRows
private theorem box17503_10_gram397_run8_eq : (box17503_10_gram397_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a075a154a1a25151a8)) = box17503_10_gram397_run8 := by decide +kernel

private def box17503_10_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram397_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_10_gram397_run16 : Option (Grid 11) := box17503_10_gram397_run16Rows.map Grid.ofRows
private theorem box17503_10_gram397_run16_eq : (box17503_10_gram397_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_10_gram397_run16 := by decide +kernel

private def box17503_10_gram397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram397_run16.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_10_gram397_run24 : Option (Grid 11) := box17503_10_gram397_run24Rows.map Grid.ofRows
private theorem box17503_10_gram397_run24_eq : (box17503_10_gram397_run16.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_10_gram397_run24 := by decide +kernel

private theorem box17503_10_gram397_run : box17503_10_gram393_right.bind (run row17503Orientation.signs 26 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a075a154a1a25151a8938451834381a081a03153a884a1a381) = box17503_10_gram397_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a075a154a1a25151a8938451834381a081a03153a884a1a381 box17503_10_gram397_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a075a154a1a25151a8 box17503_10_gram397_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a28582a0 box17503_10_gram397_run16_eq (box17503_10_gram397_run24_eq)))

private def box17503_10_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram397_run24 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram397_left : Option (Grid 11) := box17503_10_gram397_leftRows.map Grid.ofRows
private theorem box17503_10_gram397_left_eq : splitChild? row17503Orientation.signs box17503_10_gram397_run24 0 0 1 8 (162490318342379) false = box17503_10_gram397_left := by decide +kernel

private def box17503_10_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram397_run24 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram397_right : Option (Grid 11) := box17503_10_gram397_rightRows.map Grid.ofRows
private theorem box17503_10_gram397_right_eq : splitChild? row17503Orientation.signs box17503_10_gram397_run24 0 0 1 8 (162490318342379) true = box17503_10_gram397_right := by decide +kernel

private def box17503_10_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram397_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918484a1))).map Grid.toRows)
private def box17503_10_gram398_run0 : Option (Grid 11) := box17503_10_gram398_run0Rows.map Grid.ofRows
private theorem box17503_10_gram398_run0_eq : (box17503_10_gram397_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918484a1)) = box17503_10_gram398_run0 := by decide +kernel

private theorem box17503_10_gram398_run : box17503_10_gram397_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918484a1) = box17503_10_gram398_run0 :=
  box17503_10_gram398_run0_eq

def box17503_10_gram398 : Tree 11 := .close 8 0x927697a192a1a981725121a0918484a1
private theorem box17503_10_gram398_checked : box17503_10_gram398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram397_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram398_run (by decide +kernel)

private def box17503_10_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram397_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a980a92072969276a28592859084954391a2905254a192a1a9819381438140817251903182a021a053a891a851a850a89184954384a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram399_run0 : Option (Grid 11) := box17503_10_gram399_run0Rows.map Grid.ofRows
private theorem box17503_10_gram399_run0_eq : (box17503_10_gram397_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a980a92072969276a28592859084954391a2905254a192a1a9819381438140817251903182a021a053a891a851a850a89184954384a1a381a0818031)) = box17503_10_gram399_run0 := by decide +kernel

private def box17503_10_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram399_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a980a92072969276a28592859084954391a2905254a192a1a9819381438140817251903182a021a053a891a8))).map Grid.toRows)
private def box17503_10_gram399_run8 : Option (Grid 11) := box17503_10_gram399_run8Rows.map Grid.ofRows
private theorem box17503_10_gram399_run8_eq : (box17503_10_gram399_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a980a92072969276a28592859084954391a2905254a192a1a9819381438140817251903182a021a053a891a8)) = box17503_10_gram399_run8 := by decide +kernel

private def box17503_10_gram399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram399_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a980a92072969276a28592859084954391a2905254a192a1a9819381))).map Grid.toRows)
private def box17503_10_gram399_run16 : Option (Grid 11) := box17503_10_gram399_run16Rows.map Grid.ofRows
private theorem box17503_10_gram399_run16_eq : (box17503_10_gram399_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a980a92072969276a28592859084954391a2905254a192a1a9819381)) = box17503_10_gram399_run16 := by decide +kernel

private def box17503_10_gram399_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram399_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a980a92072969276a2859285))).map Grid.toRows)
private def box17503_10_gram399_run24 : Option (Grid 11) := box17503_10_gram399_run24Rows.map Grid.ofRows
private theorem box17503_10_gram399_run24_eq : (box17503_10_gram399_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a980a92072969276a2859285)) = box17503_10_gram399_run24 := by decide +kernel

private def box17503_10_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram399_run24.bind (run row17503Orientation.signs 4 0x976297a192a172a1))).map Grid.toRows)
private def box17503_10_gram399_run32 : Option (Grid 11) := box17503_10_gram399_run32Rows.map Grid.ofRows
private theorem box17503_10_gram399_run32_eq : (box17503_10_gram399_run24.bind (run row17503Orientation.signs 4 0x976297a192a172a1)) = box17503_10_gram399_run32 := by decide +kernel

private theorem box17503_10_gram399_run : box17503_10_gram397_right.bind (run row17503Orientation.signs 36 0x976297a192a172a1a92121a0a980a92072969276a28592859084954391a2905254a192a1a9819381438140817251903182a021a053a891a851a850a89184954384a1a381a0818031) = box17503_10_gram399_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x976297a192a172a1a92121a0a980a92072969276a28592859084954391a2905254a192a1a9819381438140817251903182a021a053a891a851a850a89184954384a1a381a0818031 box17503_10_gram399_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x976297a192a172a1a92121a0a980a92072969276a28592859084954391a2905254a192a1a9819381438140817251903182a021a053a891a8 box17503_10_gram399_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x976297a192a172a1a92121a0a980a92072969276a28592859084954391a2905254a192a1a9819381 box17503_10_gram399_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x976297a192a172a1a92121a0a980a92072969276a2859285 box17503_10_gram399_run24_eq (box17503_10_gram399_run32_eq))))

def box17503_10_gram399 : Tree 11 := .close 36 0x976297a192a172a1a92121a0a980a92072969276a28592859084954391a2905254a192a1a9819381438140817251903182a021a053a891a851a850a89184954384a1a381a0818031
private theorem box17503_10_gram399_checked : box17503_10_gram399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram397_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram399_run (by decide +kernel)

def box17503_10_gram397 : Tree 11 := .split 26 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a075a154a1a25151a8938451834381a081a03153a884a1a381 1 8 (162490318342379) box17503_10_gram398 box17503_10_gram399
private theorem box17503_10_gram397_checked : box17503_10_gram397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram393_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram397_run box17503_10_gram397_left_eq box17503_10_gram397_right_eq box17503_10_gram398_checked box17503_10_gram399_checked

def box17503_10_gram393 : Tree 11 := .split 1 0x51a4 8 10 (-111268983051704) box17503_10_gram394 box17503_10_gram397
private theorem box17503_10_gram393_checked : box17503_10_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram387_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram393_run box17503_10_gram393_left_eq box17503_10_gram393_right_eq box17503_10_gram394_checked box17503_10_gram397_checked

def box17503_10_gram387 : Tree 11 := .split 1 0x8031 1 10 (86218335450390) box17503_10_gram388 box17503_10_gram393
private theorem box17503_10_gram387_checked : box17503_10_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram386_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram387_run box17503_10_gram387_left_eq box17503_10_gram387_right_eq box17503_10_gram388_checked box17503_10_gram393_checked

private def box17503_10_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram386_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_10_gram400_run0 : Option (Grid 11) := box17503_10_gram400_run0Rows.map Grid.ofRows
private theorem box17503_10_gram400_run0_eq : (box17503_10_gram386_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram400_run0 := by decide +kernel

private theorem box17503_10_gram400_run : box17503_10_gram386_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram400_run0 :=
  box17503_10_gram400_run0_eq

private def box17503_10_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram400_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram400_left : Option (Grid 11) := box17503_10_gram400_leftRows.map Grid.ofRows
private theorem box17503_10_gram400_left_eq : splitChild? row17503Orientation.signs box17503_10_gram400_run0 0 0 1 10 (86218335450390) false = box17503_10_gram400_left := by decide +kernel

private def box17503_10_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram400_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram400_right : Option (Grid 11) := box17503_10_gram400_rightRows.map Grid.ofRows
private theorem box17503_10_gram400_right_eq : splitChild? row17503Orientation.signs box17503_10_gram400_run0 0 0 1 10 (86218335450390) true = box17503_10_gram400_right := by decide +kernel

private theorem box17503_10_gram401_run : box17503_10_gram400_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram400_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram400_left

private def box17503_10_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram400_left 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram401_left : Option (Grid 11) := box17503_10_gram401_leftRows.map Grid.ofRows
private theorem box17503_10_gram401_left_eq : splitChild? row17503Orientation.signs box17503_10_gram400_left 0 0 8 10 (-111268983051704) false = box17503_10_gram401_left := by decide +kernel

private def box17503_10_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram400_left 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram401_right : Option (Grid 11) := box17503_10_gram401_rightRows.map Grid.ofRows
private theorem box17503_10_gram401_right_eq : splitChild? row17503Orientation.signs box17503_10_gram400_left 0 0 8 10 (-111268983051704) true = box17503_10_gram401_right := by decide +kernel

private def box17503_10_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram401_left.bind (run row17503Orientation.signs 8 0xa041403197a14381a94191a8a28584a1))).map Grid.toRows)
private def box17503_10_gram402_run0 : Option (Grid 11) := box17503_10_gram402_run0Rows.map Grid.ofRows
private theorem box17503_10_gram402_run0_eq : (box17503_10_gram401_left.bind (run row17503Orientation.signs 8 0xa041403197a14381a94191a8a28584a1)) = box17503_10_gram402_run0 := by decide +kernel

private theorem box17503_10_gram402_run : box17503_10_gram401_left.bind (run row17503Orientation.signs 8 0xa041403197a14381a94191a8a28584a1) = box17503_10_gram402_run0 :=
  box17503_10_gram402_run0_eq

private def box17503_10_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram402_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram402_left : Option (Grid 11) := box17503_10_gram402_leftRows.map Grid.ofRows
private theorem box17503_10_gram402_left_eq : splitChild? row17503Orientation.signs box17503_10_gram402_run0 0 0 1 8 (186794272551659) false = box17503_10_gram402_left := by decide +kernel

private def box17503_10_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram402_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram402_right : Option (Grid 11) := box17503_10_gram402_rightRows.map Grid.ofRows
private theorem box17503_10_gram402_right_eq : splitChild? row17503Orientation.signs box17503_10_gram402_run0 0 0 1 8 (186794272551659) true = box17503_10_gram402_right := by decide +kernel

private def box17503_10_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram402_left.bind (run row17503Orientation.signs 8 0x321021a99276329492a142a1a251725121a042987296927692a1a2517251425182a021a082a575a154a1a25151a843812150512051a850a884a19381a0818031))).map Grid.toRows)
private def box17503_10_gram403_run0 : Option (Grid 11) := box17503_10_gram403_run0Rows.map Grid.ofRows
private theorem box17503_10_gram403_run0_eq : (box17503_10_gram402_left.bind (run row17503Orientation.signs 8 0x321021a99276329492a142a1a251725121a042987296927692a1a2517251425182a021a082a575a154a1a25151a843812150512051a850a884a19381a0818031)) = box17503_10_gram403_run0 := by decide +kernel

private def box17503_10_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram403_run0.bind (run row17503Orientation.signs 8 0x321021a99276329492a142a1a251725121a042987296927692a1a2517251425182a021a082a575a154a1a25151a84381))).map Grid.toRows)
private def box17503_10_gram403_run8 : Option (Grid 11) := box17503_10_gram403_run8Rows.map Grid.ofRows
private theorem box17503_10_gram403_run8_eq : (box17503_10_gram403_run0.bind (run row17503Orientation.signs 8 0x321021a99276329492a142a1a251725121a042987296927692a1a2517251425182a021a082a575a154a1a25151a84381)) = box17503_10_gram403_run8 := by decide +kernel

private def box17503_10_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram403_run8.bind (run row17503Orientation.signs 8 0x321021a99276329492a142a1a251725121a042987296927692a1a25172514251))).map Grid.toRows)
private def box17503_10_gram403_run16 : Option (Grid 11) := box17503_10_gram403_run16Rows.map Grid.ofRows
private theorem box17503_10_gram403_run16_eq : (box17503_10_gram403_run8.bind (run row17503Orientation.signs 8 0x321021a99276329492a142a1a251725121a042987296927692a1a25172514251)) = box17503_10_gram403_run16 := by decide +kernel

private def box17503_10_gram403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram403_run16.bind (run row17503Orientation.signs 8 0x321021a99276329492a142a1a2517251))).map Grid.toRows)
private def box17503_10_gram403_run24 : Option (Grid 11) := box17503_10_gram403_run24Rows.map Grid.ofRows
private theorem box17503_10_gram403_run24_eq : (box17503_10_gram403_run16.bind (run row17503Orientation.signs 8 0x321021a99276329492a142a1a2517251)) = box17503_10_gram403_run24 := by decide +kernel

private theorem box17503_10_gram403_run : box17503_10_gram402_left.bind (run row17503Orientation.signs 32 0x321021a99276329492a142a1a251725121a042987296927692a1a2517251425182a021a082a575a154a1a25151a843812150512051a850a884a19381a0818031) = box17503_10_gram403_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321021a99276329492a142a1a251725121a042987296927692a1a2517251425182a021a082a575a154a1a25151a843812150512051a850a884a19381a0818031 box17503_10_gram403_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321021a99276329492a142a1a251725121a042987296927692a1a2517251425182a021a082a575a154a1a25151a84381 box17503_10_gram403_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321021a99276329492a142a1a251725121a042987296927692a1a25172514251 box17503_10_gram403_run16_eq (box17503_10_gram403_run24_eq)))

def box17503_10_gram403 : Tree 11 := .close 32 0x321021a99276329492a142a1a251725121a042987296927692a1a2517251425182a021a082a575a154a1a25151a843812150512051a850a884a19381a0818031
private theorem box17503_10_gram403_checked : box17503_10_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram402_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram403_run (by decide +kernel)

private def box17503_10_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram402_right.bind (run row17503Orientation.signs 8 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210729692a1a25142a021a075a1a25121a051a85198954354a1a341a04140315198954397a154a193814381a941512053a891a851a850a884a1a381a08184318031))).map Grid.toRows)
private def box17503_10_gram404_run0 : Option (Grid 11) := box17503_10_gram404_run0Rows.map Grid.ofRows
private theorem box17503_10_gram404_run0_eq : (box17503_10_gram402_right.bind (run row17503Orientation.signs 8 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210729692a1a25142a021a075a1a25121a051a85198954354a1a341a04140315198954397a154a193814381a941512053a891a851a850a884a1a381a08184318031)) = box17503_10_gram404_run0 := by decide +kernel

private def box17503_10_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram404_run0.bind (run row17503Orientation.signs 8 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210729692a1a25142a021a075a1a25121a051a85198954354a1a341a04140315198954397a154a193814381a941512053a8))).map Grid.toRows)
private def box17503_10_gram404_run8 : Option (Grid 11) := box17503_10_gram404_run8Rows.map Grid.ofRows
private theorem box17503_10_gram404_run8_eq : (box17503_10_gram404_run0.bind (run row17503Orientation.signs 8 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210729692a1a25142a021a075a1a25121a051a85198954354a1a341a04140315198954397a154a193814381a941512053a8)) = box17503_10_gram404_run8 := by decide +kernel

private def box17503_10_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram404_run8.bind (run row17503Orientation.signs 8 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210729692a1a25142a021a075a1a25121a051a85198954354a1a341a04140315198))).map Grid.toRows)
private def box17503_10_gram404_run16 : Option (Grid 11) := box17503_10_gram404_run16Rows.map Grid.ofRows
private theorem box17503_10_gram404_run16_eq : (box17503_10_gram404_run8.bind (run row17503Orientation.signs 8 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210729692a1a25142a021a075a1a25121a051a85198954354a1a341a04140315198)) = box17503_10_gram404_run16 := by decide +kernel

private def box17503_10_gram404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram404_run16.bind (run row17503Orientation.signs 8 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210729692a1a25142a021a075a1a25121a0))).map Grid.toRows)
private def box17503_10_gram404_run24 : Option (Grid 11) := box17503_10_gram404_run24Rows.map Grid.ofRows
private theorem box17503_10_gram404_run24_eq : (box17503_10_gram404_run16.bind (run row17503Orientation.signs 8 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210729692a1a25142a021a075a1a25121a0)) = box17503_10_gram404_run24 := by decide +kernel

private def box17503_10_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram404_run24.bind (run row17503Orientation.signs 8 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210))).map Grid.toRows)
private def box17503_10_gram404_run32 : Option (Grid 11) := box17503_10_gram404_run32Rows.map Grid.ofRows
private theorem box17503_10_gram404_run32_eq : (box17503_10_gram404_run24.bind (run row17503Orientation.signs 8 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210)) = box17503_10_gram404_run32 := by decide +kernel

private def box17503_10_gram404_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram404_run32.bind (run row17503Orientation.signs 8 0x934242a1a25121305120321021a932a84298927682a5))).map Grid.toRows)
private def box17503_10_gram404_run40 : Option (Grid 11) := box17503_10_gram404_run40Rows.map Grid.ofRows
private theorem box17503_10_gram404_run40_eq : (box17503_10_gram404_run32.bind (run row17503Orientation.signs 8 0x934242a1a25121305120321021a932a84298927682a5)) = box17503_10_gram404_run40 := by decide +kernel

private def box17503_10_gram404_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram404_run40.bind (run row17503Orientation.signs 3 0x934242a1a251))).map Grid.toRows)
private def box17503_10_gram404_run48 : Option (Grid 11) := box17503_10_gram404_run48Rows.map Grid.ofRows
private theorem box17503_10_gram404_run48_eq : (box17503_10_gram404_run40.bind (run row17503Orientation.signs 3 0x934242a1a251)) = box17503_10_gram404_run48 := by decide +kernel

private theorem box17503_10_gram404_run : box17503_10_gram402_right.bind (run row17503Orientation.signs 51 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210729692a1a25142a021a075a1a25121a051a85198954354a1a341a04140315198954397a154a193814381a941512053a891a851a850a884a1a381a08184318031) = box17503_10_gram404_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210729692a1a25142a021a075a1a25121a051a85198954354a1a341a04140315198954397a154a193814381a941512053a891a851a850a884a1a381a08184318031 box17503_10_gram404_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210729692a1a25142a021a075a1a25121a051a85198954354a1a341a04140315198954397a154a193814381a941512053a8 box17503_10_gram404_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210729692a1a25142a021a075a1a25121a051a85198954354a1a341a04140315198 box17503_10_gram404_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210729692a1a25142a021a075a1a25121a0 box17503_10_gram404_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210 box17503_10_gram404_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x934242a1a25121305120321021a932a84298927682a5 box17503_10_gram404_run40_eq (box17503_10_gram404_run48_eq))))))

def box17503_10_gram404 : Tree 11 := .close 51 0x934242a1a25121305120321021a932a84298927682a5a28592a1a271a2517251823121a03210729692a1a25142a021a075a1a25121a051a85198954354a1a341a04140315198954397a154a193814381a941512053a891a851a850a884a1a381a08184318031
private theorem box17503_10_gram404_checked : box17503_10_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram402_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram404_run (by decide +kernel)

def box17503_10_gram402 : Tree 11 := .split 8 0xa041403197a14381a94191a8a28584a1 1 8 (186794272551659) box17503_10_gram403 box17503_10_gram404
private theorem box17503_10_gram402_checked : box17503_10_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram401_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram402_run box17503_10_gram402_left_eq box17503_10_gram402_right_eq box17503_10_gram403_checked box17503_10_gram404_checked

private def box17503_10_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram401_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_10_gram405_run0 : Option (Grid 11) := box17503_10_gram405_run0Rows.map Grid.ofRows
private theorem box17503_10_gram405_run0_eq : (box17503_10_gram401_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_10_gram405_run0 := by decide +kernel

private theorem box17503_10_gram405_run : box17503_10_gram401_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_10_gram405_run0 :=
  box17503_10_gram405_run0_eq

private def box17503_10_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram405_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram405_left : Option (Grid 11) := box17503_10_gram405_leftRows.map Grid.ofRows
private theorem box17503_10_gram405_left_eq : splitChild? row17503Orientation.signs box17503_10_gram405_run0 0 0 1 8 (186794272551659) false = box17503_10_gram405_left := by decide +kernel

private def box17503_10_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram405_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram405_right : Option (Grid 11) := box17503_10_gram405_rightRows.map Grid.ofRows
private theorem box17503_10_gram405_right_eq : splitChild? row17503Orientation.signs box17503_10_gram405_run0 0 0 1 8 (186794272551659) true = box17503_10_gram405_right := by decide +kernel

private def box17503_10_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram405_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9419031512050a89384918484a1a0818031))).map Grid.toRows)
private def box17503_10_gram406_run0 : Option (Grid 11) := box17503_10_gram406_run0Rows.map Grid.ofRows
private theorem box17503_10_gram406_run0_eq : (box17503_10_gram405_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9419031512050a89384918484a1a0818031)) = box17503_10_gram406_run0 := by decide +kernel

private def box17503_10_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram406_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a1a941))).map Grid.toRows)
private def box17503_10_gram406_run8 : Option (Grid 11) := box17503_10_gram406_run8Rows.map Grid.ofRows
private theorem box17503_10_gram406_run8_eq : (box17503_10_gram406_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a1a941)) = box17503_10_gram406_run8 := by decide +kernel

private def box17503_10_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram406_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a285725182a021a0))).map Grid.toRows)
private def box17503_10_gram406_run16 : Option (Grid 11) := box17503_10_gram406_run16Rows.map Grid.ofRows
private theorem box17503_10_gram406_run16_eq : (box17503_10_gram406_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a285725182a021a0)) = box17503_10_gram406_run16 := by decide +kernel

private theorem box17503_10_gram406_run : box17503_10_gram405_left.bind (run row17503Orientation.signs 23 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9419031512050a89384918484a1a0818031) = box17503_10_gram406_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9419031512050a89384918484a1a0818031 box17503_10_gram406_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a1a941 box17503_10_gram406_run8_eq (box17503_10_gram406_run16_eq))

def box17503_10_gram406 : Tree 11 := .close 23 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9419031512050a89384918484a1a0818031
private theorem box17503_10_gram406_checked : box17503_10_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram405_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram406_run (by decide +kernel)

private def box17503_10_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram405_right.bind (run row17503Orientation.signs 8 0x20848254849342934392934293804210321021a940989276905292a142a1a2517251502121a09276a2517251425121a09084954375a154a1a25151a8938497a14381a941904140312150512053a891a851a850a884a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram407_run0 : Option (Grid 11) := box17503_10_gram407_run0Rows.map Grid.ofRows
private theorem box17503_10_gram407_run0_eq : (box17503_10_gram405_right.bind (run row17503Orientation.signs 8 0x20848254849342934392934293804210321021a940989276905292a142a1a2517251502121a09276a2517251425121a09084954375a154a1a25151a8938497a14381a941904140312150512053a891a851a850a884a140a1a3814381a0818031)) = box17503_10_gram407_run0 := by decide +kernel

private def box17503_10_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram407_run0.bind (run row17503Orientation.signs 8 0x20848254849342934392934293804210321021a940989276905292a142a1a2517251502121a09276a2517251425121a09084954375a154a1a25151a8938497a14381a941904140312150512053a891a8))).map Grid.toRows)
private def box17503_10_gram407_run8 : Option (Grid 11) := box17503_10_gram407_run8Rows.map Grid.ofRows
private theorem box17503_10_gram407_run8_eq : (box17503_10_gram407_run0.bind (run row17503Orientation.signs 8 0x20848254849342934392934293804210321021a940989276905292a142a1a2517251502121a09276a2517251425121a09084954375a154a1a25151a8938497a14381a941904140312150512053a891a8)) = box17503_10_gram407_run8 := by decide +kernel

private def box17503_10_gram407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram407_run8.bind (run row17503Orientation.signs 8 0x20848254849342934392934293804210321021a940989276905292a142a1a2517251502121a09276a2517251425121a09084954375a154a1a25151a8938497a1))).map Grid.toRows)
private def box17503_10_gram407_run16 : Option (Grid 11) := box17503_10_gram407_run16Rows.map Grid.ofRows
private theorem box17503_10_gram407_run16_eq : (box17503_10_gram407_run8.bind (run row17503Orientation.signs 8 0x20848254849342934392934293804210321021a940989276905292a142a1a2517251502121a09276a2517251425121a09084954375a154a1a25151a8938497a1)) = box17503_10_gram407_run16 := by decide +kernel

private def box17503_10_gram407_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram407_run16.bind (run row17503Orientation.signs 8 0x20848254849342934392934293804210321021a940989276905292a142a1a2517251502121a09276a2517251425121a0))).map Grid.toRows)
private def box17503_10_gram407_run24 : Option (Grid 11) := box17503_10_gram407_run24Rows.map Grid.ofRows
private theorem box17503_10_gram407_run24_eq : (box17503_10_gram407_run16.bind (run row17503Orientation.signs 8 0x20848254849342934392934293804210321021a940989276905292a142a1a2517251502121a09276a2517251425121a0)) = box17503_10_gram407_run24 := by decide +kernel

private def box17503_10_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram407_run24.bind (run row17503Orientation.signs 8 0x20848254849342934392934293804210321021a940989276905292a142a1a251))).map Grid.toRows)
private def box17503_10_gram407_run32 : Option (Grid 11) := box17503_10_gram407_run32Rows.map Grid.ofRows
private theorem box17503_10_gram407_run32_eq : (box17503_10_gram407_run24.bind (run row17503Orientation.signs 8 0x20848254849342934392934293804210321021a940989276905292a142a1a251)) = box17503_10_gram407_run32 := by decide +kernel

private def box17503_10_gram407_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram407_run32.bind (run row17503Orientation.signs 8 0x20848254849342934392934293804210))).map Grid.toRows)
private def box17503_10_gram407_run40 : Option (Grid 11) := box17503_10_gram407_run40Rows.map Grid.ofRows
private theorem box17503_10_gram407_run40_eq : (box17503_10_gram407_run32.bind (run row17503Orientation.signs 8 0x20848254849342934392934293804210)) = box17503_10_gram407_run40 := by decide +kernel

private theorem box17503_10_gram407_run : box17503_10_gram405_right.bind (run row17503Orientation.signs 48 0x20848254849342934392934293804210321021a940989276905292a142a1a2517251502121a09276a2517251425121a09084954375a154a1a25151a8938497a14381a941904140312150512053a891a851a850a884a140a1a3814381a0818031) = box17503_10_gram407_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x20848254849342934392934293804210321021a940989276905292a142a1a2517251502121a09276a2517251425121a09084954375a154a1a25151a8938497a14381a941904140312150512053a891a851a850a884a140a1a3814381a0818031 box17503_10_gram407_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x20848254849342934392934293804210321021a940989276905292a142a1a2517251502121a09276a2517251425121a09084954375a154a1a25151a8938497a14381a941904140312150512053a891a8 box17503_10_gram407_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x20848254849342934392934293804210321021a940989276905292a142a1a2517251502121a09276a2517251425121a09084954375a154a1a25151a8938497a1 box17503_10_gram407_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x20848254849342934392934293804210321021a940989276905292a142a1a2517251502121a09276a2517251425121a0 box17503_10_gram407_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x20848254849342934392934293804210321021a940989276905292a142a1a251 box17503_10_gram407_run32_eq (box17503_10_gram407_run40_eq)))))

def box17503_10_gram407 : Tree 11 := .close 48 0x20848254849342934392934293804210321021a940989276905292a142a1a2517251502121a09276a2517251425121a09084954375a154a1a25151a8938497a14381a941904140312150512053a891a851a850a884a140a1a3814381a0818031
private theorem box17503_10_gram407_checked : box17503_10_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram405_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram407_run (by decide +kernel)

def box17503_10_gram405 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (186794272551659) box17503_10_gram406 box17503_10_gram407
private theorem box17503_10_gram405_checked : box17503_10_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram401_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram405_run box17503_10_gram405_left_eq box17503_10_gram405_right_eq box17503_10_gram406_checked box17503_10_gram407_checked

def box17503_10_gram401 : Tree 11 := .split 0 0x0 8 10 (-111268983051704) box17503_10_gram402 box17503_10_gram405
private theorem box17503_10_gram401_checked : box17503_10_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram400_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram401_run box17503_10_gram401_left_eq box17503_10_gram401_right_eq box17503_10_gram402_checked box17503_10_gram405_checked

private def box17503_10_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram400_right.bind (run row17503Orientation.signs 7 0xa04190414031438191a451a484a1))).map Grid.toRows)
private def box17503_10_gram408_run0 : Option (Grid 11) := box17503_10_gram408_run0Rows.map Grid.ofRows
private theorem box17503_10_gram408_run0_eq : (box17503_10_gram400_right.bind (run row17503Orientation.signs 7 0xa04190414031438191a451a484a1)) = box17503_10_gram408_run0 := by decide +kernel

private theorem box17503_10_gram408_run : box17503_10_gram400_right.bind (run row17503Orientation.signs 7 0xa04190414031438191a451a484a1) = box17503_10_gram408_run0 :=
  box17503_10_gram408_run0_eq

private def box17503_10_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram408_run0 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram408_left : Option (Grid 11) := box17503_10_gram408_leftRows.map Grid.ofRows
private theorem box17503_10_gram408_left_eq : splitChild? row17503Orientation.signs box17503_10_gram408_run0 0 0 8 10 (-111268983051704) false = box17503_10_gram408_left := by decide +kernel

private def box17503_10_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram408_run0 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram408_right : Option (Grid 11) := box17503_10_gram408_rightRows.map Grid.ofRows
private theorem box17503_10_gram408_right_eq : splitChild? row17503Orientation.signs box17503_10_gram408_run0 0 0 8 10 (-111268983051704) true = box17503_10_gram408_right := by decide +kernel

private def box17503_10_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram408_left.bind (run row17503Orientation.signs 5 0x97a1a94191a8a28584a1))).map Grid.toRows)
private def box17503_10_gram409_run0 : Option (Grid 11) := box17503_10_gram409_run0Rows.map Grid.ofRows
private theorem box17503_10_gram409_run0_eq : (box17503_10_gram408_left.bind (run row17503Orientation.signs 5 0x97a1a94191a8a28584a1)) = box17503_10_gram409_run0 := by decide +kernel

private theorem box17503_10_gram409_run : box17503_10_gram408_left.bind (run row17503Orientation.signs 5 0x97a1a94191a8a28584a1) = box17503_10_gram409_run0 :=
  box17503_10_gram409_run0_eq

private def box17503_10_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram409_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram409_left : Option (Grid 11) := box17503_10_gram409_leftRows.map Grid.ofRows
private theorem box17503_10_gram409_left_eq : splitChild? row17503Orientation.signs box17503_10_gram409_run0 0 0 1 8 (186794272551659) false = box17503_10_gram409_left := by decide +kernel

private def box17503_10_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram409_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram409_right : Option (Grid 11) := box17503_10_gram409_rightRows.map Grid.ofRows
private theorem box17503_10_gram409_right_eq : splitChild? row17503Orientation.signs box17503_10_gram409_run0 0 0 1 8 (186794272551659) true = box17503_10_gram409_right := by decide +kernel

private def box17503_10_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram409_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a1a081a041403153a851a8a381938143818031))).map Grid.toRows)
private def box17503_10_gram410_run0 : Option (Grid 11) := box17503_10_gram410_run0Rows.map Grid.ofRows
private theorem box17503_10_gram410_run0_eq : (box17503_10_gram409_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a1a081a041403153a851a8a381938143818031)) = box17503_10_gram410_run0 := by decide +kernel

private def box17503_10_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram410_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a1a081))).map Grid.toRows)
private def box17503_10_gram410_run8 : Option (Grid 11) := box17503_10_gram410_run8Rows.map Grid.ofRows
private theorem box17503_10_gram410_run8_eq : (box17503_10_gram410_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a1a081)) = box17503_10_gram410_run8 := by decide +kernel

private def box17503_10_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram410_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a075a1a25151a851989543))).map Grid.toRows)
private def box17503_10_gram410_run16 : Option (Grid 11) := box17503_10_gram410_run16Rows.map Grid.ofRows
private theorem box17503_10_gram410_run16_eq : (box17503_10_gram410_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a075a1a25151a851989543)) = box17503_10_gram410_run16 := by decide +kernel

private def box17503_10_gram410_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram410_run16.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251))).map Grid.toRows)
private def box17503_10_gram410_run24 : Option (Grid 11) := box17503_10_gram410_run24Rows.map Grid.ofRows
private theorem box17503_10_gram410_run24_eq : (box17503_10_gram410_run16.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251)) = box17503_10_gram410_run24 := by decide +kernel

private theorem box17503_10_gram410_run : box17503_10_gram409_left.bind (run row17503Orientation.signs 29 0xa25121a0a25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a1a081a041403153a851a8a381938143818031) = box17503_10_gram410_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa25121a0a25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a1a081a041403153a851a8a381938143818031 box17503_10_gram410_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa25121a0a25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a1a081 box17503_10_gram410_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa25121a0a25121a0a25121a0a25121a075a1a25151a851989543 box17503_10_gram410_run16_eq (box17503_10_gram410_run24_eq)))

private def box17503_10_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram410_run24 0 0 1 10 (92480997350718) false).map Grid.toRows)
private def box17503_10_gram410_left : Option (Grid 11) := box17503_10_gram410_leftRows.map Grid.ofRows
private theorem box17503_10_gram410_left_eq : splitChild? row17503Orientation.signs box17503_10_gram410_run24 0 0 1 10 (92480997350718) false = box17503_10_gram410_left := by decide +kernel

private def box17503_10_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram410_run24 0 0 1 10 (92480997350718) true).map Grid.toRows)
private def box17503_10_gram410_right : Option (Grid 11) := box17503_10_gram410_rightRows.map Grid.ofRows
private theorem box17503_10_gram410_right_eq : splitChild? row17503Orientation.signs box17503_10_gram410_run24 0 0 1 10 (92480997350718) true = box17503_10_gram410_right := by decide +kernel

private def box17503_10_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram410_left.bind (run row17503Orientation.signs 8 0xa21021a9a29772969276976292a1a251725121a051a87296927697a175a192a1a081a2517251a94121a0))).map Grid.toRows)
private def box17503_10_gram411_run0 : Option (Grid 11) := box17503_10_gram411_run0Rows.map Grid.ofRows
private theorem box17503_10_gram411_run0_eq : (box17503_10_gram410_left.bind (run row17503Orientation.signs 8 0xa21021a9a29772969276976292a1a251725121a051a87296927697a175a192a1a081a2517251a94121a0)) = box17503_10_gram411_run0 := by decide +kernel

private def box17503_10_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram411_run0.bind (run row17503Orientation.signs 8 0xa21021a9a29772969276976292a1a251725121a051a872969276))).map Grid.toRows)
private def box17503_10_gram411_run8 : Option (Grid 11) := box17503_10_gram411_run8Rows.map Grid.ofRows
private theorem box17503_10_gram411_run8_eq : (box17503_10_gram411_run0.bind (run row17503Orientation.signs 8 0xa21021a9a29772969276976292a1a251725121a051a872969276)) = box17503_10_gram411_run8 := by decide +kernel

private def box17503_10_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram411_run8.bind (run row17503Orientation.signs 5 0xa21021a9a29772969276))).map Grid.toRows)
private def box17503_10_gram411_run16 : Option (Grid 11) := box17503_10_gram411_run16Rows.map Grid.ofRows
private theorem box17503_10_gram411_run16_eq : (box17503_10_gram411_run8.bind (run row17503Orientation.signs 5 0xa21021a9a29772969276)) = box17503_10_gram411_run16 := by decide +kernel

private theorem box17503_10_gram411_run : box17503_10_gram410_left.bind (run row17503Orientation.signs 21 0xa21021a9a29772969276976292a1a251725121a051a87296927697a175a192a1a081a2517251a94121a0) = box17503_10_gram411_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a9a29772969276976292a1a251725121a051a87296927697a175a192a1a081a2517251a94121a0 box17503_10_gram411_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a9a29772969276976292a1a251725121a051a872969276 box17503_10_gram411_run8_eq (box17503_10_gram411_run16_eq))

def box17503_10_gram411 : Tree 11 := .close 21 0xa21021a9a29772969276976292a1a251725121a051a87296927697a175a192a1a081a2517251a94121a0
private theorem box17503_10_gram411_checked : box17503_10_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram410_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram411_run (by decide +kernel)

private def box17503_10_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram410_right.bind (run row17503Orientation.signs 8 0x312021a932a882a5a285a27182312130321021a97296927697a192a1a25172513251a94121a053a891a851a891a4a381a081))).map Grid.toRows)
private def box17503_10_gram412_run0 : Option (Grid 11) := box17503_10_gram412_run0Rows.map Grid.ofRows
private theorem box17503_10_gram412_run0_eq : (box17503_10_gram410_right.bind (run row17503Orientation.signs 8 0x312021a932a882a5a285a27182312130321021a97296927697a192a1a25172513251a94121a053a891a851a891a4a381a081)) = box17503_10_gram412_run0 := by decide +kernel

private def box17503_10_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram412_run0.bind (run row17503Orientation.signs 8 0x312021a932a882a5a285a27182312130321021a97296927697a192a1a25172513251))).map Grid.toRows)
private def box17503_10_gram412_run8 : Option (Grid 11) := box17503_10_gram412_run8Rows.map Grid.ofRows
private theorem box17503_10_gram412_run8_eq : (box17503_10_gram412_run0.bind (run row17503Orientation.signs 8 0x312021a932a882a5a285a27182312130321021a97296927697a192a1a25172513251)) = box17503_10_gram412_run8 := by decide +kernel

private def box17503_10_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram412_run8.bind (run row17503Orientation.signs 8 0x312021a932a882a5a285a271823121303210))).map Grid.toRows)
private def box17503_10_gram412_run16 : Option (Grid 11) := box17503_10_gram412_run16Rows.map Grid.ofRows
private theorem box17503_10_gram412_run16_eq : (box17503_10_gram412_run8.bind (run row17503Orientation.signs 8 0x312021a932a882a5a285a271823121303210)) = box17503_10_gram412_run16 := by decide +kernel

private def box17503_10_gram412_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram412_run16.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_10_gram412_run24 : Option (Grid 11) := box17503_10_gram412_run24Rows.map Grid.ofRows
private theorem box17503_10_gram412_run24_eq : (box17503_10_gram412_run16.bind (run row17503Orientation.signs 1 0x3120)) = box17503_10_gram412_run24 := by decide +kernel

private theorem box17503_10_gram412_run : box17503_10_gram410_right.bind (run row17503Orientation.signs 25 0x312021a932a882a5a285a27182312130321021a97296927697a192a1a25172513251a94121a053a891a851a891a4a381a081) = box17503_10_gram412_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x312021a932a882a5a285a27182312130321021a97296927697a192a1a25172513251a94121a053a891a851a891a4a381a081 box17503_10_gram412_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x312021a932a882a5a285a27182312130321021a97296927697a192a1a25172513251 box17503_10_gram412_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a932a882a5a285a271823121303210 box17503_10_gram412_run16_eq (box17503_10_gram412_run24_eq)))

def box17503_10_gram412 : Tree 11 := .close 25 0x312021a932a882a5a285a27182312130321021a97296927697a192a1a25172513251a94121a053a891a851a891a4a381a081
private theorem box17503_10_gram412_checked : box17503_10_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram410_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram412_run (by decide +kernel)

def box17503_10_gram410 : Tree 11 := .split 29 0xa25121a0a25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a1a081a041403153a851a8a381938143818031 1 10 (92480997350718) box17503_10_gram411 box17503_10_gram412
private theorem box17503_10_gram410_checked : box17503_10_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram409_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram410_run box17503_10_gram410_left_eq box17503_10_gram410_right_eq box17503_10_gram411_checked box17503_10_gram412_checked

private def box17503_10_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram409_right.bind (run row17503Orientation.signs 8 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a2858231321042a021a0a25121a0519874a1a251a041403121a064a995a851987453954375a154a193814381a941a041403153a891a851a884a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_10_gram413_run0 : Option (Grid 11) := box17503_10_gram413_run0Rows.map Grid.ofRows
private theorem box17503_10_gram413_run0_eq : (box17503_10_gram409_right.bind (run row17503Orientation.signs 8 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a2858231321042a021a0a25121a0519874a1a251a041403121a064a995a851987453954375a154a193814381a941a041403153a891a851a884a140a1a3814381a08184318031)) = box17503_10_gram413_run0 := by decide +kernel

private def box17503_10_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram413_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a2858231321042a021a0a25121a0519874a1a251a041403121a064a995a851987453954375a154a193814381a941a041403153a891a8))).map Grid.toRows)
private def box17503_10_gram413_run8 : Option (Grid 11) := box17503_10_gram413_run8Rows.map Grid.ofRows
private theorem box17503_10_gram413_run8_eq : (box17503_10_gram413_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a2858231321042a021a0a25121a0519874a1a251a041403121a064a995a851987453954375a154a193814381a941a041403153a891a8)) = box17503_10_gram413_run8 := by decide +kernel

private def box17503_10_gram413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram413_run8.bind (run row17503Orientation.signs 8 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a2858231321042a021a0a25121a0519874a1a251a041403121a064a995a851987453954375a1))).map Grid.toRows)
private def box17503_10_gram413_run16 : Option (Grid 11) := box17503_10_gram413_run16Rows.map Grid.ofRows
private theorem box17503_10_gram413_run16_eq : (box17503_10_gram413_run8.bind (run row17503Orientation.signs 8 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a2858231321042a021a0a25121a0519874a1a251a041403121a064a995a851987453954375a1)) = box17503_10_gram413_run16 := by decide +kernel

private def box17503_10_gram413_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram413_run16.bind (run row17503Orientation.signs 8 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a2858231321042a021a0a25121a0519874a1a251a041))).map Grid.toRows)
private def box17503_10_gram413_run24 : Option (Grid 11) := box17503_10_gram413_run24Rows.map Grid.ofRows
private theorem box17503_10_gram413_run24_eq : (box17503_10_gram413_run16.bind (run row17503Orientation.signs 8 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a2858231321042a021a0a25121a0519874a1a251a041)) = box17503_10_gram413_run24 := by decide +kernel

private def box17503_10_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram413_run24.bind (run row17503Orientation.signs 8 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a28582313210))).map Grid.toRows)
private def box17503_10_gram413_run32 : Option (Grid 11) := box17503_10_gram413_run32Rows.map Grid.ofRows
private theorem box17503_10_gram413_run32_eq : (box17503_10_gram413_run24.bind (run row17503Orientation.signs 8 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a28582313210)) = box17503_10_gram413_run32 := by decide +kernel

private def box17503_10_gram413_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram413_run32.bind (run row17503Orientation.signs 8 0xa285824342a1a285824342a142767296927692a1))).map Grid.toRows)
private def box17503_10_gram413_run40 : Option (Grid 11) := box17503_10_gram413_run40Rows.map Grid.ofRows
private theorem box17503_10_gram413_run40_eq : (box17503_10_gram413_run32.bind (run row17503Orientation.signs 8 0xa285824342a1a285824342a142767296927692a1)) = box17503_10_gram413_run40 := by decide +kernel

private def box17503_10_gram413_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram413_run40.bind (run row17503Orientation.signs 2 0xa2858243))).map Grid.toRows)
private def box17503_10_gram413_run48 : Option (Grid 11) := box17503_10_gram413_run48Rows.map Grid.ofRows
private theorem box17503_10_gram413_run48_eq : (box17503_10_gram413_run40.bind (run row17503Orientation.signs 2 0xa2858243)) = box17503_10_gram413_run48 := by decide +kernel

private theorem box17503_10_gram413_run : box17503_10_gram409_right.bind (run row17503Orientation.signs 50 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a2858231321042a021a0a25121a0519874a1a251a041403121a064a995a851987453954375a154a193814381a941a041403153a891a851a884a140a1a3814381a08184318031) = box17503_10_gram413_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a2858231321042a021a0a25121a0519874a1a251a041403121a064a995a851987453954375a154a193814381a941a041403153a891a851a884a140a1a3814381a08184318031 box17503_10_gram413_run0_eq (run_from_eq row17503Orientation.signs 8 34 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a2858231321042a021a0a25121a0519874a1a251a041403121a064a995a851987453954375a154a193814381a941a041403153a891a8 box17503_10_gram413_run8_eq (run_from_eq row17503Orientation.signs 8 26 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a2858231321042a021a0a25121a0519874a1a251a041403121a064a995a851987453954375a1 box17503_10_gram413_run16_eq (run_from_eq row17503Orientation.signs 8 18 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a2858231321042a021a0a25121a0519874a1a251a041 box17503_10_gram413_run24_eq (run_from_eq row17503Orientation.signs 8 10 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a28582313210 box17503_10_gram413_run32_eq (run_from_eq row17503Orientation.signs 8 2 0xa285824342a1a285824342a142767296927692a1 box17503_10_gram413_run40_eq (box17503_10_gram413_run48_eq))))))

private def box17503_10_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram413_run48 0 0 1 10 (92480997350718) false).map Grid.toRows)
private def box17503_10_gram413_left : Option (Grid 11) := box17503_10_gram413_leftRows.map Grid.ofRows
private theorem box17503_10_gram413_left_eq : splitChild? row17503Orientation.signs box17503_10_gram413_run48 0 0 1 10 (92480997350718) false = box17503_10_gram413_left := by decide +kernel

private def box17503_10_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram413_run48 0 0 1 10 (92480997350718) true).map Grid.toRows)
private def box17503_10_gram413_right : Option (Grid 11) := box17503_10_gram413_rightRows.map Grid.ofRows
private theorem box17503_10_gram413_right_eq : splitChild? row17503Orientation.signs box17503_10_gram413_run48 0 0 1 10 (92480997350718) true = box17503_10_gram413_right := by decide +kernel

private def box17503_10_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram413_left.bind (run row17503Orientation.signs 8 0x7152513275a121305120321032a921a953a850a872969276a2859384824397a184a192a172a142a1a381a941a341a04121a0a210))).map Grid.toRows)
private def box17503_10_gram414_run0 : Option (Grid 11) := box17503_10_gram414_run0Rows.map Grid.ofRows
private theorem box17503_10_gram414_run0_eq : (box17503_10_gram413_left.bind (run row17503Orientation.signs 8 0x7152513275a121305120321032a921a953a850a872969276a2859384824397a184a192a172a142a1a381a941a341a04121a0a210)) = box17503_10_gram414_run0 := by decide +kernel

private def box17503_10_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram414_run0.bind (run row17503Orientation.signs 8 0x7152513275a121305120321032a921a953a850a872969276a2859384824397a184a192a1))).map Grid.toRows)
private def box17503_10_gram414_run8 : Option (Grid 11) := box17503_10_gram414_run8Rows.map Grid.ofRows
private theorem box17503_10_gram414_run8_eq : (box17503_10_gram414_run0.bind (run row17503Orientation.signs 8 0x7152513275a121305120321032a921a953a850a872969276a2859384824397a184a192a1)) = box17503_10_gram414_run8 := by decide +kernel

private def box17503_10_gram414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram414_run8.bind (run row17503Orientation.signs 8 0x7152513275a121305120321032a921a953a850a8))).map Grid.toRows)
private def box17503_10_gram414_run16 : Option (Grid 11) := box17503_10_gram414_run16Rows.map Grid.ofRows
private theorem box17503_10_gram414_run16_eq : (box17503_10_gram414_run8.bind (run row17503Orientation.signs 8 0x7152513275a121305120321032a921a953a850a8)) = box17503_10_gram414_run16 := by decide +kernel

private def box17503_10_gram414_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram414_run16.bind (run row17503Orientation.signs 2 0x71525132))).map Grid.toRows)
private def box17503_10_gram414_run24 : Option (Grid 11) := box17503_10_gram414_run24Rows.map Grid.ofRows
private theorem box17503_10_gram414_run24_eq : (box17503_10_gram414_run16.bind (run row17503Orientation.signs 2 0x71525132)) = box17503_10_gram414_run24 := by decide +kernel

private theorem box17503_10_gram414_run : box17503_10_gram413_left.bind (run row17503Orientation.signs 26 0x7152513275a121305120321032a921a953a850a872969276a2859384824397a184a192a172a142a1a381a941a341a04121a0a210) = box17503_10_gram414_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x7152513275a121305120321032a921a953a850a872969276a2859384824397a184a192a172a142a1a381a941a341a04121a0a210 box17503_10_gram414_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x7152513275a121305120321032a921a953a850a872969276a2859384824397a184a192a1 box17503_10_gram414_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x7152513275a121305120321032a921a953a850a8 box17503_10_gram414_run16_eq (box17503_10_gram414_run24_eq)))

def box17503_10_gram414 : Tree 11 := .close 26 0x7152513275a121305120321032a921a953a850a872969276a2859384824397a184a192a172a142a1a381a941a341a04121a0a210
private theorem box17503_10_gram414_checked : box17503_10_gram414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram413_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram414_run (by decide +kernel)

private def box17503_10_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram413_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a941823121a0a21091a8a28591a4824384a142a1a081))).map Grid.toRows)
private def box17503_10_gram415_run0 : Option (Grid 11) := box17503_10_gram415_run0Rows.map Grid.ofRows
private theorem box17503_10_gram415_run0_eq : (box17503_10_gram413_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a941823121a0a21091a8a28591a4824384a142a1a081)) = box17503_10_gram415_run0 := by decide +kernel

private def box17503_10_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram415_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a941823121a0))).map Grid.toRows)
private def box17503_10_gram415_run8 : Option (Grid 11) := box17503_10_gram415_run8Rows.map Grid.ofRows
private theorem box17503_10_gram415_run8_eq : (box17503_10_gram415_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a941823121a0)) = box17503_10_gram415_run8 := by decide +kernel

private def box17503_10_gram415_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram415_run8.bind (run row17503Orientation.signs 3 0x21a921a77296))).map Grid.toRows)
private def box17503_10_gram415_run16 : Option (Grid 11) := box17503_10_gram415_run16Rows.map Grid.ofRows
private theorem box17503_10_gram415_run16_eq : (box17503_10_gram415_run8.bind (run row17503Orientation.signs 3 0x21a921a77296)) = box17503_10_gram415_run16 := by decide +kernel

private theorem box17503_10_gram415_run : box17503_10_gram413_right.bind (run row17503Orientation.signs 19 0x21a921a772969276a28597a192a172a1a941823121a0a21091a8a28591a4824384a142a1a081) = box17503_10_gram415_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a921a772969276a28597a192a172a1a941823121a0a21091a8a28591a4824384a142a1a081 box17503_10_gram415_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a921a772969276a28597a192a172a1a941823121a0 box17503_10_gram415_run8_eq (box17503_10_gram415_run16_eq))

def box17503_10_gram415 : Tree 11 := .close 19 0x21a921a772969276a28597a192a172a1a941823121a0a21091a8a28591a4824384a142a1a081
private theorem box17503_10_gram415_checked : box17503_10_gram415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram413_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram415_run (by decide +kernel)

def box17503_10_gram413 : Tree 11 := .split 50 0xa285824342a1a285824342a142767296927692a172a1a2858231321021a0a2858231321042a021a0a25121a0519874a1a251a041403121a064a995a851987453954375a154a193814381a941a041403153a891a851a884a140a1a3814381a08184318031 1 10 (92480997350718) box17503_10_gram414 box17503_10_gram415
private theorem box17503_10_gram413_checked : box17503_10_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram409_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram413_run box17503_10_gram413_left_eq box17503_10_gram413_right_eq box17503_10_gram414_checked box17503_10_gram415_checked

def box17503_10_gram409 : Tree 11 := .split 5 0x97a1a94191a8a28584a1 1 8 (186794272551659) box17503_10_gram410 box17503_10_gram413
private theorem box17503_10_gram409_checked : box17503_10_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram408_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram409_run box17503_10_gram409_left_eq box17503_10_gram409_right_eq box17503_10_gram410_checked box17503_10_gram413_checked

private def box17503_10_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram408_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_10_gram416_run0 : Option (Grid 11) := box17503_10_gram416_run0Rows.map Grid.ofRows
private theorem box17503_10_gram416_run0_eq : (box17503_10_gram408_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_10_gram416_run0 := by decide +kernel

private theorem box17503_10_gram416_run : box17503_10_gram408_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_10_gram416_run0 :=
  box17503_10_gram416_run0_eq

private def box17503_10_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram416_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram416_left : Option (Grid 11) := box17503_10_gram416_leftRows.map Grid.ofRows
private theorem box17503_10_gram416_left_eq : splitChild? row17503Orientation.signs box17503_10_gram416_run0 0 0 1 8 (186794272551659) false = box17503_10_gram416_left := by decide +kernel

private def box17503_10_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram416_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram416_right : Option (Grid 11) := box17503_10_gram416_rightRows.map Grid.ofRows
private theorem box17503_10_gram416_right_eq : splitChild? row17503Orientation.signs box17503_10_gram416_run0 0 0 1 8 (186794272551659) true = box17503_10_gram416_right := by decide +kernel

private def box17503_10_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram416_left.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a192a1a2517251a94121a0927691a2a251725121a09276a251725121a0a25121a0a25121a075a1a25151a897a14381a941512050a8918484a190a140a1a0818031))).map Grid.toRows)
private def box17503_10_gram417_run0 : Option (Grid 11) := box17503_10_gram417_run0Rows.map Grid.ofRows
private theorem box17503_10_gram417_run0_eq : (box17503_10_gram416_left.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a192a1a2517251a94121a0927691a2a251725121a09276a251725121a0a25121a0a25121a075a1a25151a897a14381a941512050a8918484a190a140a1a0818031)) = box17503_10_gram417_run0 := by decide +kernel

private def box17503_10_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram417_run0.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a192a1a2517251a94121a0927691a2a251725121a09276a251725121a0a25121a0a25121a075a1a25151a897a14381a941))).map Grid.toRows)
private def box17503_10_gram417_run8 : Option (Grid 11) := box17503_10_gram417_run8Rows.map Grid.ofRows
private theorem box17503_10_gram417_run8_eq : (box17503_10_gram417_run0.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a192a1a2517251a94121a0927691a2a251725121a09276a251725121a0a25121a0a25121a075a1a25151a897a14381a941)) = box17503_10_gram417_run8 := by decide +kernel

private def box17503_10_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram417_run8.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a192a1a2517251a94121a0927691a2a251725121a09276a251725121a0a25121a0))).map Grid.toRows)
private def box17503_10_gram417_run16 : Option (Grid 11) := box17503_10_gram417_run16Rows.map Grid.ofRows
private theorem box17503_10_gram417_run16_eq : (box17503_10_gram417_run8.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a192a1a2517251a94121a0927691a2a251725121a09276a251725121a0a25121a0)) = box17503_10_gram417_run16 := by decide +kernel

private def box17503_10_gram417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram417_run16.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a192a1a2517251a94121a0927691a2a251))).map Grid.toRows)
private def box17503_10_gram417_run24 : Option (Grid 11) := box17503_10_gram417_run24Rows.map Grid.ofRows
private theorem box17503_10_gram417_run24_eq : (box17503_10_gram417_run16.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a192a1a2517251a94121a0927691a2a251)) = box17503_10_gram417_run24 := by decide +kernel

private def box17503_10_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram417_run24.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a1))).map Grid.toRows)
private def box17503_10_gram417_run32 : Option (Grid 11) := box17503_10_gram417_run32Rows.map Grid.ofRows
private theorem box17503_10_gram417_run32_eq : (box17503_10_gram417_run24.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a1)) = box17503_10_gram417_run32 := by decide +kernel

private def box17503_10_gram417_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram417_run32.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a19381a251a9419276))).map Grid.toRows)
private def box17503_10_gram417_run40 : Option (Grid 11) := box17503_10_gram417_run40Rows.map Grid.ofRows
private theorem box17503_10_gram417_run40_eq : (box17503_10_gram417_run32.bind (run row17503Orientation.signs 8 0x40988094409390a2905292a19381a251a9419276)) = box17503_10_gram417_run40 := by decide +kernel

private def box17503_10_gram417_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram417_run40.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_10_gram417_run48 : Option (Grid 11) := box17503_10_gram417_run48Rows.map Grid.ofRows
private theorem box17503_10_gram417_run48_eq : (box17503_10_gram417_run40.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_10_gram417_run48 := by decide +kernel

private theorem box17503_10_gram417_run : box17503_10_gram416_left.bind (run row17503Orientation.signs 50 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a192a1a2517251a94121a0927691a2a251725121a09276a251725121a0a25121a0a25121a075a1a25151a897a14381a941512050a8918484a190a140a1a0818031) = box17503_10_gram417_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a192a1a2517251a94121a0927691a2a251725121a09276a251725121a0a25121a0a25121a075a1a25151a897a14381a941512050a8918484a190a140a1a0818031 box17503_10_gram417_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a192a1a2517251a94121a0927691a2a251725121a09276a251725121a0a25121a0a25121a075a1a25151a897a14381a941 box17503_10_gram417_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a192a1a2517251a94121a0927691a2a251725121a09276a251725121a0a25121a0 box17503_10_gram417_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a192a1a2517251a94121a0927691a2a251 box17503_10_gram417_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a1 box17503_10_gram417_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x40988094409390a2905292a19381a251a9419276 box17503_10_gram417_run40_eq (box17503_10_gram417_run48_eq))))))

def box17503_10_gram417 : Tree 11 := .close 50 0x40988094409390a2905292a19381a251a941927691a297a1a94121a07296927691a297a192a1a2517251a94121a0927691a2a251725121a09276a251725121a0a25121a0a25121a075a1a25151a897a14381a941512050a8918484a190a140a1a0818031
private theorem box17503_10_gram417_checked : box17503_10_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram416_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram417_run (by decide +kernel)

private def box17503_10_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram416_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25151a8519895a8954354a15198954354a151987453954375a154a1a04140315198954354a193814381a94153a891a851a884a1a381a08184318031))).map Grid.toRows)
private def box17503_10_gram418_run0 : Option (Grid 11) := box17503_10_gram418_run0Rows.map Grid.ofRows
private theorem box17503_10_gram418_run0_eq : (box17503_10_gram416_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25151a8519895a8954354a15198954354a151987453954375a154a1a04140315198954354a193814381a94153a891a851a884a1a381a08184318031)) = box17503_10_gram418_run0 := by decide +kernel

private def box17503_10_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram418_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25151a8519895a8954354a15198954354a151987453954375a154a1a04140315198954354a193814381a941))).map Grid.toRows)
private def box17503_10_gram418_run8 : Option (Grid 11) := box17503_10_gram418_run8Rows.map Grid.ofRows
private theorem box17503_10_gram418_run8_eq : (box17503_10_gram418_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25151a8519895a8954354a15198954354a151987453954375a154a1a04140315198954354a193814381a941)) = box17503_10_gram418_run8 := by decide +kernel

private def box17503_10_gram418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram418_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25151a8519895a8954354a15198954354a151987453954375a154a1))).map Grid.toRows)
private def box17503_10_gram418_run16 : Option (Grid 11) := box17503_10_gram418_run16Rows.map Grid.ofRows
private theorem box17503_10_gram418_run16_eq : (box17503_10_gram418_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25151a8519895a8954354a15198954354a151987453954375a154a1)) = box17503_10_gram418_run16 := by decide +kernel

private def box17503_10_gram418_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram418_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25151a8519895a8954354a1))).map Grid.toRows)
private def box17503_10_gram418_run24 : Option (Grid 11) := box17503_10_gram418_run24Rows.map Grid.ofRows
private theorem box17503_10_gram418_run24_eq : (box17503_10_gram418_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25151a8519895a8954354a1)) = box17503_10_gram418_run24 := by decide +kernel

private def box17503_10_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram418_run24.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_10_gram418_run32 : Option (Grid 11) := box17503_10_gram418_run32Rows.map Grid.ofRows
private theorem box17503_10_gram418_run32_eq : (box17503_10_gram418_run24.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_10_gram418_run32 := by decide +kernel

private theorem box17503_10_gram418_run : box17503_10_gram416_right.bind (run row17503Orientation.signs 36 0xa25121a0a25121a0a25121a0a25151a8519895a8954354a15198954354a151987453954375a154a1a04140315198954354a193814381a94153a891a851a884a1a381a08184318031) = box17503_10_gram418_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa25121a0a25121a0a25121a0a25151a8519895a8954354a15198954354a151987453954375a154a1a04140315198954354a193814381a94153a891a851a884a1a381a08184318031 box17503_10_gram418_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa25121a0a25121a0a25121a0a25151a8519895a8954354a15198954354a151987453954375a154a1a04140315198954354a193814381a941 box17503_10_gram418_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa25121a0a25121a0a25121a0a25151a8519895a8954354a15198954354a151987453954375a154a1 box17503_10_gram418_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a25121a0a25151a8519895a8954354a1 box17503_10_gram418_run24_eq (box17503_10_gram418_run32_eq))))

private def box17503_10_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram418_run32 0 0 1 10 (92480997350718) false).map Grid.toRows)
private def box17503_10_gram418_left : Option (Grid 11) := box17503_10_gram418_leftRows.map Grid.ofRows
private theorem box17503_10_gram418_left_eq : splitChild? row17503Orientation.signs box17503_10_gram418_run32 0 0 1 10 (92480997350718) false = box17503_10_gram418_left := by decide +kernel

private def box17503_10_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram418_run32 0 0 1 10 (92480997350718) true).map Grid.toRows)
private def box17503_10_gram418_right : Option (Grid 11) := box17503_10_gram418_rightRows.map Grid.ofRows
private theorem box17503_10_gram418_right_eq : splitChild? row17503Orientation.signs box17503_10_gram418_run32 0 0 1 10 (92480997350718) true = box17503_10_gram418_right := by decide +kernel

private def box17503_10_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram418_left.bind (run row17503Orientation.signs 8 0x312021a99276329442a1a271a251725121a072964296927675a192a1a251725121a051a864a797a175a174a1a081a2514251a94121a0))).map Grid.toRows)
private def box17503_10_gram419_run0 : Option (Grid 11) := box17503_10_gram419_run0Rows.map Grid.ofRows
private theorem box17503_10_gram419_run0_eq : (box17503_10_gram418_left.bind (run row17503Orientation.signs 8 0x312021a99276329442a1a271a251725121a072964296927675a192a1a251725121a051a864a797a175a174a1a081a2514251a94121a0)) = box17503_10_gram419_run0 := by decide +kernel

private def box17503_10_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram419_run0.bind (run row17503Orientation.signs 8 0x312021a99276329442a1a271a251725121a072964296927675a192a1a251725121a051a864a7))).map Grid.toRows)
private def box17503_10_gram419_run8 : Option (Grid 11) := box17503_10_gram419_run8Rows.map Grid.ofRows
private theorem box17503_10_gram419_run8_eq : (box17503_10_gram419_run0.bind (run row17503Orientation.signs 8 0x312021a99276329442a1a271a251725121a072964296927675a192a1a251725121a051a864a7)) = box17503_10_gram419_run8 := by decide +kernel

private def box17503_10_gram419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram419_run8.bind (run row17503Orientation.signs 8 0x312021a99276329442a1a271a251725121a072964296))).map Grid.toRows)
private def box17503_10_gram419_run16 : Option (Grid 11) := box17503_10_gram419_run16Rows.map Grid.ofRows
private theorem box17503_10_gram419_run16_eq : (box17503_10_gram419_run8.bind (run row17503Orientation.signs 8 0x312021a99276329442a1a271a251725121a072964296)) = box17503_10_gram419_run16 := by decide +kernel

private def box17503_10_gram419_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram419_run16.bind (run row17503Orientation.signs 3 0x312021a99276))).map Grid.toRows)
private def box17503_10_gram419_run24 : Option (Grid 11) := box17503_10_gram419_run24Rows.map Grid.ofRows
private theorem box17503_10_gram419_run24_eq : (box17503_10_gram419_run16.bind (run row17503Orientation.signs 3 0x312021a99276)) = box17503_10_gram419_run24 := by decide +kernel

private theorem box17503_10_gram419_run : box17503_10_gram418_left.bind (run row17503Orientation.signs 27 0x312021a99276329442a1a271a251725121a072964296927675a192a1a251725121a051a864a797a175a174a1a081a2514251a94121a0) = box17503_10_gram419_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x312021a99276329442a1a271a251725121a072964296927675a192a1a251725121a051a864a797a175a174a1a081a2514251a94121a0 box17503_10_gram419_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a99276329442a1a271a251725121a072964296927675a192a1a251725121a051a864a7 box17503_10_gram419_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a99276329442a1a271a251725121a072964296 box17503_10_gram419_run16_eq (box17503_10_gram419_run24_eq)))

def box17503_10_gram419 : Tree 11 := .close 27 0x312021a99276329442a1a271a251725121a072964296927675a192a1a251725121a051a864a797a175a174a1a081a2514251a94121a0
private theorem box17503_10_gram419_checked : box17503_10_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram418_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram419_run (by decide +kernel)

private def box17503_10_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram418_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a0729692a1a271a25121a0729692a1a271a25121a0729692a1a251a041403121a097a175a14381a251a94121a091a851a864a791a484a174a1a381a081a251425121a0))).map Grid.toRows)
private def box17503_10_gram420_run0 : Option (Grid 11) := box17503_10_gram420_run0Rows.map Grid.ofRows
private theorem box17503_10_gram420_run0_eq : (box17503_10_gram418_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a0729692a1a271a25121a0729692a1a271a25121a0729692a1a251a041403121a097a175a14381a251a94121a091a851a864a791a484a174a1a381a081a251425121a0)) = box17503_10_gram420_run0 := by decide +kernel

private def box17503_10_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram420_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a0729692a1a271a25121a0729692a1a271a25121a0729692a1a251a041403121a097a175a14381a251a94121a091a851a864a7))).map Grid.toRows)
private def box17503_10_gram420_run8 : Option (Grid 11) := box17503_10_gram420_run8Rows.map Grid.ofRows
private theorem box17503_10_gram420_run8_eq : (box17503_10_gram420_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a0729692a1a271a25121a0729692a1a271a25121a0729692a1a251a041403121a097a175a14381a251a94121a091a851a864a7)) = box17503_10_gram420_run8 := by decide +kernel

private def box17503_10_gram420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram420_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a0729692a1a271a25121a0729692a1a271a25121a0729692a1a251a041403121a097a1))).map Grid.toRows)
private def box17503_10_gram420_run16 : Option (Grid 11) := box17503_10_gram420_run16Rows.map Grid.ofRows
private theorem box17503_10_gram420_run16_eq : (box17503_10_gram420_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a0729692a1a271a25121a0729692a1a271a25121a0729692a1a251a041403121a097a1)) = box17503_10_gram420_run16 := by decide +kernel

private def box17503_10_gram420_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram420_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a0729692a1a271a25121a0729692a1a271a251))).map Grid.toRows)
private def box17503_10_gram420_run24 : Option (Grid 11) := box17503_10_gram420_run24Rows.map Grid.ofRows
private theorem box17503_10_gram420_run24_eq : (box17503_10_gram420_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a0729692a1a271a25121a0729692a1a271a251)) = box17503_10_gram420_run24 := by decide +kernel

private def box17503_10_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram420_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a07296))).map Grid.toRows)
private def box17503_10_gram420_run32 : Option (Grid 11) := box17503_10_gram420_run32Rows.map Grid.ofRows
private theorem box17503_10_gram420_run32_eq : (box17503_10_gram420_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a07296)) = box17503_10_gram420_run32 := by decide +kernel

private def box17503_10_gram420_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram420_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a03210))).map Grid.toRows)
private def box17503_10_gram420_run40 : Option (Grid 11) := box17503_10_gram420_run40Rows.map Grid.ofRows
private theorem box17503_10_gram420_run40_eq : (box17503_10_gram420_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a03210)) = box17503_10_gram420_run40 := by decide +kernel

private def box17503_10_gram420_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram420_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285))).map Grid.toRows)
private def box17503_10_gram420_run48 : Option (Grid 11) := box17503_10_gram420_run48Rows.map Grid.ofRows
private theorem box17503_10_gram420_run48_eq : (box17503_10_gram420_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285)) = box17503_10_gram420_run48 := by decide +kernel

private def box17503_10_gram420_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram420_run48.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a2517251))).map Grid.toRows)
private def box17503_10_gram420_run56 : Option (Grid 11) := box17503_10_gram420_run56Rows.map Grid.ofRows
private theorem box17503_10_gram420_run56_eq : (box17503_10_gram420_run48.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a2517251)) = box17503_10_gram420_run56 := by decide +kernel

private def box17503_10_gram420_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram420_run56.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_10_gram420_run64 : Option (Grid 11) := box17503_10_gram420_run64Rows.map Grid.ofRows
private theorem box17503_10_gram420_run64_eq : (box17503_10_gram420_run56.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_10_gram420_run64 := by decide +kernel

private theorem box17503_10_gram420_run : box17503_10_gram418_right.bind (run row17503Orientation.signs 66 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a0729692a1a271a25121a0729692a1a271a25121a0729692a1a251a041403121a097a175a14381a251a94121a091a851a864a791a484a174a1a381a081a251425121a0) = box17503_10_gram420_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a0729692a1a271a25121a0729692a1a271a25121a0729692a1a251a041403121a097a175a14381a251a94121a091a851a864a791a484a174a1a381a081a251425121a0 box17503_10_gram420_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a0729692a1a271a25121a0729692a1a271a25121a0729692a1a251a041403121a097a175a14381a251a94121a091a851a864a7 box17503_10_gram420_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a0729692a1a271a25121a0729692a1a271a25121a0729692a1a251a041403121a097a1 box17503_10_gram420_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a0729692a1a271a25121a0729692a1a271a251 box17503_10_gram420_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a07296 box17503_10_gram420_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a03210 box17503_10_gram420_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285 box17503_10_gram420_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a285976292a1a271a2517251 box17503_10_gram420_run56_eq (box17503_10_gram420_run64_eq))))))))

def box17503_10_gram420 : Tree 11 := .close 66 0x21a7219772969276a285976292a1a271a251725182312130321032a87296927682a5a285824392a142a1a271a251725121a032107296427692a1a271a251725121a0729692a1a271a25121a0729692a1a271a25121a0729692a1a251a041403121a097a175a14381a251a94121a091a851a864a791a484a174a1a381a081a251425121a0
private theorem box17503_10_gram420_checked : box17503_10_gram420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram418_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram420_run (by decide +kernel)

def box17503_10_gram418 : Tree 11 := .split 36 0xa25121a0a25121a0a25121a0a25151a8519895a8954354a15198954354a151987453954375a154a1a04140315198954354a193814381a94153a891a851a884a1a381a08184318031 1 10 (92480997350718) box17503_10_gram419 box17503_10_gram420
private theorem box17503_10_gram418_checked : box17503_10_gram418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram416_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram418_run box17503_10_gram418_left_eq box17503_10_gram418_right_eq box17503_10_gram419_checked box17503_10_gram420_checked

def box17503_10_gram416 : Tree 11 := .split 2 0xa94191a8 1 8 (186794272551659) box17503_10_gram417 box17503_10_gram418
private theorem box17503_10_gram416_checked : box17503_10_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram408_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram416_run box17503_10_gram416_left_eq box17503_10_gram416_right_eq box17503_10_gram417_checked box17503_10_gram418_checked

def box17503_10_gram408 : Tree 11 := .split 7 0xa04190414031438191a451a484a1 8 10 (-111268983051704) box17503_10_gram409 box17503_10_gram416
private theorem box17503_10_gram408_checked : box17503_10_gram408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram400_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram408_run box17503_10_gram408_left_eq box17503_10_gram408_right_eq box17503_10_gram409_checked box17503_10_gram416_checked

def box17503_10_gram400 : Tree 11 := .split 1 0x8431 1 10 (86218335450390) box17503_10_gram401 box17503_10_gram408
private theorem box17503_10_gram400_checked : box17503_10_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram386_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram400_run box17503_10_gram400_left_eq box17503_10_gram400_right_eq box17503_10_gram401_checked box17503_10_gram408_checked

def box17503_10_gram386 : Tree 11 := .split 0 0x0 1 8 (174642295447019) box17503_10_gram387 box17503_10_gram400
theorem box17503_10_gram386_checked : box17503_10_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram352_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram386_run box17503_10_gram386_left_eq box17503_10_gram386_right_eq box17503_10_gram387_checked box17503_10_gram400_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
