module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram313_run : box17503_4_gram312_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram312_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram312_left

private def box17503_4_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram312_left 0 0 8 10 (-145103347932144) false).map Grid.toRows)
private def box17503_4_gram313_left : Option (Grid 11) := box17503_4_gram313_leftRows.map Grid.ofRows
private theorem box17503_4_gram313_left_eq : splitChild? row17503Orientation.signs box17503_4_gram312_left 0 0 8 10 (-145103347932144) false = box17503_4_gram313_left := by decide +kernel

private def box17503_4_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram312_left 0 0 8 10 (-145103347932144) true).map Grid.toRows)
private def box17503_4_gram313_right : Option (Grid 11) := box17503_4_gram313_rightRows.map Grid.ofRows
private theorem box17503_4_gram313_right_eq : splitChild? row17503Orientation.signs box17503_4_gram312_left 0 0 8 10 (-145103347932144) true = box17503_4_gram313_right := by decide +kernel

private def box17503_4_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram313_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a28582a5a285))).map Grid.toRows)
private def box17503_4_gram314_run0 : Option (Grid 11) := box17503_4_gram314_run0Rows.map Grid.ofRows
private theorem box17503_4_gram314_run0_eq : (box17503_4_gram313_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a28582a5a285)) = box17503_4_gram314_run0 := by decide +kernel

private def box17503_4_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram314_run0.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_4_gram314_run8 : Option (Grid 11) := box17503_4_gram314_run8Rows.map Grid.ofRows
private theorem box17503_4_gram314_run8_eq : (box17503_4_gram314_run0.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_4_gram314_run8 := by decide +kernel

private theorem box17503_4_gram314_run : box17503_4_gram313_left.bind (run row17503Orientation.signs 10 0x82a5a28582a5a28582a5a28582a5a28582a5a285) = box17503_4_gram314_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x82a5a28582a5a28582a5a28582a5a28582a5a285 box17503_4_gram314_run0_eq (box17503_4_gram314_run8_eq)

private def box17503_4_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram314_run8 0 0 1 8 (47502543575728) false).map Grid.toRows)
private def box17503_4_gram314_left : Option (Grid 11) := box17503_4_gram314_leftRows.map Grid.ofRows
private theorem box17503_4_gram314_left_eq : splitChild? row17503Orientation.signs box17503_4_gram314_run8 0 0 1 8 (47502543575728) false = box17503_4_gram314_left := by decide +kernel

private def box17503_4_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram314_run8 0 0 1 8 (47502543575728) true).map Grid.toRows)
private def box17503_4_gram314_right : Option (Grid 11) := box17503_4_gram314_rightRows.map Grid.ofRows
private theorem box17503_4_gram314_right_eq : splitChild? row17503Orientation.signs box17503_4_gram314_run8 0 0 1 8 (47502543575728) true = box17503_4_gram314_right := by decide +kernel

private def box17503_4_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram314_left.bind (run row17503Orientation.signs 7 0x8671612090769781708187312180))).map Grid.toRows)
private def box17503_4_gram315_run0 : Option (Grid 11) := box17503_4_gram315_run0Rows.map Grid.ofRows
private theorem box17503_4_gram315_run0_eq : (box17503_4_gram314_left.bind (run row17503Orientation.signs 7 0x8671612090769781708187312180)) = box17503_4_gram315_run0 := by decide +kernel

private theorem box17503_4_gram315_run : box17503_4_gram314_left.bind (run row17503Orientation.signs 7 0x8671612090769781708187312180) = box17503_4_gram315_run0 :=
  box17503_4_gram315_run0_eq

private def box17503_4_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram315_run0 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram315_left : Option (Grid 11) := box17503_4_gram315_leftRows.map Grid.ofRows
private theorem box17503_4_gram315_left_eq : splitChild? row17503Orientation.signs box17503_4_gram315_run0 0 0 1 10 (119471492268051) false = box17503_4_gram315_left := by decide +kernel

private def box17503_4_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram315_run0 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram315_right : Option (Grid 11) := box17503_4_gram315_rightRows.map Grid.ofRows
private theorem box17503_4_gram315_right_eq : splitChild? row17503Orientation.signs box17503_4_gram315_run0 0 0 1 10 (119471492268051) true = box17503_4_gram315_right := by decide +kernel

private def box17503_4_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram315_left.bind (run row17503Orientation.signs 8 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194918282a142802180a940a24064204310429682a592a460849062408184a04280a240642092a491a46084408184a0a980428042a1a081a04190414210408184a1))).map Grid.toRows)
private def box17503_4_gram316_run0 : Option (Grid 11) := box17503_4_gram316_run0Rows.map Grid.ofRows
private theorem box17503_4_gram316_run0_eq : (box17503_4_gram315_left.bind (run row17503Orientation.signs 8 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194918282a142802180a940a24064204310429682a592a460849062408184a04280a240642092a491a46084408184a0a980428042a1a081a04190414210408184a1)) = box17503_4_gram316_run0 := by decide +kernel

private def box17503_4_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram316_run0.bind (run row17503Orientation.signs 8 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194918282a142802180a940a24064204310429682a592a460849062408184a04280a240642092a491a46084408184a0a980))).map Grid.toRows)
private def box17503_4_gram316_run8 : Option (Grid 11) := box17503_4_gram316_run8Rows.map Grid.ofRows
private theorem box17503_4_gram316_run8_eq : (box17503_4_gram316_run0.bind (run row17503Orientation.signs 8 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194918282a142802180a940a24064204310429682a592a460849062408184a04280a240642092a491a46084408184a0a980)) = box17503_4_gram316_run8 := by decide +kernel

private def box17503_4_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram316_run8.bind (run row17503Orientation.signs 8 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194918282a142802180a940a24064204310429682a592a460849062408184a04280))).map Grid.toRows)
private def box17503_4_gram316_run16 : Option (Grid 11) := box17503_4_gram316_run16Rows.map Grid.ofRows
private theorem box17503_4_gram316_run16_eq : (box17503_4_gram316_run8.bind (run row17503Orientation.signs 8 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194918282a142802180a940a24064204310429682a592a460849062408184a04280)) = box17503_4_gram316_run16 := by decide +kernel

private def box17503_4_gram316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram316_run16.bind (run row17503Orientation.signs 8 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194918282a142802180a940a24064204310))).map Grid.toRows)
private def box17503_4_gram316_run24 : Option (Grid 11) := box17503_4_gram316_run24Rows.map Grid.ofRows
private theorem box17503_4_gram316_run24_eq : (box17503_4_gram316_run16.bind (run row17503Orientation.signs 8 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194918282a142802180a940a24064204310)) = box17503_4_gram316_run24 := by decide +kernel

private def box17503_4_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram316_run24.bind (run row17503Orientation.signs 8 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194))).map Grid.toRows)
private def box17503_4_gram316_run32 : Option (Grid 11) := box17503_4_gram316_run32Rows.map Grid.ofRows
private theorem box17503_4_gram316_run32_eq : (box17503_4_gram316_run24.bind (run row17503Orientation.signs 8 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194)) = box17503_4_gram316_run32 := by decide +kernel

private def box17503_4_gram316_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram316_run32.bind (run row17503Orientation.signs 8 0xa0848054a07354a250a28462a852a04240818671a321428021808240))).map Grid.toRows)
private def box17503_4_gram316_run40 : Option (Grid 11) := box17503_4_gram316_run40Rows.map Grid.ofRows
private theorem box17503_4_gram316_run40_eq : (box17503_4_gram316_run32.bind (run row17503Orientation.signs 8 0xa0848054a07354a250a28462a852a04240818671a321428021808240)) = box17503_4_gram316_run40 := by decide +kernel

private def box17503_4_gram316_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram316_run40.bind (run row17503Orientation.signs 6 0xa0848054a07354a250a28462))).map Grid.toRows)
private def box17503_4_gram316_run48 : Option (Grid 11) := box17503_4_gram316_run48Rows.map Grid.ofRows
private theorem box17503_4_gram316_run48_eq : (box17503_4_gram316_run40.bind (run row17503Orientation.signs 6 0xa0848054a07354a250a28462)) = box17503_4_gram316_run48 := by decide +kernel

private theorem box17503_4_gram316_run : box17503_4_gram315_left.bind (run row17503Orientation.signs 54 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194918282a142802180a940a24064204310429682a592a460849062408184a04280a240642092a491a46084408184a0a980428042a1a081a04190414210408184a1) = box17503_4_gram316_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194918282a142802180a940a24064204310429682a592a460849062408184a04280a240642092a491a46084408184a0a980428042a1a081a04190414210408184a1 box17503_4_gram316_run0_eq (run_from_eq row17503Orientation.signs 8 38 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194918282a142802180a940a24064204310429682a592a460849062408184a04280a240642092a491a46084408184a0a980 box17503_4_gram316_run8_eq (run_from_eq row17503Orientation.signs 8 30 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194918282a142802180a940a24064204310429682a592a460849062408184a04280 box17503_4_gram316_run16_eq (run_from_eq row17503Orientation.signs 8 22 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194918282a142802180a940a24064204310 box17503_4_gram316_run24_eq (run_from_eq row17503Orientation.signs 8 14 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194 box17503_4_gram316_run32_eq (run_from_eq row17503Orientation.signs 8 6 0xa0848054a07354a250a28462a852a04240818671a321428021808240 box17503_4_gram316_run40_eq (box17503_4_gram316_run48_eq))))))

def box17503_4_gram316 : Tree 11 := .close 54 0xa0848054a07354a250a28462a852a04240818671a321428021808240324084206420429682a5a28592a46194918282a142802180a940a24064204310429682a592a460849062408184a04280a240642092a491a46084408184a0a980428042a1a081a04190414210408184a1
private theorem box17503_4_gram316_checked : box17503_4_gram316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram315_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram316_run (by decide +kernel)

private def box17503_4_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram315_right.bind (run row17503Orientation.signs 8 0x92a1a980a04190414081867191a461a484a1))).map Grid.toRows)
private def box17503_4_gram317_run0 : Option (Grid 11) := box17503_4_gram317_run0Rows.map Grid.ofRows
private theorem box17503_4_gram317_run0_eq : (box17503_4_gram315_right.bind (run row17503Orientation.signs 8 0x92a1a980a04190414081867191a461a484a1)) = box17503_4_gram317_run0 := by decide +kernel

private def box17503_4_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram317_run0.bind (run row17503Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box17503_4_gram317_run8 : Option (Grid 11) := box17503_4_gram317_run8Rows.map Grid.ofRows
private theorem box17503_4_gram317_run8_eq : (box17503_4_gram317_run0.bind (run row17503Orientation.signs 1 0x92a1)) = box17503_4_gram317_run8 := by decide +kernel

private theorem box17503_4_gram317_run : box17503_4_gram315_right.bind (run row17503Orientation.signs 9 0x92a1a980a04190414081867191a461a484a1) = box17503_4_gram317_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x92a1a980a04190414081867191a461a484a1 box17503_4_gram317_run0_eq (box17503_4_gram317_run8_eq)

private def box17503_4_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram317_run8 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram317_left : Option (Grid 11) := box17503_4_gram317_leftRows.map Grid.ofRows
private theorem box17503_4_gram317_left_eq : splitChild? row17503Orientation.signs box17503_4_gram317_run8 0 0 8 10 (-170735203596236) false = box17503_4_gram317_left := by decide +kernel

private def box17503_4_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram317_run8 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram317_right : Option (Grid 11) := box17503_4_gram317_rightRows.map Grid.ofRows
private theorem box17503_4_gram317_right_eq : splitChild? row17503Orientation.signs box17503_4_gram317_run8 0 0 8 10 (-170735203596236) true = box17503_4_gram317_right := by decide +kernel

private def box17503_4_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram317_left.bind (run row17503Orientation.signs 8 0x8042408142808420429692a4408184a042806420429692a46084408184a0a9804280642042814081a041904184a04210408184a0))).map Grid.toRows)
private def box17503_4_gram318_run0 : Option (Grid 11) := box17503_4_gram318_run0Rows.map Grid.ofRows
private theorem box17503_4_gram318_run0_eq : (box17503_4_gram317_left.bind (run row17503Orientation.signs 8 0x8042408142808420429692a4408184a042806420429692a46084408184a0a9804280642042814081a041904184a04210408184a0)) = box17503_4_gram318_run0 := by decide +kernel

private def box17503_4_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram318_run0.bind (run row17503Orientation.signs 8 0x8042408142808420429692a4408184a042806420429692a46084408184a0a98042806420))).map Grid.toRows)
private def box17503_4_gram318_run8 : Option (Grid 11) := box17503_4_gram318_run8Rows.map Grid.ofRows
private theorem box17503_4_gram318_run8_eq : (box17503_4_gram318_run0.bind (run row17503Orientation.signs 8 0x8042408142808420429692a4408184a042806420429692a46084408184a0a98042806420)) = box17503_4_gram318_run8 := by decide +kernel

private def box17503_4_gram318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram318_run8.bind (run row17503Orientation.signs 8 0x8042408142808420429692a4408184a042806420))).map Grid.toRows)
private def box17503_4_gram318_run16 : Option (Grid 11) := box17503_4_gram318_run16Rows.map Grid.ofRows
private theorem box17503_4_gram318_run16_eq : (box17503_4_gram318_run8.bind (run row17503Orientation.signs 8 0x8042408142808420429692a4408184a042806420)) = box17503_4_gram318_run16 := by decide +kernel

private def box17503_4_gram318_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram318_run16.bind (run row17503Orientation.signs 2 0x80424081))).map Grid.toRows)
private def box17503_4_gram318_run24 : Option (Grid 11) := box17503_4_gram318_run24Rows.map Grid.ofRows
private theorem box17503_4_gram318_run24_eq : (box17503_4_gram318_run16.bind (run row17503Orientation.signs 2 0x80424081)) = box17503_4_gram318_run24 := by decide +kernel

private theorem box17503_4_gram318_run : box17503_4_gram317_left.bind (run row17503Orientation.signs 26 0x8042408142808420429692a4408184a042806420429692a46084408184a0a9804280642042814081a041904184a04210408184a0) = box17503_4_gram318_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8042408142808420429692a4408184a042806420429692a46084408184a0a9804280642042814081a041904184a04210408184a0 box17503_4_gram318_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8042408142808420429692a4408184a042806420429692a46084408184a0a98042806420 box17503_4_gram318_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8042408142808420429692a4408184a042806420 box17503_4_gram318_run16_eq (box17503_4_gram318_run24_eq)))

def box17503_4_gram318 : Tree 11 := .close 26 0x8042408142808420429692a4408184a042806420429692a46084408184a0a9804280642042814081a041904184a04210408184a0
private theorem box17503_4_gram318_checked : box17503_4_gram318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram317_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram318_run (by decide +kernel)

private def box17503_4_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram317_right.bind (run row17503Orientation.signs 2 0x518353a8))).map Grid.toRows)
private def box17503_4_gram319_run0 : Option (Grid 11) := box17503_4_gram319_run0Rows.map Grid.ofRows
private theorem box17503_4_gram319_run0_eq : (box17503_4_gram317_right.bind (run row17503Orientation.signs 2 0x518353a8)) = box17503_4_gram319_run0 := by decide +kernel

private theorem box17503_4_gram319_run : box17503_4_gram317_right.bind (run row17503Orientation.signs 2 0x518353a8) = box17503_4_gram319_run0 :=
  box17503_4_gram319_run0_eq

private def box17503_4_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram319_run0 0 0 1 8 (22691790961628) false).map Grid.toRows)
private def box17503_4_gram319_left : Option (Grid 11) := box17503_4_gram319_leftRows.map Grid.ofRows
private theorem box17503_4_gram319_left_eq : splitChild? row17503Orientation.signs box17503_4_gram319_run0 0 0 1 8 (22691790961628) false = box17503_4_gram319_left := by decide +kernel

private def box17503_4_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram319_run0 0 0 1 8 (22691790961628) true).map Grid.toRows)
private def box17503_4_gram319_right : Option (Grid 11) := box17503_4_gram319_rightRows.map Grid.ofRows
private theorem box17503_4_gram319_right_eq : splitChild? row17503Orientation.signs box17503_4_gram319_run0 0 0 1 8 (22691790961628) true = box17503_4_gram319_right := by decide +kernel

private def box17503_4_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram319_left.bind (run row17503Orientation.signs 3 0x81a787a18731))).map Grid.toRows)
private def box17503_4_gram320_run0 : Option (Grid 11) := box17503_4_gram320_run0Rows.map Grid.ofRows
private theorem box17503_4_gram320_run0_eq : (box17503_4_gram319_left.bind (run row17503Orientation.signs 3 0x81a787a18731)) = box17503_4_gram320_run0 := by decide +kernel

private theorem box17503_4_gram320_run : box17503_4_gram319_left.bind (run row17503Orientation.signs 3 0x81a787a18731) = box17503_4_gram320_run0 :=
  box17503_4_gram320_run0_eq

def box17503_4_gram320 : Tree 11 := .close 3 0x81a787a18731
private theorem box17503_4_gram320_checked : box17503_4_gram320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram319_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram320_run (by decide +kernel)

private def box17503_4_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram319_right.bind (run row17503Orientation.signs 8 0x86408620821021a882a5a285809460949084825490626452605254a19281428140818671825184a042a021806520612051a850a8608450a284a1a0819081408180312180))).map Grid.toRows)
private def box17503_4_gram321_run0 : Option (Grid 11) := box17503_4_gram321_run0Rows.map Grid.ofRows
private theorem box17503_4_gram321_run0_eq : (box17503_4_gram319_right.bind (run row17503Orientation.signs 8 0x86408620821021a882a5a285809460949084825490626452605254a19281428140818671825184a042a021806520612051a850a8608450a284a1a0819081408180312180)) = box17503_4_gram321_run0 := by decide +kernel

private def box17503_4_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram321_run0.bind (run row17503Orientation.signs 8 0x86408620821021a882a5a285809460949084825490626452605254a19281428140818671825184a042a021806520612051a850a8))).map Grid.toRows)
private def box17503_4_gram321_run8 : Option (Grid 11) := box17503_4_gram321_run8Rows.map Grid.ofRows
private theorem box17503_4_gram321_run8_eq : (box17503_4_gram321_run0.bind (run row17503Orientation.signs 8 0x86408620821021a882a5a285809460949084825490626452605254a19281428140818671825184a042a021806520612051a850a8)) = box17503_4_gram321_run8 := by decide +kernel

private def box17503_4_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram321_run8.bind (run row17503Orientation.signs 8 0x86408620821021a882a5a285809460949084825490626452605254a19281428140818671))).map Grid.toRows)
private def box17503_4_gram321_run16 : Option (Grid 11) := box17503_4_gram321_run16Rows.map Grid.ofRows
private theorem box17503_4_gram321_run16_eq : (box17503_4_gram321_run8.bind (run row17503Orientation.signs 8 0x86408620821021a882a5a285809460949084825490626452605254a19281428140818671)) = box17503_4_gram321_run16 := by decide +kernel

private def box17503_4_gram321_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram321_run16.bind (run row17503Orientation.signs 8 0x86408620821021a882a5a2858094609490848254))).map Grid.toRows)
private def box17503_4_gram321_run24 : Option (Grid 11) := box17503_4_gram321_run24Rows.map Grid.ofRows
private theorem box17503_4_gram321_run24_eq : (box17503_4_gram321_run16.bind (run row17503Orientation.signs 8 0x86408620821021a882a5a2858094609490848254)) = box17503_4_gram321_run24 := by decide +kernel

private def box17503_4_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram321_run24.bind (run row17503Orientation.signs 2 0x86408620))).map Grid.toRows)
private def box17503_4_gram321_run32 : Option (Grid 11) := box17503_4_gram321_run32Rows.map Grid.ofRows
private theorem box17503_4_gram321_run32_eq : (box17503_4_gram321_run24.bind (run row17503Orientation.signs 2 0x86408620)) = box17503_4_gram321_run32 := by decide +kernel

private theorem box17503_4_gram321_run : box17503_4_gram319_right.bind (run row17503Orientation.signs 34 0x86408620821021a882a5a285809460949084825490626452605254a19281428140818671825184a042a021806520612051a850a8608450a284a1a0819081408180312180) = box17503_4_gram321_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x86408620821021a882a5a285809460949084825490626452605254a19281428140818671825184a042a021806520612051a850a8608450a284a1a0819081408180312180 box17503_4_gram321_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x86408620821021a882a5a285809460949084825490626452605254a19281428140818671825184a042a021806520612051a850a8 box17503_4_gram321_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x86408620821021a882a5a285809460949084825490626452605254a19281428140818671 box17503_4_gram321_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x86408620821021a882a5a2858094609490848254 box17503_4_gram321_run24_eq (box17503_4_gram321_run32_eq))))

def box17503_4_gram321 : Tree 11 := .close 34 0x86408620821021a882a5a285809460949084825490626452605254a19281428140818671825184a042a021806520612051a850a8608450a284a1a0819081408180312180
private theorem box17503_4_gram321_checked : box17503_4_gram321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram319_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram321_run (by decide +kernel)

def box17503_4_gram319 : Tree 11 := .split 2 0x518353a8 1 8 (22691790961628) box17503_4_gram320 box17503_4_gram321
private theorem box17503_4_gram319_checked : box17503_4_gram319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram317_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram319_run box17503_4_gram319_left_eq box17503_4_gram319_right_eq box17503_4_gram320_checked box17503_4_gram321_checked

def box17503_4_gram317 : Tree 11 := .split 9 0x92a1a980a04190414081867191a461a484a1 8 10 (-170735203596236) box17503_4_gram318 box17503_4_gram319
private theorem box17503_4_gram317_checked : box17503_4_gram317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram315_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram317_run box17503_4_gram317_left_eq box17503_4_gram317_right_eq box17503_4_gram318_checked box17503_4_gram319_checked

def box17503_4_gram315 : Tree 11 := .split 7 0x8671612090769781708187312180 1 10 (119471492268051) box17503_4_gram316 box17503_4_gram317
private theorem box17503_4_gram315_checked : box17503_4_gram315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram314_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram315_run box17503_4_gram315_left_eq box17503_4_gram315_right_eq box17503_4_gram316_checked box17503_4_gram317_checked

private def box17503_4_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram314_right.bind (run row17503Orientation.signs 3 0x321021808031))).map Grid.toRows)
private def box17503_4_gram322_run0 : Option (Grid 11) := box17503_4_gram322_run0Rows.map Grid.ofRows
private theorem box17503_4_gram322_run0_eq : (box17503_4_gram314_right.bind (run row17503Orientation.signs 3 0x321021808031)) = box17503_4_gram322_run0 := by decide +kernel

private theorem box17503_4_gram322_run : box17503_4_gram314_right.bind (run row17503Orientation.signs 3 0x321021808031) = box17503_4_gram322_run0 :=
  box17503_4_gram322_run0_eq

private def box17503_4_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram322_run0 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram322_left : Option (Grid 11) := box17503_4_gram322_leftRows.map Grid.ofRows
private theorem box17503_4_gram322_left_eq : splitChild? row17503Orientation.signs box17503_4_gram322_run0 0 0 1 10 (119471492268051) false = box17503_4_gram322_left := by decide +kernel

private def box17503_4_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram322_run0 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram322_right : Option (Grid 11) := box17503_4_gram322_rightRows.map Grid.ofRows
private theorem box17503_4_gram322_right_eq : splitChild? row17503Orientation.signs box17503_4_gram322_run0 0 0 1 10 (119471492268051) true = box17503_4_gram322_right := by decide +kernel

private def box17503_4_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram322_left.bind (run row17503Orientation.signs 4 0x42a14210408184a1))).map Grid.toRows)
private def box17503_4_gram323_run0 : Option (Grid 11) := box17503_4_gram323_run0Rows.map Grid.ofRows
private theorem box17503_4_gram323_run0_eq : (box17503_4_gram322_left.bind (run row17503Orientation.signs 4 0x42a14210408184a1)) = box17503_4_gram323_run0 := by decide +kernel

private theorem box17503_4_gram323_run : box17503_4_gram322_left.bind (run row17503Orientation.signs 4 0x42a14210408184a1) = box17503_4_gram323_run0 :=
  box17503_4_gram323_run0_eq

private def box17503_4_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram323_run0 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram323_left : Option (Grid 11) := box17503_4_gram323_leftRows.map Grid.ofRows
private theorem box17503_4_gram323_left_eq : splitChild? row17503Orientation.signs box17503_4_gram323_run0 0 0 8 10 (-170735203596236) false = box17503_4_gram323_left := by decide +kernel

private def box17503_4_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram323_run0 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram323_right : Option (Grid 11) := box17503_4_gram323_rightRows.map Grid.ofRows
private theorem box17503_4_gram323_right_eq : splitChild? row17503Orientation.signs box17503_4_gram323_run0 0 0 8 10 (-170735203596236) true = box17503_4_gram323_right := by decide +kernel

private def box17503_4_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram323_left.bind (run row17503Orientation.signs 3 0x904184a0a041))).map Grid.toRows)
private def box17503_4_gram324_run0 : Option (Grid 11) := box17503_4_gram324_run0Rows.map Grid.ofRows
private theorem box17503_4_gram324_run0_eq : (box17503_4_gram323_left.bind (run row17503Orientation.signs 3 0x904184a0a041)) = box17503_4_gram324_run0 := by decide +kernel

private theorem box17503_4_gram324_run : box17503_4_gram323_left.bind (run row17503Orientation.signs 3 0x904184a0a041) = box17503_4_gram324_run0 :=
  box17503_4_gram324_run0_eq

private def box17503_4_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram324_run0 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram324_left : Option (Grid 11) := box17503_4_gram324_leftRows.map Grid.ofRows
private theorem box17503_4_gram324_left_eq : splitChild? row17503Orientation.signs box17503_4_gram324_run0 0 0 1 8 (72313296189828) false = box17503_4_gram324_left := by decide +kernel

private def box17503_4_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram324_run0 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram324_right : Option (Grid 11) := box17503_4_gram324_rightRows.map Grid.ofRows
private theorem box17503_4_gram324_right_eq : splitChild? row17503Orientation.signs box17503_4_gram324_run0 0 0 1 8 (72313296189828) true = box17503_4_gram324_right := by decide +kernel

private def box17503_4_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram324_left.bind (run row17503Orientation.signs 8 0x60737063608263726072634272a1a281328186718721428021808240324064207296429682a5a28592a470a46194918482546052543297a174a1438184a0a9804280642050a8918484a174814281a081408180312180))).map Grid.toRows)
private def box17503_4_gram325_run0 : Option (Grid 11) := box17503_4_gram325_run0Rows.map Grid.ofRows
private theorem box17503_4_gram325_run0_eq : (box17503_4_gram324_left.bind (run row17503Orientation.signs 8 0x60737063608263726072634272a1a281328186718721428021808240324064207296429682a5a28592a470a46194918482546052543297a174a1438184a0a9804280642050a8918484a174814281a081408180312180)) = box17503_4_gram325_run0 := by decide +kernel

private def box17503_4_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram325_run0.bind (run row17503Orientation.signs 8 0x60737063608263726072634272a1a281328186718721428021808240324064207296429682a5a28592a470a46194918482546052543297a174a1438184a0a9804280642050a8))).map Grid.toRows)
private def box17503_4_gram325_run8 : Option (Grid 11) := box17503_4_gram325_run8Rows.map Grid.ofRows
private theorem box17503_4_gram325_run8_eq : (box17503_4_gram325_run0.bind (run row17503Orientation.signs 8 0x60737063608263726072634272a1a281328186718721428021808240324064207296429682a5a28592a470a46194918482546052543297a174a1438184a0a9804280642050a8)) = box17503_4_gram325_run8 := by decide +kernel

private def box17503_4_gram325_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram325_run8.bind (run row17503Orientation.signs 8 0x60737063608263726072634272a1a281328186718721428021808240324064207296429682a5a28592a470a461949184825460525432))).map Grid.toRows)
private def box17503_4_gram325_run16 : Option (Grid 11) := box17503_4_gram325_run16Rows.map Grid.ofRows
private theorem box17503_4_gram325_run16_eq : (box17503_4_gram325_run8.bind (run row17503Orientation.signs 8 0x60737063608263726072634272a1a281328186718721428021808240324064207296429682a5a28592a470a461949184825460525432)) = box17503_4_gram325_run16 := by decide +kernel

private def box17503_4_gram325_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram325_run16.bind (run row17503Orientation.signs 8 0x60737063608263726072634272a1a281328186718721428021808240324064207296429682a5))).map Grid.toRows)
private def box17503_4_gram325_run24 : Option (Grid 11) := box17503_4_gram325_run24Rows.map Grid.ofRows
private theorem box17503_4_gram325_run24_eq : (box17503_4_gram325_run16.bind (run row17503Orientation.signs 8 0x60737063608263726072634272a1a281328186718721428021808240324064207296429682a5)) = box17503_4_gram325_run24 := by decide +kernel

private def box17503_4_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram325_run24.bind (run row17503Orientation.signs 8 0x60737063608263726072634272a1a281328186718721))).map Grid.toRows)
private def box17503_4_gram325_run32 : Option (Grid 11) := box17503_4_gram325_run32Rows.map Grid.ofRows
private theorem box17503_4_gram325_run32_eq : (box17503_4_gram325_run24.bind (run row17503Orientation.signs 8 0x60737063608263726072634272a1a281328186718721)) = box17503_4_gram325_run32 := by decide +kernel

private def box17503_4_gram325_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram325_run32.bind (run row17503Orientation.signs 3 0x607370636082))).map Grid.toRows)
private def box17503_4_gram325_run40 : Option (Grid 11) := box17503_4_gram325_run40Rows.map Grid.ofRows
private theorem box17503_4_gram325_run40_eq : (box17503_4_gram325_run32.bind (run row17503Orientation.signs 3 0x607370636082)) = box17503_4_gram325_run40 := by decide +kernel

private theorem box17503_4_gram325_run : box17503_4_gram324_left.bind (run row17503Orientation.signs 43 0x60737063608263726072634272a1a281328186718721428021808240324064207296429682a5a28592a470a46194918482546052543297a174a1438184a0a9804280642050a8918484a174814281a081408180312180) = box17503_4_gram325_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x60737063608263726072634272a1a281328186718721428021808240324064207296429682a5a28592a470a46194918482546052543297a174a1438184a0a9804280642050a8918484a174814281a081408180312180 box17503_4_gram325_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x60737063608263726072634272a1a281328186718721428021808240324064207296429682a5a28592a470a46194918482546052543297a174a1438184a0a9804280642050a8 box17503_4_gram325_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x60737063608263726072634272a1a281328186718721428021808240324064207296429682a5a28592a470a461949184825460525432 box17503_4_gram325_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x60737063608263726072634272a1a281328186718721428021808240324064207296429682a5 box17503_4_gram325_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x60737063608263726072634272a1a281328186718721 box17503_4_gram325_run32_eq (box17503_4_gram325_run40_eq)))))

def box17503_4_gram325 : Tree 11 := .close 43 0x60737063608263726072634272a1a281328186718721428021808240324064207296429682a5a28592a470a46194918482546052543297a174a1438184a0a9804280642050a8918484a174814281a081408180312180
private theorem box17503_4_gram325_checked : box17503_4_gram325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram324_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram325_run (by decide +kernel)

private def box17503_4_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram324_right.bind (run row17503Orientation.signs 8 0x42766420729697a174a192a172a1a9804280218082a5a28591847481408182318031))).map Grid.toRows)
private def box17503_4_gram326_run0 : Option (Grid 11) := box17503_4_gram326_run0Rows.map Grid.ofRows
private theorem box17503_4_gram326_run0_eq : (box17503_4_gram324_right.bind (run row17503Orientation.signs 8 0x42766420729697a174a192a172a1a9804280218082a5a28591847481408182318031)) = box17503_4_gram326_run0 := by decide +kernel

private def box17503_4_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram326_run0.bind (run row17503Orientation.signs 8 0x42766420729697a174a192a172a1a9804280))).map Grid.toRows)
private def box17503_4_gram326_run8 : Option (Grid 11) := box17503_4_gram326_run8Rows.map Grid.ofRows
private theorem box17503_4_gram326_run8_eq : (box17503_4_gram326_run0.bind (run row17503Orientation.signs 8 0x42766420729697a174a192a172a1a9804280)) = box17503_4_gram326_run8 := by decide +kernel

private def box17503_4_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram326_run8.bind (run row17503Orientation.signs 1 0x4276))).map Grid.toRows)
private def box17503_4_gram326_run16 : Option (Grid 11) := box17503_4_gram326_run16Rows.map Grid.ofRows
private theorem box17503_4_gram326_run16_eq : (box17503_4_gram326_run8.bind (run row17503Orientation.signs 1 0x4276)) = box17503_4_gram326_run16 := by decide +kernel

private theorem box17503_4_gram326_run : box17503_4_gram324_right.bind (run row17503Orientation.signs 17 0x42766420729697a174a192a172a1a9804280218082a5a28591847481408182318031) = box17503_4_gram326_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x42766420729697a174a192a172a1a9804280218082a5a28591847481408182318031 box17503_4_gram326_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x42766420729697a174a192a172a1a9804280 box17503_4_gram326_run8_eq (box17503_4_gram326_run16_eq))

def box17503_4_gram326 : Tree 11 := .close 17 0x42766420729697a174a192a172a1a9804280218082a5a28591847481408182318031
private theorem box17503_4_gram326_checked : box17503_4_gram326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram324_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram326_run (by decide +kernel)

def box17503_4_gram324 : Tree 11 := .split 3 0x904184a0a041 1 8 (72313296189828) box17503_4_gram325 box17503_4_gram326
private theorem box17503_4_gram324_checked : box17503_4_gram324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram323_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram324_run box17503_4_gram324_left_eq box17503_4_gram324_right_eq box17503_4_gram325_checked box17503_4_gram326_checked

private def box17503_4_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram323_right.bind (run row17503Orientation.signs 4 0x92a4a98042809041))).map Grid.toRows)
private def box17503_4_gram327_run0 : Option (Grid 11) := box17503_4_gram327_run0Rows.map Grid.ofRows
private theorem box17503_4_gram327_run0_eq : (box17503_4_gram323_right.bind (run row17503Orientation.signs 4 0x92a4a98042809041)) = box17503_4_gram327_run0 := by decide +kernel

private theorem box17503_4_gram327_run : box17503_4_gram323_right.bind (run row17503Orientation.signs 4 0x92a4a98042809041) = box17503_4_gram327_run0 :=
  box17503_4_gram327_run0_eq

private def box17503_4_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram327_run0 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram327_left : Option (Grid 11) := box17503_4_gram327_leftRows.map Grid.ofRows
private theorem box17503_4_gram327_left_eq : splitChild? row17503Orientation.signs box17503_4_gram327_run0 0 0 1 8 (72313296189828) false = box17503_4_gram327_left := by decide +kernel

private def box17503_4_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram327_run0 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram327_right : Option (Grid 11) := box17503_4_gram327_rightRows.map Grid.ofRows
private theorem box17503_4_gram327_right_eq : splitChild? row17503Orientation.signs box17503_4_gram327_run0 0 0 1 8 (72313296189828) true = box17503_4_gram327_right := by decide +kernel

private def box17503_4_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram327_left.bind (run row17503Orientation.signs 8 0x1083805282a12180a24050a850a2a081a0418031))).map Grid.toRows)
private def box17503_4_gram328_run0 : Option (Grid 11) := box17503_4_gram328_run0Rows.map Grid.ofRows
private theorem box17503_4_gram328_run0_eq : (box17503_4_gram327_left.bind (run row17503Orientation.signs 8 0x1083805282a12180a24050a850a2a081a0418031)) = box17503_4_gram328_run0 := by decide +kernel

private def box17503_4_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram328_run0.bind (run row17503Orientation.signs 2 0x10838052))).map Grid.toRows)
private def box17503_4_gram328_run8 : Option (Grid 11) := box17503_4_gram328_run8Rows.map Grid.ofRows
private theorem box17503_4_gram328_run8_eq : (box17503_4_gram328_run0.bind (run row17503Orientation.signs 2 0x10838052)) = box17503_4_gram328_run8 := by decide +kernel

private theorem box17503_4_gram328_run : box17503_4_gram327_left.bind (run row17503Orientation.signs 10 0x1083805282a12180a24050a850a2a081a0418031) = box17503_4_gram328_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x1083805282a12180a24050a850a2a081a0418031 box17503_4_gram328_run0_eq (box17503_4_gram328_run8_eq)

def box17503_4_gram328 : Tree 11 := .close 10 0x1083805282a12180a24050a850a2a081a0418031
private theorem box17503_4_gram328_checked : box17503_4_gram328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram327_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram328_run (by decide +kernel)

private def box17503_4_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram327_right.bind (run row17503Orientation.signs 8 0x746274a172a164804280862042987296927682a5a28560848692605272a17481a2819281408184a082a0218050a882a5a285a0814081a04182318031))).map Grid.toRows)
private def box17503_4_gram329_run0 : Option (Grid 11) := box17503_4_gram329_run0Rows.map Grid.ofRows
private theorem box17503_4_gram329_run0_eq : (box17503_4_gram327_right.bind (run row17503Orientation.signs 8 0x746274a172a164804280862042987296927682a5a28560848692605272a17481a2819281408184a082a0218050a882a5a285a0814081a04182318031)) = box17503_4_gram329_run0 := by decide +kernel

private def box17503_4_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram329_run0.bind (run row17503Orientation.signs 8 0x746274a172a164804280862042987296927682a5a28560848692605272a17481a2819281408184a082a02180))).map Grid.toRows)
private def box17503_4_gram329_run8 : Option (Grid 11) := box17503_4_gram329_run8Rows.map Grid.ofRows
private theorem box17503_4_gram329_run8_eq : (box17503_4_gram329_run0.bind (run row17503Orientation.signs 8 0x746274a172a164804280862042987296927682a5a28560848692605272a17481a2819281408184a082a02180)) = box17503_4_gram329_run8 := by decide +kernel

private def box17503_4_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram329_run8.bind (run row17503Orientation.signs 8 0x746274a172a164804280862042987296927682a5a285608486926052))).map Grid.toRows)
private def box17503_4_gram329_run16 : Option (Grid 11) := box17503_4_gram329_run16Rows.map Grid.ofRows
private theorem box17503_4_gram329_run16_eq : (box17503_4_gram329_run8.bind (run row17503Orientation.signs 8 0x746274a172a164804280862042987296927682a5a285608486926052)) = box17503_4_gram329_run16 := by decide +kernel

private def box17503_4_gram329_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram329_run16.bind (run row17503Orientation.signs 6 0x746274a172a1648042808620))).map Grid.toRows)
private def box17503_4_gram329_run24 : Option (Grid 11) := box17503_4_gram329_run24Rows.map Grid.ofRows
private theorem box17503_4_gram329_run24_eq : (box17503_4_gram329_run16.bind (run row17503Orientation.signs 6 0x746274a172a1648042808620)) = box17503_4_gram329_run24 := by decide +kernel

private theorem box17503_4_gram329_run : box17503_4_gram327_right.bind (run row17503Orientation.signs 30 0x746274a172a164804280862042987296927682a5a28560848692605272a17481a2819281408184a082a0218050a882a5a285a0814081a04182318031) = box17503_4_gram329_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x746274a172a164804280862042987296927682a5a28560848692605272a17481a2819281408184a082a0218050a882a5a285a0814081a04182318031 box17503_4_gram329_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x746274a172a164804280862042987296927682a5a28560848692605272a17481a2819281408184a082a02180 box17503_4_gram329_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x746274a172a164804280862042987296927682a5a285608486926052 box17503_4_gram329_run16_eq (box17503_4_gram329_run24_eq)))

def box17503_4_gram329 : Tree 11 := .close 30 0x746274a172a164804280862042987296927682a5a28560848692605272a17481a2819281408184a082a0218050a882a5a285a0814081a04182318031
private theorem box17503_4_gram329_checked : box17503_4_gram329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram327_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram329_run (by decide +kernel)

def box17503_4_gram327 : Tree 11 := .split 4 0x92a4a98042809041 1 8 (72313296189828) box17503_4_gram328 box17503_4_gram329
private theorem box17503_4_gram327_checked : box17503_4_gram327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram323_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram327_run box17503_4_gram327_left_eq box17503_4_gram327_right_eq box17503_4_gram328_checked box17503_4_gram329_checked

def box17503_4_gram323 : Tree 11 := .split 4 0x42a14210408184a1 8 10 (-170735203596236) box17503_4_gram324 box17503_4_gram327
private theorem box17503_4_gram323_checked : box17503_4_gram323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram322_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram323_run box17503_4_gram323_left_eq box17503_4_gram323_right_eq box17503_4_gram324_checked box17503_4_gram327_checked

private def box17503_4_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram322_right.bind (run row17503Orientation.signs 5 0x42a14210408191a484a1))).map Grid.toRows)
private def box17503_4_gram330_run0 : Option (Grid 11) := box17503_4_gram330_run0Rows.map Grid.ofRows
private theorem box17503_4_gram330_run0_eq : (box17503_4_gram322_right.bind (run row17503Orientation.signs 5 0x42a14210408191a484a1)) = box17503_4_gram330_run0 := by decide +kernel

private theorem box17503_4_gram330_run : box17503_4_gram322_right.bind (run row17503Orientation.signs 5 0x42a14210408191a484a1) = box17503_4_gram330_run0 :=
  box17503_4_gram330_run0_eq

private def box17503_4_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram330_run0 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram330_left : Option (Grid 11) := box17503_4_gram330_leftRows.map Grid.ofRows
private theorem box17503_4_gram330_left_eq : splitChild? row17503Orientation.signs box17503_4_gram330_run0 0 0 8 10 (-170735203596236) false = box17503_4_gram330_left := by decide +kernel

private def box17503_4_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram330_run0 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram330_right : Option (Grid 11) := box17503_4_gram330_rightRows.map Grid.ofRows
private theorem box17503_4_gram330_right_eq : splitChild? row17503Orientation.signs box17503_4_gram330_run0 0 0 8 10 (-170735203596236) true = box17503_4_gram330_right := by decide +kernel

private def box17503_4_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram330_left.bind (run row17503Orientation.signs 8 0x84a053a8a385a0419041408153a891a8a38584a1))).map Grid.toRows)
private def box17503_4_gram331_run0 : Option (Grid 11) := box17503_4_gram331_run0Rows.map Grid.ofRows
private theorem box17503_4_gram331_run0_eq : (box17503_4_gram330_left.bind (run row17503Orientation.signs 8 0x84a053a8a385a0419041408153a891a8a38584a1)) = box17503_4_gram331_run0 := by decide +kernel

private def box17503_4_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram331_run0.bind (run row17503Orientation.signs 2 0x84a053a8))).map Grid.toRows)
private def box17503_4_gram331_run8 : Option (Grid 11) := box17503_4_gram331_run8Rows.map Grid.ofRows
private theorem box17503_4_gram331_run8_eq : (box17503_4_gram331_run0.bind (run row17503Orientation.signs 2 0x84a053a8)) = box17503_4_gram331_run8 := by decide +kernel

private theorem box17503_4_gram331_run : box17503_4_gram330_left.bind (run row17503Orientation.signs 10 0x84a053a8a385a0419041408153a891a8a38584a1) = box17503_4_gram331_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x84a053a8a385a0419041408153a891a8a38584a1 box17503_4_gram331_run0_eq (box17503_4_gram331_run8_eq)

private def box17503_4_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram331_run8 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram331_left : Option (Grid 11) := box17503_4_gram331_leftRows.map Grid.ofRows
private theorem box17503_4_gram331_left_eq : splitChild? row17503Orientation.signs box17503_4_gram331_run8 0 0 1 8 (72313296189828) false = box17503_4_gram331_left := by decide +kernel

private def box17503_4_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram331_run8 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram331_right : Option (Grid 11) := box17503_4_gram331_rightRows.map Grid.ofRows
private theorem box17503_4_gram331_right_eq : splitChild? row17503Orientation.signs box17503_4_gram331_run8 0 0 1 8 (72313296189828) true = box17503_4_gram331_right := by decide +kernel

private def box17503_4_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram331_left.bind (run row17503Orientation.signs 8 0x2176618464538692659295826372846254324381928172813281867172618721842142802180824032408420612053a87296429682a5a385a28592a4619491848254543243814081a32184a0a980428021806420321053a884a14281908140818031a3212180))).map Grid.toRows)
private def box17503_4_gram332_run0 : Option (Grid 11) := box17503_4_gram332_run0Rows.map Grid.ofRows
private theorem box17503_4_gram332_run0_eq : (box17503_4_gram331_left.bind (run row17503Orientation.signs 8 0x2176618464538692659295826372846254324381928172813281867172618721842142802180824032408420612053a87296429682a5a385a28592a4619491848254543243814081a32184a0a980428021806420321053a884a14281908140818031a3212180)) = box17503_4_gram332_run0 := by decide +kernel

private def box17503_4_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram332_run0.bind (run row17503Orientation.signs 8 0x2176618464538692659295826372846254324381928172813281867172618721842142802180824032408420612053a87296429682a5a385a28592a4619491848254543243814081a32184a0a9804280218064203210))).map Grid.toRows)
private def box17503_4_gram332_run8 : Option (Grid 11) := box17503_4_gram332_run8Rows.map Grid.ofRows
private theorem box17503_4_gram332_run8_eq : (box17503_4_gram332_run0.bind (run row17503Orientation.signs 8 0x2176618464538692659295826372846254324381928172813281867172618721842142802180824032408420612053a87296429682a5a385a28592a4619491848254543243814081a32184a0a9804280218064203210)) = box17503_4_gram332_run8 := by decide +kernel

private def box17503_4_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram332_run8.bind (run row17503Orientation.signs 8 0x2176618464538692659295826372846254324381928172813281867172618721842142802180824032408420612053a87296429682a5a385a28592a461949184825454324381))).map Grid.toRows)
private def box17503_4_gram332_run16 : Option (Grid 11) := box17503_4_gram332_run16Rows.map Grid.ofRows
private theorem box17503_4_gram332_run16_eq : (box17503_4_gram332_run8.bind (run row17503Orientation.signs 8 0x2176618464538692659295826372846254324381928172813281867172618721842142802180824032408420612053a87296429682a5a385a28592a461949184825454324381)) = box17503_4_gram332_run16 := by decide +kernel

private def box17503_4_gram332_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram332_run16.bind (run row17503Orientation.signs 8 0x2176618464538692659295826372846254324381928172813281867172618721842142802180824032408420612053a87296429682a5))).map Grid.toRows)
private def box17503_4_gram332_run24 : Option (Grid 11) := box17503_4_gram332_run24Rows.map Grid.ofRows
private theorem box17503_4_gram332_run24_eq : (box17503_4_gram332_run16.bind (run row17503Orientation.signs 8 0x2176618464538692659295826372846254324381928172813281867172618721842142802180824032408420612053a87296429682a5)) = box17503_4_gram332_run24 := by decide +kernel

private def box17503_4_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram332_run24.bind (run row17503Orientation.signs 8 0x2176618464538692659295826372846254324381928172813281867172618721842142802180))).map Grid.toRows)
private def box17503_4_gram332_run32 : Option (Grid 11) := box17503_4_gram332_run32Rows.map Grid.ofRows
private theorem box17503_4_gram332_run32_eq : (box17503_4_gram332_run24.bind (run row17503Orientation.signs 8 0x2176618464538692659295826372846254324381928172813281867172618721842142802180)) = box17503_4_gram332_run32 := by decide +kernel

private def box17503_4_gram332_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram332_run32.bind (run row17503Orientation.signs 8 0x21766184645386926592958263728462543243819281))).map Grid.toRows)
private def box17503_4_gram332_run40 : Option (Grid 11) := box17503_4_gram332_run40Rows.map Grid.ofRows
private theorem box17503_4_gram332_run40_eq : (box17503_4_gram332_run32.bind (run row17503Orientation.signs 8 0x21766184645386926592958263728462543243819281)) = box17503_4_gram332_run40 := by decide +kernel

private def box17503_4_gram332_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram332_run40.bind (run row17503Orientation.signs 3 0x217661846453))).map Grid.toRows)
private def box17503_4_gram332_run48 : Option (Grid 11) := box17503_4_gram332_run48Rows.map Grid.ofRows
private theorem box17503_4_gram332_run48_eq : (box17503_4_gram332_run40.bind (run row17503Orientation.signs 3 0x217661846453)) = box17503_4_gram332_run48 := by decide +kernel

private theorem box17503_4_gram332_run : box17503_4_gram331_left.bind (run row17503Orientation.signs 51 0x2176618464538692659295826372846254324381928172813281867172618721842142802180824032408420612053a87296429682a5a385a28592a4619491848254543243814081a32184a0a980428021806420321053a884a14281908140818031a3212180) = box17503_4_gram332_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x2176618464538692659295826372846254324381928172813281867172618721842142802180824032408420612053a87296429682a5a385a28592a4619491848254543243814081a32184a0a980428021806420321053a884a14281908140818031a3212180 box17503_4_gram332_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x2176618464538692659295826372846254324381928172813281867172618721842142802180824032408420612053a87296429682a5a385a28592a4619491848254543243814081a32184a0a9804280218064203210 box17503_4_gram332_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x2176618464538692659295826372846254324381928172813281867172618721842142802180824032408420612053a87296429682a5a385a28592a461949184825454324381 box17503_4_gram332_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x2176618464538692659295826372846254324381928172813281867172618721842142802180824032408420612053a87296429682a5 box17503_4_gram332_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x2176618464538692659295826372846254324381928172813281867172618721842142802180 box17503_4_gram332_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x21766184645386926592958263728462543243819281 box17503_4_gram332_run40_eq (box17503_4_gram332_run48_eq))))))

def box17503_4_gram332 : Tree 11 := .close 51 0x2176618464538692659295826372846254324381928172813281867172618721842142802180824032408420612053a87296429682a5a385a28592a4619491848254543243814081a32184a0a980428021806420321053a884a14281908140818031a3212180
private theorem box17503_4_gram332_checked : box17503_4_gram332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram331_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram332_run (by decide +kernel)

private def box17503_4_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram331_right.bind (run row17503Orientation.signs 8 0x619461826152823164802180321021a9519882a5a28595a391a286926592958292a193818231a321a980218091a882a5a285a081908182318031))).map Grid.toRows)
private def box17503_4_gram333_run0 : Option (Grid 11) := box17503_4_gram333_run0Rows.map Grid.ofRows
private theorem box17503_4_gram333_run0_eq : (box17503_4_gram331_right.bind (run row17503Orientation.signs 8 0x619461826152823164802180321021a9519882a5a28595a391a286926592958292a193818231a321a980218091a882a5a285a081908182318031)) = box17503_4_gram333_run0 := by decide +kernel

private def box17503_4_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram333_run0.bind (run row17503Orientation.signs 8 0x619461826152823164802180321021a9519882a5a28595a391a286926592958292a193818231a321a980))).map Grid.toRows)
private def box17503_4_gram333_run8 : Option (Grid 11) := box17503_4_gram333_run8Rows.map Grid.ofRows
private theorem box17503_4_gram333_run8_eq : (box17503_4_gram333_run0.bind (run row17503Orientation.signs 8 0x619461826152823164802180321021a9519882a5a28595a391a286926592958292a193818231a321a980)) = box17503_4_gram333_run8 := by decide +kernel

private def box17503_4_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram333_run8.bind (run row17503Orientation.signs 8 0x619461826152823164802180321021a9519882a5a28595a391a2))).map Grid.toRows)
private def box17503_4_gram333_run16 : Option (Grid 11) := box17503_4_gram333_run16Rows.map Grid.ofRows
private theorem box17503_4_gram333_run16_eq : (box17503_4_gram333_run8.bind (run row17503Orientation.signs 8 0x619461826152823164802180321021a9519882a5a28595a391a2)) = box17503_4_gram333_run16 := by decide +kernel

private def box17503_4_gram333_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram333_run16.bind (run row17503Orientation.signs 5 0x61946182615282316480))).map Grid.toRows)
private def box17503_4_gram333_run24 : Option (Grid 11) := box17503_4_gram333_run24Rows.map Grid.ofRows
private theorem box17503_4_gram333_run24_eq : (box17503_4_gram333_run16.bind (run row17503Orientation.signs 5 0x61946182615282316480)) = box17503_4_gram333_run24 := by decide +kernel

private theorem box17503_4_gram333_run : box17503_4_gram331_right.bind (run row17503Orientation.signs 29 0x619461826152823164802180321021a9519882a5a28595a391a286926592958292a193818231a321a980218091a882a5a285a081908182318031) = box17503_4_gram333_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x619461826152823164802180321021a9519882a5a28595a391a286926592958292a193818231a321a980218091a882a5a285a081908182318031 box17503_4_gram333_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x619461826152823164802180321021a9519882a5a28595a391a286926592958292a193818231a321a980 box17503_4_gram333_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x619461826152823164802180321021a9519882a5a28595a391a2 box17503_4_gram333_run16_eq (box17503_4_gram333_run24_eq)))

def box17503_4_gram333 : Tree 11 := .close 29 0x619461826152823164802180321021a9519882a5a28595a391a286926592958292a193818231a321a980218091a882a5a285a081908182318031
private theorem box17503_4_gram333_checked : box17503_4_gram333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram331_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram333_run (by decide +kernel)

def box17503_4_gram331 : Tree 11 := .split 10 0x84a053a8a385a0419041408153a891a8a38584a1 1 8 (72313296189828) box17503_4_gram332 box17503_4_gram333
private theorem box17503_4_gram331_checked : box17503_4_gram331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram330_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram331_run box17503_4_gram331_left_eq box17503_4_gram331_right_eq box17503_4_gram332_checked box17503_4_gram333_checked

private theorem box17503_4_gram334_run : box17503_4_gram330_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram330_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram330_right

private def box17503_4_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram330_right 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram334_left : Option (Grid 11) := box17503_4_gram334_leftRows.map Grid.ofRows
private theorem box17503_4_gram334_left_eq : splitChild? row17503Orientation.signs box17503_4_gram330_right 0 0 1 8 (72313296189828) false = box17503_4_gram334_left := by decide +kernel

private def box17503_4_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram330_right 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram334_right : Option (Grid 11) := box17503_4_gram334_rightRows.map Grid.ofRows
private theorem box17503_4_gram334_right_eq : splitChild? row17503Orientation.signs box17503_4_gram330_right 0 0 1 8 (72313296189828) true = box17503_4_gram334_right := by decide +kernel

private def box17503_4_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram334_left.bind (run row17503Orientation.signs 8 0x8271876172618621218086408240842061207296429682a5a285619491848254605292814081823184a042806420321050a8a0814081a0414280218084a140818031))).map Grid.toRows)
private def box17503_4_gram335_run0 : Option (Grid 11) := box17503_4_gram335_run0Rows.map Grid.ofRows
private theorem box17503_4_gram335_run0_eq : (box17503_4_gram334_left.bind (run row17503Orientation.signs 8 0x8271876172618621218086408240842061207296429682a5a285619491848254605292814081823184a042806420321050a8a0814081a0414280218084a140818031)) = box17503_4_gram335_run0 := by decide +kernel

private def box17503_4_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram335_run0.bind (run row17503Orientation.signs 8 0x8271876172618621218086408240842061207296429682a5a285619491848254605292814081823184a042806420321050a8))).map Grid.toRows)
private def box17503_4_gram335_run8 : Option (Grid 11) := box17503_4_gram335_run8Rows.map Grid.ofRows
private theorem box17503_4_gram335_run8_eq : (box17503_4_gram335_run0.bind (run row17503Orientation.signs 8 0x8271876172618621218086408240842061207296429682a5a285619491848254605292814081823184a042806420321050a8)) = box17503_4_gram335_run8 := by decide +kernel

private def box17503_4_gram335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram335_run8.bind (run row17503Orientation.signs 8 0x8271876172618621218086408240842061207296429682a5a2856194918482546052))).map Grid.toRows)
private def box17503_4_gram335_run16 : Option (Grid 11) := box17503_4_gram335_run16Rows.map Grid.ofRows
private theorem box17503_4_gram335_run16_eq : (box17503_4_gram335_run8.bind (run row17503Orientation.signs 8 0x8271876172618621218086408240842061207296429682a5a2856194918482546052)) = box17503_4_gram335_run16 := by decide +kernel

private def box17503_4_gram335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram335_run16.bind (run row17503Orientation.signs 8 0x827187617261862121808640824084206120))).map Grid.toRows)
private def box17503_4_gram335_run24 : Option (Grid 11) := box17503_4_gram335_run24Rows.map Grid.ofRows
private theorem box17503_4_gram335_run24_eq : (box17503_4_gram335_run16.bind (run row17503Orientation.signs 8 0x827187617261862121808640824084206120)) = box17503_4_gram335_run24 := by decide +kernel

private def box17503_4_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram335_run24.bind (run row17503Orientation.signs 1 0x8271))).map Grid.toRows)
private def box17503_4_gram335_run32 : Option (Grid 11) := box17503_4_gram335_run32Rows.map Grid.ofRows
private theorem box17503_4_gram335_run32_eq : (box17503_4_gram335_run24.bind (run row17503Orientation.signs 1 0x8271)) = box17503_4_gram335_run32 := by decide +kernel

private theorem box17503_4_gram335_run : box17503_4_gram334_left.bind (run row17503Orientation.signs 33 0x8271876172618621218086408240842061207296429682a5a285619491848254605292814081823184a042806420321050a8a0814081a0414280218084a140818031) = box17503_4_gram335_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8271876172618621218086408240842061207296429682a5a285619491848254605292814081823184a042806420321050a8a0814081a0414280218084a140818031 box17503_4_gram335_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8271876172618621218086408240842061207296429682a5a285619491848254605292814081823184a042806420321050a8 box17503_4_gram335_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8271876172618621218086408240842061207296429682a5a2856194918482546052 box17503_4_gram335_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x827187617261862121808640824084206120 box17503_4_gram335_run24_eq (box17503_4_gram335_run32_eq))))

def box17503_4_gram335 : Tree 11 := .close 33 0x8271876172618621218086408240842061207296429682a5a285619491848254605292814081823184a042806420321050a8a0814081a0414280218084a140818031
private theorem box17503_4_gram335_checked : box17503_4_gram335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram334_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram335_run (by decide +kernel)

private def box17503_4_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram334_right.bind (run row17503Orientation.signs 8 0x2176619491a272a1a980648021806420a285869260529281823121806120321050a8a082a041904182314280218082a5a28584a1408182318031))).map Grid.toRows)
private def box17503_4_gram336_run0 : Option (Grid 11) := box17503_4_gram336_run0Rows.map Grid.ofRows
private theorem box17503_4_gram336_run0_eq : (box17503_4_gram334_right.bind (run row17503Orientation.signs 8 0x2176619491a272a1a980648021806420a285869260529281823121806120321050a8a082a041904182314280218082a5a28584a1408182318031)) = box17503_4_gram336_run0 := by decide +kernel

private def box17503_4_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram336_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1a980648021806420a285869260529281823121806120321050a8a082a04190418231))).map Grid.toRows)
private def box17503_4_gram336_run8 : Option (Grid 11) := box17503_4_gram336_run8Rows.map Grid.ofRows
private theorem box17503_4_gram336_run8_eq : (box17503_4_gram336_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1a980648021806420a285869260529281823121806120321050a8a082a04190418231)) = box17503_4_gram336_run8 := by decide +kernel

private def box17503_4_gram336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram336_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a1a980648021806420a2858692605292818231))).map Grid.toRows)
private def box17503_4_gram336_run16 : Option (Grid 11) := box17503_4_gram336_run16Rows.map Grid.ofRows
private theorem box17503_4_gram336_run16_eq : (box17503_4_gram336_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a1a980648021806420a2858692605292818231)) = box17503_4_gram336_run16 := by decide +kernel

private def box17503_4_gram336_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram336_run16.bind (run row17503Orientation.signs 5 0x2176619491a272a1a980))).map Grid.toRows)
private def box17503_4_gram336_run24 : Option (Grid 11) := box17503_4_gram336_run24Rows.map Grid.ofRows
private theorem box17503_4_gram336_run24_eq : (box17503_4_gram336_run16.bind (run row17503Orientation.signs 5 0x2176619491a272a1a980)) = box17503_4_gram336_run24 := by decide +kernel

private theorem box17503_4_gram336_run : box17503_4_gram334_right.bind (run row17503Orientation.signs 29 0x2176619491a272a1a980648021806420a285869260529281823121806120321050a8a082a041904182314280218082a5a28584a1408182318031) = box17503_4_gram336_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x2176619491a272a1a980648021806420a285869260529281823121806120321050a8a082a041904182314280218082a5a28584a1408182318031 box17503_4_gram336_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x2176619491a272a1a980648021806420a285869260529281823121806120321050a8a082a04190418231 box17503_4_gram336_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x2176619491a272a1a980648021806420a2858692605292818231 box17503_4_gram336_run16_eq (box17503_4_gram336_run24_eq)))

def box17503_4_gram336 : Tree 11 := .close 29 0x2176619491a272a1a980648021806420a285869260529281823121806120321050a8a082a041904182314280218082a5a28584a1408182318031
private theorem box17503_4_gram336_checked : box17503_4_gram336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram334_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram336_run (by decide +kernel)

def box17503_4_gram334 : Tree 11 := .split 0 0x0 1 8 (72313296189828) box17503_4_gram335 box17503_4_gram336
private theorem box17503_4_gram334_checked : box17503_4_gram334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram330_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram334_run box17503_4_gram334_left_eq box17503_4_gram334_right_eq box17503_4_gram335_checked box17503_4_gram336_checked

def box17503_4_gram330 : Tree 11 := .split 5 0x42a14210408191a484a1 8 10 (-170735203596236) box17503_4_gram331 box17503_4_gram334
private theorem box17503_4_gram330_checked : box17503_4_gram330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram322_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram330_run box17503_4_gram330_left_eq box17503_4_gram330_right_eq box17503_4_gram331_checked box17503_4_gram334_checked

def box17503_4_gram322 : Tree 11 := .split 3 0x321021808031 1 10 (119471492268051) box17503_4_gram323 box17503_4_gram330
private theorem box17503_4_gram322_checked : box17503_4_gram322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram314_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram322_run box17503_4_gram322_left_eq box17503_4_gram322_right_eq box17503_4_gram323_checked box17503_4_gram330_checked

def box17503_4_gram314 : Tree 11 := .split 10 0x82a5a28582a5a28582a5a28582a5a28582a5a285 1 8 (47502543575728) box17503_4_gram315 box17503_4_gram322
private theorem box17503_4_gram314_checked : box17503_4_gram314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram313_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram314_run box17503_4_gram314_left_eq box17503_4_gram314_right_eq box17503_4_gram315_checked box17503_4_gram322_checked

private theorem box17503_4_gram337_run : box17503_4_gram313_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram313_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram313_right

private def box17503_4_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram313_right 0 0 1 8 (47502543575728) false).map Grid.toRows)
private def box17503_4_gram337_left : Option (Grid 11) := box17503_4_gram337_leftRows.map Grid.ofRows
private theorem box17503_4_gram337_left_eq : splitChild? row17503Orientation.signs box17503_4_gram313_right 0 0 1 8 (47502543575728) false = box17503_4_gram337_left := by decide +kernel

private def box17503_4_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram313_right 0 0 1 8 (47502543575728) true).map Grid.toRows)
private def box17503_4_gram337_right : Option (Grid 11) := box17503_4_gram337_rightRows.map Grid.ofRows
private theorem box17503_4_gram337_right_eq : splitChild? row17503Orientation.signs box17503_4_gram313_right 0 0 1 8 (47502543575728) true = box17503_4_gram337_right := by decide +kernel

private def box17503_4_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram337_left.bind (run row17503Orientation.signs 4 0x82a57081a8718731))).map Grid.toRows)
private def box17503_4_gram338_run0 : Option (Grid 11) := box17503_4_gram338_run0Rows.map Grid.ofRows
private theorem box17503_4_gram338_run0_eq : (box17503_4_gram337_left.bind (run row17503Orientation.signs 4 0x82a57081a8718731)) = box17503_4_gram338_run0 := by decide +kernel

private theorem box17503_4_gram338_run : box17503_4_gram337_left.bind (run row17503Orientation.signs 4 0x82a57081a8718731) = box17503_4_gram338_run0 :=
  box17503_4_gram338_run0_eq

private def box17503_4_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram338_run0 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram338_left : Option (Grid 11) := box17503_4_gram338_leftRows.map Grid.ofRows
private theorem box17503_4_gram338_left_eq : splitChild? row17503Orientation.signs box17503_4_gram338_run0 0 0 1 10 (119471492268051) false = box17503_4_gram338_left := by decide +kernel

private def box17503_4_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram338_run0 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram338_right : Option (Grid 11) := box17503_4_gram338_rightRows.map Grid.ofRows
private theorem box17503_4_gram338_right_eq : splitChild? row17503Orientation.signs box17503_4_gram338_run0 0 0 1 10 (119471492268051) true = box17503_4_gram338_right := by decide +kernel

private def box17503_4_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram338_left.bind (run row17503Orientation.signs 2 0x87a1a871))).map Grid.toRows)
private def box17503_4_gram339_run0 : Option (Grid 11) := box17503_4_gram339_run0Rows.map Grid.ofRows
private theorem box17503_4_gram339_run0_eq : (box17503_4_gram338_left.bind (run row17503Orientation.signs 2 0x87a1a871)) = box17503_4_gram339_run0 := by decide +kernel

private theorem box17503_4_gram339_run : box17503_4_gram338_left.bind (run row17503Orientation.signs 2 0x87a1a871) = box17503_4_gram339_run0 :=
  box17503_4_gram339_run0_eq

def box17503_4_gram339 : Tree 11 := .close 2 0x87a1a871
private theorem box17503_4_gram339_checked : box17503_4_gram339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram338_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram339_run (by decide +kernel)

private def box17503_4_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram338_right.bind (run row17503Orientation.signs 8 0x9082906282919281923182a032a081a021a0a28593849184908460844081867190418041843184a082a0a250a310431050a891a450a240a1a081a071a041))).map Grid.toRows)
private def box17503_4_gram340_run0 : Option (Grid 11) := box17503_4_gram340_run0Rows.map Grid.ofRows
private theorem box17503_4_gram340_run0_eq : (box17503_4_gram338_right.bind (run row17503Orientation.signs 8 0x9082906282919281923182a032a081a021a0a28593849184908460844081867190418041843184a082a0a250a310431050a891a450a240a1a081a071a041)) = box17503_4_gram340_run0 := by decide +kernel

private def box17503_4_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram340_run0.bind (run row17503Orientation.signs 8 0x9082906282919281923182a032a081a021a0a28593849184908460844081867190418041843184a082a0a250a310))).map Grid.toRows)
private def box17503_4_gram340_run8 : Option (Grid 11) := box17503_4_gram340_run8Rows.map Grid.ofRows
private theorem box17503_4_gram340_run8_eq : (box17503_4_gram340_run0.bind (run row17503Orientation.signs 8 0x9082906282919281923182a032a081a021a0a28593849184908460844081867190418041843184a082a0a250a310)) = box17503_4_gram340_run8 := by decide +kernel

private def box17503_4_gram340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram340_run8.bind (run row17503Orientation.signs 8 0x9082906282919281923182a032a081a021a0a28593849184908460844081))).map Grid.toRows)
private def box17503_4_gram340_run16 : Option (Grid 11) := box17503_4_gram340_run16Rows.map Grid.ofRows
private theorem box17503_4_gram340_run16_eq : (box17503_4_gram340_run8.bind (run row17503Orientation.signs 8 0x9082906282919281923182a032a081a021a0a28593849184908460844081)) = box17503_4_gram340_run16 := by decide +kernel

private def box17503_4_gram340_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram340_run16.bind (run row17503Orientation.signs 7 0x9082906282919281923182a032a0))).map Grid.toRows)
private def box17503_4_gram340_run24 : Option (Grid 11) := box17503_4_gram340_run24Rows.map Grid.ofRows
private theorem box17503_4_gram340_run24_eq : (box17503_4_gram340_run16.bind (run row17503Orientation.signs 7 0x9082906282919281923182a032a0)) = box17503_4_gram340_run24 := by decide +kernel

private theorem box17503_4_gram340_run : box17503_4_gram338_right.bind (run row17503Orientation.signs 31 0x9082906282919281923182a032a081a021a0a28593849184908460844081867190418041843184a082a0a250a310431050a891a450a240a1a081a071a041) = box17503_4_gram340_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9082906282919281923182a032a081a021a0a28593849184908460844081867190418041843184a082a0a250a310431050a891a450a240a1a081a071a041 box17503_4_gram340_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9082906282919281923182a032a081a021a0a28593849184908460844081867190418041843184a082a0a250a310 box17503_4_gram340_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9082906282919281923182a032a081a021a0a28593849184908460844081 box17503_4_gram340_run16_eq (box17503_4_gram340_run24_eq)))

def box17503_4_gram340 : Tree 11 := .close 31 0x9082906282919281923182a032a081a021a0a28593849184908460844081867190418041843184a082a0a250a310431050a891a450a240a1a081a071a041
private theorem box17503_4_gram340_checked : box17503_4_gram340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram338_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram340_run (by decide +kernel)

def box17503_4_gram338 : Tree 11 := .split 4 0x82a57081a8718731 1 10 (119471492268051) box17503_4_gram339 box17503_4_gram340
private theorem box17503_4_gram338_checked : box17503_4_gram338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram337_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram338_run box17503_4_gram338_left_eq box17503_4_gram338_right_eq box17503_4_gram339_checked box17503_4_gram340_checked

private def box17503_4_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram337_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram341_run0 : Option (Grid 11) := box17503_4_gram341_run0Rows.map Grid.ofRows
private theorem box17503_4_gram341_run0_eq : (box17503_4_gram337_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram341_run0 := by decide +kernel

private theorem box17503_4_gram341_run : box17503_4_gram337_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram341_run0 :=
  box17503_4_gram341_run0_eq

private def box17503_4_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram341_run0 0 0 8 10 (-119471492268052) false).map Grid.toRows)
private def box17503_4_gram341_left : Option (Grid 11) := box17503_4_gram341_leftRows.map Grid.ofRows
private theorem box17503_4_gram341_left_eq : splitChild? row17503Orientation.signs box17503_4_gram341_run0 0 0 8 10 (-119471492268052) false = box17503_4_gram341_left := by decide +kernel

private def box17503_4_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram341_run0 0 0 8 10 (-119471492268052) true).map Grid.toRows)
private def box17503_4_gram341_right : Option (Grid 11) := box17503_4_gram341_rightRows.map Grid.ofRows
private theorem box17503_4_gram341_right_eq : splitChild? row17503Orientation.signs box17503_4_gram341_run0 0 0 8 10 (-119471492268052) true = box17503_4_gram341_right := by decide +kernel

private def box17503_4_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram341_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_4_gram342_run0 : Option (Grid 11) := box17503_4_gram342_run0Rows.map Grid.ofRows
private theorem box17503_4_gram342_run0_eq : (box17503_4_gram341_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_4_gram342_run0 := by decide +kernel

private theorem box17503_4_gram342_run : box17503_4_gram341_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_4_gram342_run0 :=
  box17503_4_gram342_run0_eq

private def box17503_4_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram342_run0 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram342_left : Option (Grid 11) := box17503_4_gram342_leftRows.map Grid.ofRows
private theorem box17503_4_gram342_left_eq : splitChild? row17503Orientation.signs box17503_4_gram342_run0 0 0 1 10 (119471492268051) false = box17503_4_gram342_left := by decide +kernel

private def box17503_4_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram342_run0 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram342_right : Option (Grid 11) := box17503_4_gram342_rightRows.map Grid.ofRows
private theorem box17503_4_gram342_right_eq : splitChild? row17503Orientation.signs box17503_4_gram342_run0 0 0 1 10 (119471492268051) true = box17503_4_gram342_right := by decide +kernel

private def box17503_4_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram342_left.bind (run row17503Orientation.signs 6 0x408184a0a081a041408184a1))).map Grid.toRows)
private def box17503_4_gram343_run0 : Option (Grid 11) := box17503_4_gram343_run0Rows.map Grid.ofRows
private theorem box17503_4_gram343_run0_eq : (box17503_4_gram342_left.bind (run row17503Orientation.signs 6 0x408184a0a081a041408184a1)) = box17503_4_gram343_run0 := by decide +kernel

private theorem box17503_4_gram343_run : box17503_4_gram342_left.bind (run row17503Orientation.signs 6 0x408184a0a081a041408184a1) = box17503_4_gram343_run0 :=
  box17503_4_gram343_run0_eq

private def box17503_4_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram343_run0 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram343_left : Option (Grid 11) := box17503_4_gram343_leftRows.map Grid.ofRows
private theorem box17503_4_gram343_left_eq : splitChild? row17503Orientation.signs box17503_4_gram343_run0 0 0 1 8 (72313296189828) false = box17503_4_gram343_left := by decide +kernel

private def box17503_4_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram343_run0 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram343_right : Option (Grid 11) := box17503_4_gram343_rightRows.map Grid.ofRows
private theorem box17503_4_gram343_right_eq : splitChild? row17503Orientation.signs box17503_4_gram343_run0 0 0 1 8 (72313296189828) true = box17503_4_gram343_right := by decide +kernel

private def box17503_4_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram343_left.bind (run row17503Orientation.signs 6 0x812021a8a28582a180312180))).map Grid.toRows)
private def box17503_4_gram344_run0 : Option (Grid 11) := box17503_4_gram344_run0Rows.map Grid.ofRows
private theorem box17503_4_gram344_run0_eq : (box17503_4_gram343_left.bind (run row17503Orientation.signs 6 0x812021a8a28582a180312180)) = box17503_4_gram344_run0 := by decide +kernel

private theorem box17503_4_gram344_run : box17503_4_gram343_left.bind (run row17503Orientation.signs 6 0x812021a8a28582a180312180) = box17503_4_gram344_run0 :=
  box17503_4_gram344_run0_eq

def box17503_4_gram344 : Tree 11 := .close 6 0x812021a8a28582a180312180
private theorem box17503_4_gram344_checked : box17503_4_gram344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram343_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram344_run (by decide +kernel)

private def box17503_4_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram343_right.bind (run row17503Orientation.signs 8 0xa921a28091802180a940a2859184905282a1a98192819241823184a09580428042103210918490844081904184a0218050a8918450a24081803184a0))).map Grid.toRows)
private def box17503_4_gram345_run0 : Option (Grid 11) := box17503_4_gram345_run0Rows.map Grid.ofRows
private theorem box17503_4_gram345_run0_eq : (box17503_4_gram343_right.bind (run row17503Orientation.signs 8 0xa921a28091802180a940a2859184905282a1a98192819241823184a09580428042103210918490844081904184a0218050a8918450a24081803184a0)) = box17503_4_gram345_run0 := by decide +kernel

private def box17503_4_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram345_run0.bind (run row17503Orientation.signs 8 0xa921a28091802180a940a2859184905282a1a98192819241823184a095804280421032109184908440819041))).map Grid.toRows)
private def box17503_4_gram345_run8 : Option (Grid 11) := box17503_4_gram345_run8Rows.map Grid.ofRows
private theorem box17503_4_gram345_run8_eq : (box17503_4_gram345_run0.bind (run row17503Orientation.signs 8 0xa921a28091802180a940a2859184905282a1a98192819241823184a095804280421032109184908440819041)) = box17503_4_gram345_run8 := by decide +kernel

private def box17503_4_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram345_run8.bind (run row17503Orientation.signs 8 0xa921a28091802180a940a2859184905282a1a98192819241823184a0))).map Grid.toRows)
private def box17503_4_gram345_run16 : Option (Grid 11) := box17503_4_gram345_run16Rows.map Grid.ofRows
private theorem box17503_4_gram345_run16_eq : (box17503_4_gram345_run8.bind (run row17503Orientation.signs 8 0xa921a28091802180a940a2859184905282a1a98192819241823184a0)) = box17503_4_gram345_run16 := by decide +kernel

private def box17503_4_gram345_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram345_run16.bind (run row17503Orientation.signs 6 0xa921a28091802180a940a285))).map Grid.toRows)
private def box17503_4_gram345_run24 : Option (Grid 11) := box17503_4_gram345_run24Rows.map Grid.ofRows
private theorem box17503_4_gram345_run24_eq : (box17503_4_gram345_run16.bind (run row17503Orientation.signs 6 0xa921a28091802180a940a285)) = box17503_4_gram345_run24 := by decide +kernel

private theorem box17503_4_gram345_run : box17503_4_gram343_right.bind (run row17503Orientation.signs 30 0xa921a28091802180a940a2859184905282a1a98192819241823184a09580428042103210918490844081904184a0218050a8918450a24081803184a0) = box17503_4_gram345_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa921a28091802180a940a2859184905282a1a98192819241823184a09580428042103210918490844081904184a0218050a8918450a24081803184a0 box17503_4_gram345_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa921a28091802180a940a2859184905282a1a98192819241823184a095804280421032109184908440819041 box17503_4_gram345_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa921a28091802180a940a2859184905282a1a98192819241823184a0 box17503_4_gram345_run16_eq (box17503_4_gram345_run24_eq)))

def box17503_4_gram345 : Tree 11 := .close 30 0xa921a28091802180a940a2859184905282a1a98192819241823184a09580428042103210918490844081904184a0218050a8918450a24081803184a0
private theorem box17503_4_gram345_checked : box17503_4_gram345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram343_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram345_run (by decide +kernel)

def box17503_4_gram343 : Tree 11 := .split 6 0x408184a0a081a041408184a1 1 8 (72313296189828) box17503_4_gram344 box17503_4_gram345
private theorem box17503_4_gram343_checked : box17503_4_gram343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram342_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram343_run box17503_4_gram343_left_eq box17503_4_gram343_right_eq box17503_4_gram344_checked box17503_4_gram345_checked

private def box17503_4_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram342_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_4_gram346_run0 : Option (Grid 11) := box17503_4_gram346_run0Rows.map Grid.ofRows
private theorem box17503_4_gram346_run0_eq : (box17503_4_gram342_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_4_gram346_run0 := by decide +kernel

private theorem box17503_4_gram346_run : box17503_4_gram342_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_4_gram346_run0 :=
  box17503_4_gram346_run0_eq

private def box17503_4_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram346_run0 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram346_left : Option (Grid 11) := box17503_4_gram346_leftRows.map Grid.ofRows
private theorem box17503_4_gram346_left_eq : splitChild? row17503Orientation.signs box17503_4_gram346_run0 0 0 1 8 (72313296189828) false = box17503_4_gram346_left := by decide +kernel

private def box17503_4_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram346_run0 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram346_right : Option (Grid 11) := box17503_4_gram346_rightRows.map Grid.ofRows
private theorem box17503_4_gram346_right_eq : splitChild? row17503Orientation.signs box17503_4_gram346_run0 0 0 1 8 (72313296189828) true = box17503_4_gram346_right := by decide +kernel

private def box17503_4_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram346_left.bind (run row17503Orientation.signs 8 0x928182a0a2802180821021a8a28591848254428184a021804210a081408180312180))).map Grid.toRows)
private def box17503_4_gram347_run0 : Option (Grid 11) := box17503_4_gram347_run0Rows.map Grid.ofRows
private theorem box17503_4_gram347_run0_eq : (box17503_4_gram346_left.bind (run row17503Orientation.signs 8 0x928182a0a2802180821021a8a28591848254428184a021804210a081408180312180)) = box17503_4_gram347_run0 := by decide +kernel

private def box17503_4_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram347_run0.bind (run row17503Orientation.signs 8 0x928182a0a2802180821021a8a28591848254))).map Grid.toRows)
private def box17503_4_gram347_run8 : Option (Grid 11) := box17503_4_gram347_run8Rows.map Grid.ofRows
private theorem box17503_4_gram347_run8_eq : (box17503_4_gram347_run0.bind (run row17503Orientation.signs 8 0x928182a0a2802180821021a8a28591848254)) = box17503_4_gram347_run8 := by decide +kernel

private def box17503_4_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram347_run8.bind (run row17503Orientation.signs 1 0x9281))).map Grid.toRows)
private def box17503_4_gram347_run16 : Option (Grid 11) := box17503_4_gram347_run16Rows.map Grid.ofRows
private theorem box17503_4_gram347_run16_eq : (box17503_4_gram347_run8.bind (run row17503Orientation.signs 1 0x9281)) = box17503_4_gram347_run16 := by decide +kernel

private theorem box17503_4_gram347_run : box17503_4_gram346_left.bind (run row17503Orientation.signs 17 0x928182a0a2802180821021a8a28591848254428184a021804210a081408180312180) = box17503_4_gram347_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x928182a0a2802180821021a8a28591848254428184a021804210a081408180312180 box17503_4_gram347_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x928182a0a2802180821021a8a28591848254 box17503_4_gram347_run8_eq (box17503_4_gram347_run16_eq))

def box17503_4_gram347 : Tree 11 := .close 17 0x928182a0a2802180821021a8a28591848254428184a021804210a081408180312180
private theorem box17503_4_gram347_checked : box17503_4_gram347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram346_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram347_run (by decide +kernel)

private def box17503_4_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram346_right.bind (run row17503Orientation.signs 8 0x8641618086408620842064204298608486929281408182a02180a28592a4918460524281823184a0a9804210321050a8a0814081a0419041218084a140818031))).map Grid.toRows)
private def box17503_4_gram348_run0 : Option (Grid 11) := box17503_4_gram348_run0Rows.map Grid.ofRows
private theorem box17503_4_gram348_run0_eq : (box17503_4_gram346_right.bind (run row17503Orientation.signs 8 0x8641618086408620842064204298608486929281408182a02180a28592a4918460524281823184a0a9804210321050a8a0814081a0419041218084a140818031)) = box17503_4_gram348_run0 := by decide +kernel

private def box17503_4_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram348_run0.bind (run row17503Orientation.signs 8 0x8641618086408620842064204298608486929281408182a02180a28592a4918460524281823184a0a9804210321050a8))).map Grid.toRows)
private def box17503_4_gram348_run8 : Option (Grid 11) := box17503_4_gram348_run8Rows.map Grid.ofRows
private theorem box17503_4_gram348_run8_eq : (box17503_4_gram348_run0.bind (run row17503Orientation.signs 8 0x8641618086408620842064204298608486929281408182a02180a28592a4918460524281823184a0a9804210321050a8)) = box17503_4_gram348_run8 := by decide +kernel

private def box17503_4_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram348_run8.bind (run row17503Orientation.signs 8 0x8641618086408620842064204298608486929281408182a02180a28592a49184))).map Grid.toRows)
private def box17503_4_gram348_run16 : Option (Grid 11) := box17503_4_gram348_run16Rows.map Grid.ofRows
private theorem box17503_4_gram348_run16_eq : (box17503_4_gram348_run8.bind (run row17503Orientation.signs 8 0x8641618086408620842064204298608486929281408182a02180a28592a49184)) = box17503_4_gram348_run16 := by decide +kernel

private def box17503_4_gram348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram348_run16.bind (run row17503Orientation.signs 8 0x86416180864086208420642042986084))).map Grid.toRows)
private def box17503_4_gram348_run24 : Option (Grid 11) := box17503_4_gram348_run24Rows.map Grid.ofRows
private theorem box17503_4_gram348_run24_eq : (box17503_4_gram348_run16.bind (run row17503Orientation.signs 8 0x86416180864086208420642042986084)) = box17503_4_gram348_run24 := by decide +kernel

private theorem box17503_4_gram348_run : box17503_4_gram346_right.bind (run row17503Orientation.signs 32 0x8641618086408620842064204298608486929281408182a02180a28592a4918460524281823184a0a9804210321050a8a0814081a0419041218084a140818031) = box17503_4_gram348_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x8641618086408620842064204298608486929281408182a02180a28592a4918460524281823184a0a9804210321050a8a0814081a0419041218084a140818031 box17503_4_gram348_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x8641618086408620842064204298608486929281408182a02180a28592a4918460524281823184a0a9804210321050a8 box17503_4_gram348_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x8641618086408620842064204298608486929281408182a02180a28592a49184 box17503_4_gram348_run16_eq (box17503_4_gram348_run24_eq)))

def box17503_4_gram348 : Tree 11 := .close 32 0x8641618086408620842064204298608486929281408182a02180a28592a4918460524281823184a0a9804210321050a8a0814081a0419041218084a140818031
private theorem box17503_4_gram348_checked : box17503_4_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram346_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram348_run (by decide +kernel)

def box17503_4_gram346 : Tree 11 := .split 3 0xa041408184a1 1 8 (72313296189828) box17503_4_gram347 box17503_4_gram348
private theorem box17503_4_gram346_checked : box17503_4_gram346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram342_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram346_run box17503_4_gram346_left_eq box17503_4_gram346_right_eq box17503_4_gram347_checked box17503_4_gram348_checked

def box17503_4_gram342 : Tree 11 := .split 2 0x82a5a285 1 10 (119471492268051) box17503_4_gram343 box17503_4_gram346
private theorem box17503_4_gram342_checked : box17503_4_gram342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram341_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram342_run box17503_4_gram342_left_eq box17503_4_gram342_right_eq box17503_4_gram343_checked box17503_4_gram346_checked

private theorem box17503_4_gram349_run : box17503_4_gram341_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram341_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram341_right

private def box17503_4_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram341_right 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram349_left : Option (Grid 11) := box17503_4_gram349_leftRows.map Grid.ofRows
private theorem box17503_4_gram349_left_eq : splitChild? row17503Orientation.signs box17503_4_gram341_right 0 0 1 10 (119471492268051) false = box17503_4_gram349_left := by decide +kernel

private def box17503_4_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram341_right 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram349_right : Option (Grid 11) := box17503_4_gram349_rightRows.map Grid.ofRows
private theorem box17503_4_gram349_right_eq : splitChild? row17503Orientation.signs box17503_4_gram341_right 0 0 1 10 (119471492268051) true = box17503_4_gram349_right := by decide +kernel

private def box17503_4_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram349_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_4_gram350_run0 : Option (Grid 11) := box17503_4_gram350_run0Rows.map Grid.ofRows
private theorem box17503_4_gram350_run0_eq : (box17503_4_gram349_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_4_gram350_run0 := by decide +kernel

private theorem box17503_4_gram350_run : box17503_4_gram349_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_4_gram350_run0 :=
  box17503_4_gram350_run0_eq

private def box17503_4_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram350_run0 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram350_left : Option (Grid 11) := box17503_4_gram350_leftRows.map Grid.ofRows
private theorem box17503_4_gram350_left_eq : splitChild? row17503Orientation.signs box17503_4_gram350_run0 0 0 1 8 (72313296189828) false = box17503_4_gram350_left := by decide +kernel

private def box17503_4_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram350_run0 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram350_right : Option (Grid 11) := box17503_4_gram350_rightRows.map Grid.ofRows
private theorem box17503_4_gram350_right_eq : splitChild? row17503Orientation.signs box17503_4_gram350_run0 0 0 1 8 (72313296189828) true = box17503_4_gram350_right := by decide +kernel

private def box17503_4_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram350_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_4_gram351_run0 : Option (Grid 11) := box17503_4_gram351_run0Rows.map Grid.ofRows
private theorem box17503_4_gram351_run0_eq : (box17503_4_gram350_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_4_gram351_run0 := by decide +kernel

private theorem box17503_4_gram351_run : box17503_4_gram350_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_4_gram351_run0 :=
  box17503_4_gram351_run0_eq

def box17503_4_gram351 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_4_gram351_checked : box17503_4_gram351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram350_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram351_run (by decide +kernel)

private def box17503_4_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram350_right.bind (run row17503Orientation.signs 8 0x9281923182a032a021a0a2808270a250723070a850a8a387a187a08791847083817387a19381873184a071a887a350a2a381a08140818031))).map Grid.toRows)
private def box17503_4_gram352_run0 : Option (Grid 11) := box17503_4_gram352_run0Rows.map Grid.ofRows
private theorem box17503_4_gram352_run0_eq : (box17503_4_gram350_right.bind (run row17503Orientation.signs 8 0x9281923182a032a021a0a2808270a250723070a850a8a387a187a08791847083817387a19381873184a071a887a350a2a381a08140818031)) = box17503_4_gram352_run0 := by decide +kernel

private def box17503_4_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram352_run0.bind (run row17503Orientation.signs 8 0x9281923182a032a021a0a2808270a250723070a850a8a387a187a08791847083817387a193818731))).map Grid.toRows)
private def box17503_4_gram352_run8 : Option (Grid 11) := box17503_4_gram352_run8Rows.map Grid.ofRows
private theorem box17503_4_gram352_run8_eq : (box17503_4_gram352_run0.bind (run row17503Orientation.signs 8 0x9281923182a032a021a0a2808270a250723070a850a8a387a187a08791847083817387a193818731)) = box17503_4_gram352_run8 := by decide +kernel

private def box17503_4_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram352_run8.bind (run row17503Orientation.signs 8 0x9281923182a032a021a0a2808270a250723070a850a8a387))).map Grid.toRows)
private def box17503_4_gram352_run16 : Option (Grid 11) := box17503_4_gram352_run16Rows.map Grid.ofRows
private theorem box17503_4_gram352_run16_eq : (box17503_4_gram352_run8.bind (run row17503Orientation.signs 8 0x9281923182a032a021a0a2808270a250723070a850a8a387)) = box17503_4_gram352_run16 := by decide +kernel

private def box17503_4_gram352_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram352_run16.bind (run row17503Orientation.signs 4 0x9281923182a032a0))).map Grid.toRows)
private def box17503_4_gram352_run24 : Option (Grid 11) := box17503_4_gram352_run24Rows.map Grid.ofRows
private theorem box17503_4_gram352_run24_eq : (box17503_4_gram352_run16.bind (run row17503Orientation.signs 4 0x9281923182a032a0)) = box17503_4_gram352_run24 := by decide +kernel

private theorem box17503_4_gram352_run : box17503_4_gram350_right.bind (run row17503Orientation.signs 28 0x9281923182a032a021a0a2808270a250723070a850a8a387a187a08791847083817387a19381873184a071a887a350a2a381a08140818031) = box17503_4_gram352_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9281923182a032a021a0a2808270a250723070a850a8a387a187a08791847083817387a19381873184a071a887a350a2a381a08140818031 box17503_4_gram352_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9281923182a032a021a0a2808270a250723070a850a8a387a187a08791847083817387a193818731 box17503_4_gram352_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9281923182a032a021a0a2808270a250723070a850a8a387 box17503_4_gram352_run16_eq (box17503_4_gram352_run24_eq)))

def box17503_4_gram352 : Tree 11 := .close 28 0x9281923182a032a021a0a2808270a250723070a850a8a387a187a08791847083817387a19381873184a071a887a350a2a381a08140818031
private theorem box17503_4_gram352_checked : box17503_4_gram352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram350_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram352_run (by decide +kernel)

def box17503_4_gram350 : Tree 11 := .split 1 0x84a1 1 8 (72313296189828) box17503_4_gram351 box17503_4_gram352
private theorem box17503_4_gram350_checked : box17503_4_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram349_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram350_run box17503_4_gram350_left_eq box17503_4_gram350_right_eq box17503_4_gram351_checked box17503_4_gram352_checked

private def box17503_4_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram349_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_4_gram353_run0 : Option (Grid 11) := box17503_4_gram353_run0Rows.map Grid.ofRows
private theorem box17503_4_gram353_run0_eq : (box17503_4_gram349_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_4_gram353_run0 := by decide +kernel

private theorem box17503_4_gram353_run : box17503_4_gram349_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_4_gram353_run0 :=
  box17503_4_gram353_run0_eq

private def box17503_4_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram353_run0 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram353_left : Option (Grid 11) := box17503_4_gram353_leftRows.map Grid.ofRows
private theorem box17503_4_gram353_left_eq : splitChild? row17503Orientation.signs box17503_4_gram353_run0 0 0 1 8 (72313296189828) false = box17503_4_gram353_left := by decide +kernel

private def box17503_4_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram353_run0 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram353_right : Option (Grid 11) := box17503_4_gram353_rightRows.map Grid.ofRows
private theorem box17503_4_gram353_right_eq : splitChild? row17503Orientation.signs box17503_4_gram353_run0 0 0 1 8 (72313296189828) true = box17503_4_gram353_right := by decide +kernel

private def box17503_4_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram353_left.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a2859384918484a082a0a250431050a850a240a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram354_run0 : Option (Grid 11) := box17503_4_gram354_run0Rows.map Grid.ofRows
private theorem box17503_4_gram354_run0_eq : (box17503_4_gram353_left.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a2859384918484a082a0a250431050a850a240a1a381a0818031)) = box17503_4_gram354_run0 := by decide +kernel

private def box17503_4_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram354_run0.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a2859384918484a082a0))).map Grid.toRows)
private def box17503_4_gram354_run8 : Option (Grid 11) := box17503_4_gram354_run8Rows.map Grid.ofRows
private theorem box17503_4_gram354_run8_eq : (box17503_4_gram354_run0.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a2859384918484a082a0)) = box17503_4_gram354_run8 := by decide +kernel

private def box17503_4_gram354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram354_run8.bind (run row17503Orientation.signs 3 0x829192819231))).map Grid.toRows)
private def box17503_4_gram354_run16 : Option (Grid 11) := box17503_4_gram354_run16Rows.map Grid.ofRows
private theorem box17503_4_gram354_run16_eq : (box17503_4_gram354_run8.bind (run row17503Orientation.signs 3 0x829192819231)) = box17503_4_gram354_run16 := by decide +kernel

private theorem box17503_4_gram354_run : box17503_4_gram353_left.bind (run row17503Orientation.signs 19 0x82919281923182a032a021a0a2859384918484a082a0a250431050a850a240a1a381a0818031) = box17503_4_gram354_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x82919281923182a032a021a0a2859384918484a082a0a250431050a850a240a1a381a0818031 box17503_4_gram354_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x82919281923182a032a021a0a2859384918484a082a0 box17503_4_gram354_run8_eq (box17503_4_gram354_run16_eq))

def box17503_4_gram354 : Tree 11 := .close 19 0x82919281923182a032a021a0a2859384918484a082a0a250431050a850a240a1a381a0818031
private theorem box17503_4_gram354_checked : box17503_4_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram353_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram354_run (by decide +kernel)

private def box17503_4_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram353_right.bind (run row17503Orientation.signs 4 0x9041a08140818031))).map Grid.toRows)
private def box17503_4_gram355_run0 : Option (Grid 11) := box17503_4_gram355_run0Rows.map Grid.ofRows
private theorem box17503_4_gram355_run0_eq : (box17503_4_gram353_right.bind (run row17503Orientation.signs 4 0x9041a08140818031)) = box17503_4_gram355_run0 := by decide +kernel

private theorem box17503_4_gram355_run : box17503_4_gram353_right.bind (run row17503Orientation.signs 4 0x9041a08140818031) = box17503_4_gram355_run0 :=
  box17503_4_gram355_run0_eq

private def box17503_4_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram355_run0 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram355_left : Option (Grid 11) := box17503_4_gram355_leftRows.map Grid.ofRows
private theorem box17503_4_gram355_left_eq : splitChild? row17503Orientation.signs box17503_4_gram355_run0 0 0 8 10 (-106655564436006) false = box17503_4_gram355_left := by decide +kernel

private def box17503_4_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram355_run0 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram355_right : Option (Grid 11) := box17503_4_gram355_rightRows.map Grid.ofRows
private theorem box17503_4_gram355_right_eq : splitChild? row17503Orientation.signs box17503_4_gram355_run0 0 0 8 10 (-106655564436006) true = box17503_4_gram355_right := by decide +kernel

private def box17503_4_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram355_left.bind (run row17503Orientation.signs 8 0x93815198918487a384a095809084408184a050a882a5a285a381408184a0))).map Grid.toRows)
private def box17503_4_gram356_run0 : Option (Grid 11) := box17503_4_gram356_run0Rows.map Grid.ofRows
private theorem box17503_4_gram356_run0_eq : (box17503_4_gram355_left.bind (run row17503Orientation.signs 8 0x93815198918487a384a095809084408184a050a882a5a285a381408184a0)) = box17503_4_gram356_run0 := by decide +kernel

private def box17503_4_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram356_run0.bind (run row17503Orientation.signs 7 0x93815198918487a384a095809084))).map Grid.toRows)
private def box17503_4_gram356_run8 : Option (Grid 11) := box17503_4_gram356_run8Rows.map Grid.ofRows
private theorem box17503_4_gram356_run8_eq : (box17503_4_gram356_run0.bind (run row17503Orientation.signs 7 0x93815198918487a384a095809084)) = box17503_4_gram356_run8 := by decide +kernel

private theorem box17503_4_gram356_run : box17503_4_gram355_left.bind (run row17503Orientation.signs 15 0x93815198918487a384a095809084408184a050a882a5a285a381408184a0) = box17503_4_gram356_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93815198918487a384a095809084408184a050a882a5a285a381408184a0 box17503_4_gram356_run0_eq (box17503_4_gram356_run8_eq)

private def box17503_4_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram356_run8 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram356_left : Option (Grid 11) := box17503_4_gram356_leftRows.map Grid.ofRows
private theorem box17503_4_gram356_left_eq : splitChild? row17503Orientation.signs box17503_4_gram356_run8 0 0 1 10 (132287420100097) false = box17503_4_gram356_left := by decide +kernel

private def box17503_4_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram356_run8 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram356_right : Option (Grid 11) := box17503_4_gram356_rightRows.map Grid.ofRows
private theorem box17503_4_gram356_right_eq : splitChild? row17503Orientation.signs box17503_4_gram356_run8 0 0 1 10 (132287420100097) true = box17503_4_gram356_right := by decide +kernel

private def box17503_4_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram356_left.bind (run row17503Orientation.signs 8 0x9321218021308210321021877296718397a187a192a1a981))).map Grid.toRows)
private def box17503_4_gram357_run0 : Option (Grid 11) := box17503_4_gram357_run0Rows.map Grid.ofRows
private theorem box17503_4_gram357_run0_eq : (box17503_4_gram356_left.bind (run row17503Orientation.signs 8 0x9321218021308210321021877296718397a187a192a1a981)) = box17503_4_gram357_run0 := by decide +kernel

private def box17503_4_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram357_run0.bind (run row17503Orientation.signs 4 0x9321218021308210))).map Grid.toRows)
private def box17503_4_gram357_run8 : Option (Grid 11) := box17503_4_gram357_run8Rows.map Grid.ofRows
private theorem box17503_4_gram357_run8_eq : (box17503_4_gram357_run0.bind (run row17503Orientation.signs 4 0x9321218021308210)) = box17503_4_gram357_run8 := by decide +kernel

private theorem box17503_4_gram357_run : box17503_4_gram356_left.bind (run row17503Orientation.signs 12 0x9321218021308210321021877296718397a187a192a1a981) = box17503_4_gram357_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9321218021308210321021877296718397a187a192a1a981 box17503_4_gram357_run0_eq (box17503_4_gram357_run8_eq)

def box17503_4_gram357 : Tree 11 := .close 12 0x9321218021308210321021877296718397a187a192a1a981
private theorem box17503_4_gram357_checked : box17503_4_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram356_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram357_run (by decide +kernel)

private def box17503_4_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram356_right.bind (run row17503Orientation.signs 8 0xa052a2912180215051a850a8a981a041))).map Grid.toRows)
private def box17503_4_gram358_run0 : Option (Grid 11) := box17503_4_gram358_run0Rows.map Grid.ofRows
private theorem box17503_4_gram358_run0_eq : (box17503_4_gram356_right.bind (run row17503Orientation.signs 8 0xa052a2912180215051a850a8a981a041)) = box17503_4_gram358_run0 := by decide +kernel

private theorem box17503_4_gram358_run : box17503_4_gram356_right.bind (run row17503Orientation.signs 8 0xa052a2912180215051a850a8a981a041) = box17503_4_gram358_run0 :=
  box17503_4_gram358_run0_eq

def box17503_4_gram358 : Tree 11 := .close 8 0xa052a2912180215051a850a8a981a041
private theorem box17503_4_gram358_checked : box17503_4_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram356_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram358_run (by decide +kernel)

def box17503_4_gram356 : Tree 11 := .split 15 0x93815198918487a384a095809084408184a050a882a5a285a381408184a0 1 10 (132287420100097) box17503_4_gram357 box17503_4_gram358
private theorem box17503_4_gram356_checked : box17503_4_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram355_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram356_run box17503_4_gram356_left_eq box17503_4_gram356_right_eq box17503_4_gram357_checked box17503_4_gram358_checked

private def box17503_4_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram355_right.bind (run row17503Orientation.signs 8 0x921021a9a287729692769076a285908460736052978165718271873192313270723075a870a86198519893849184718387a187a3a391a9819381438184a06120431091846052408184a050a8a381a081408184a0))).map Grid.toRows)
private def box17503_4_gram359_run0 : Option (Grid 11) := box17503_4_gram359_run0Rows.map Grid.ofRows
private theorem box17503_4_gram359_run0_eq : (box17503_4_gram355_right.bind (run row17503Orientation.signs 8 0x921021a9a287729692769076a285908460736052978165718271873192313270723075a870a86198519893849184718387a187a3a391a9819381438184a06120431091846052408184a050a8a381a081408184a0)) = box17503_4_gram359_run0 := by decide +kernel

private def box17503_4_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram359_run0.bind (run row17503Orientation.signs 8 0x921021a9a287729692769076a285908460736052978165718271873192313270723075a870a86198519893849184718387a187a3a391a9819381438184a0612043109184))).map Grid.toRows)
private def box17503_4_gram359_run8 : Option (Grid 11) := box17503_4_gram359_run8Rows.map Grid.ofRows
private theorem box17503_4_gram359_run8_eq : (box17503_4_gram359_run0.bind (run row17503Orientation.signs 8 0x921021a9a287729692769076a285908460736052978165718271873192313270723075a870a86198519893849184718387a187a3a391a9819381438184a0612043109184)) = box17503_4_gram359_run8 := by decide +kernel

private def box17503_4_gram359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram359_run8.bind (run row17503Orientation.signs 8 0x921021a9a287729692769076a285908460736052978165718271873192313270723075a870a86198519893849184718387a187a3))).map Grid.toRows)
private def box17503_4_gram359_run16 : Option (Grid 11) := box17503_4_gram359_run16Rows.map Grid.ofRows
private theorem box17503_4_gram359_run16_eq : (box17503_4_gram359_run8.bind (run row17503Orientation.signs 8 0x921021a9a287729692769076a285908460736052978165718271873192313270723075a870a86198519893849184718387a187a3)) = box17503_4_gram359_run16 := by decide +kernel

private def box17503_4_gram359_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram359_run16.bind (run row17503Orientation.signs 8 0x921021a9a287729692769076a285908460736052978165718271873192313270723075a8))).map Grid.toRows)
private def box17503_4_gram359_run24 : Option (Grid 11) := box17503_4_gram359_run24Rows.map Grid.ofRows
private theorem box17503_4_gram359_run24_eq : (box17503_4_gram359_run16.bind (run row17503Orientation.signs 8 0x921021a9a287729692769076a285908460736052978165718271873192313270723075a8)) = box17503_4_gram359_run24 := by decide +kernel

private def box17503_4_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram359_run24.bind (run row17503Orientation.signs 8 0x921021a9a287729692769076a285908460736052))).map Grid.toRows)
private def box17503_4_gram359_run32 : Option (Grid 11) := box17503_4_gram359_run32Rows.map Grid.ofRows
private theorem box17503_4_gram359_run32_eq : (box17503_4_gram359_run24.bind (run row17503Orientation.signs 8 0x921021a9a287729692769076a285908460736052)) = box17503_4_gram359_run32 := by decide +kernel

private def box17503_4_gram359_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram359_run32.bind (run row17503Orientation.signs 2 0x921021a9))).map Grid.toRows)
private def box17503_4_gram359_run40 : Option (Grid 11) := box17503_4_gram359_run40Rows.map Grid.ofRows
private theorem box17503_4_gram359_run40_eq : (box17503_4_gram359_run32.bind (run row17503Orientation.signs 2 0x921021a9)) = box17503_4_gram359_run40 := by decide +kernel

private theorem box17503_4_gram359_run : box17503_4_gram355_right.bind (run row17503Orientation.signs 42 0x921021a9a287729692769076a285908460736052978165718271873192313270723075a870a86198519893849184718387a187a3a391a9819381438184a06120431091846052408184a050a8a381a081408184a0) = box17503_4_gram359_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x921021a9a287729692769076a285908460736052978165718271873192313270723075a870a86198519893849184718387a187a3a391a9819381438184a06120431091846052408184a050a8a381a081408184a0 box17503_4_gram359_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x921021a9a287729692769076a285908460736052978165718271873192313270723075a870a86198519893849184718387a187a3a391a9819381438184a0612043109184 box17503_4_gram359_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x921021a9a287729692769076a285908460736052978165718271873192313270723075a870a86198519893849184718387a187a3 box17503_4_gram359_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x921021a9a287729692769076a285908460736052978165718271873192313270723075a8 box17503_4_gram359_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x921021a9a287729692769076a285908460736052 box17503_4_gram359_run32_eq (box17503_4_gram359_run40_eq)))))

def box17503_4_gram359 : Tree 11 := .close 42 0x921021a9a287729692769076a285908460736052978165718271873192313270723075a870a86198519893849184718387a187a3a391a9819381438184a06120431091846052408184a050a8a381a081408184a0
private theorem box17503_4_gram359_checked : box17503_4_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram355_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram359_run (by decide +kernel)

def box17503_4_gram355 : Tree 11 := .split 4 0x9041a08140818031 8 10 (-106655564436006) box17503_4_gram356 box17503_4_gram359
private theorem box17503_4_gram355_checked : box17503_4_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram353_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram355_run box17503_4_gram355_left_eq box17503_4_gram355_right_eq box17503_4_gram356_checked box17503_4_gram359_checked

def box17503_4_gram353 : Tree 11 := .split 1 0xa041 1 8 (72313296189828) box17503_4_gram354 box17503_4_gram355
private theorem box17503_4_gram353_checked : box17503_4_gram353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram349_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram353_run box17503_4_gram353_left_eq box17503_4_gram353_right_eq box17503_4_gram354_checked box17503_4_gram355_checked

def box17503_4_gram349 : Tree 11 := .split 0 0x0 1 10 (119471492268051) box17503_4_gram350 box17503_4_gram353
private theorem box17503_4_gram349_checked : box17503_4_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram341_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram349_run box17503_4_gram349_left_eq box17503_4_gram349_right_eq box17503_4_gram350_checked box17503_4_gram353_checked

def box17503_4_gram341 : Tree 11 := .split 1 0x8031 8 10 (-119471492268052) box17503_4_gram342 box17503_4_gram349
private theorem box17503_4_gram341_checked : box17503_4_gram341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram337_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram341_run box17503_4_gram341_left_eq box17503_4_gram341_right_eq box17503_4_gram342_checked box17503_4_gram349_checked

def box17503_4_gram337 : Tree 11 := .split 0 0x0 1 8 (47502543575728) box17503_4_gram338 box17503_4_gram341
private theorem box17503_4_gram337_checked : box17503_4_gram337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram313_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram337_run box17503_4_gram337_left_eq box17503_4_gram337_right_eq box17503_4_gram338_checked box17503_4_gram341_checked

def box17503_4_gram313 : Tree 11 := .split 0 0x0 8 10 (-145103347932144) box17503_4_gram314 box17503_4_gram337
theorem box17503_4_gram313_checked : box17503_4_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram312_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram313_run box17503_4_gram313_left_eq box17503_4_gram313_right_eq box17503_4_gram314_checked box17503_4_gram337_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
