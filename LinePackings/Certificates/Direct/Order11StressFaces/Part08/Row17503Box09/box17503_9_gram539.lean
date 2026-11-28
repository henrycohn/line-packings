module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram538_left.bind (run row17503Orientation.signs 8 0x91a482a5a285a98082a5a285904182a591a4408184a5))).map Grid.toRows)
private def box17503_9_gram539_run0 : Option (Grid 11) := box17503_9_gram539_run0Rows.map Grid.ofRows
private theorem box17503_9_gram539_run0_eq : (box17503_9_gram538_left.bind (run row17503Orientation.signs 8 0x91a482a5a285a98082a5a285904182a591a4408184a5)) = box17503_9_gram539_run0 := by decide +kernel

private def box17503_9_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram539_run0.bind (run row17503Orientation.signs 3 0x91a482a5a285))).map Grid.toRows)
private def box17503_9_gram539_run8 : Option (Grid 11) := box17503_9_gram539_run8Rows.map Grid.ofRows
private theorem box17503_9_gram539_run8_eq : (box17503_9_gram539_run0.bind (run row17503Orientation.signs 3 0x91a482a5a285)) = box17503_9_gram539_run8 := by decide +kernel

private theorem box17503_9_gram539_run : box17503_9_gram538_left.bind (run row17503Orientation.signs 11 0x91a482a5a285a98082a5a285904182a591a4408184a5) = box17503_9_gram539_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a482a5a285a98082a5a285904182a591a4408184a5 box17503_9_gram539_run0_eq (box17503_9_gram539_run8_eq)

private def box17503_9_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram539_run8 0 0 1 8 (52178918559892) false).map Grid.toRows)
private def box17503_9_gram539_left : Option (Grid 11) := box17503_9_gram539_leftRows.map Grid.ofRows
private theorem box17503_9_gram539_left_eq : splitChild? row17503Orientation.signs box17503_9_gram539_run8 0 0 1 8 (52178918559892) false = box17503_9_gram539_left := by decide +kernel

private def box17503_9_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram539_run8 0 0 1 8 (52178918559892) true).map Grid.toRows)
private def box17503_9_gram539_right : Option (Grid 11) := box17503_9_gram539_rightRows.map Grid.ofRows
private theorem box17503_9_gram539_right_eq : splitChild? row17503Orientation.signs box17503_9_gram539_run8 0 0 1 8 (52178918559892) true = box17503_9_gram539_right := by decide +kernel

private def box17503_9_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram539_left.bind (run row17503Orientation.signs 8 0x4031a9804310403161204310321043817281908170814081904187312180))).map Grid.toRows)
private def box17503_9_gram540_run0 : Option (Grid 11) := box17503_9_gram540_run0Rows.map Grid.ofRows
private theorem box17503_9_gram540_run0_eq : (box17503_9_gram539_left.bind (run row17503Orientation.signs 8 0x4031a9804310403161204310321043817281908170814081904187312180)) = box17503_9_gram540_run0 := by decide +kernel

private def box17503_9_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram540_run0.bind (run row17503Orientation.signs 7 0x4031a98043104031612043103210))).map Grid.toRows)
private def box17503_9_gram540_run8 : Option (Grid 11) := box17503_9_gram540_run8Rows.map Grid.ofRows
private theorem box17503_9_gram540_run8_eq : (box17503_9_gram540_run0.bind (run row17503Orientation.signs 7 0x4031a98043104031612043103210)) = box17503_9_gram540_run8 := by decide +kernel

private theorem box17503_9_gram540_run : box17503_9_gram539_left.bind (run row17503Orientation.signs 15 0x4031a9804310403161204310321043817281908170814081904187312180) = box17503_9_gram540_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x4031a9804310403161204310321043817281908170814081904187312180 box17503_9_gram540_run0_eq (box17503_9_gram540_run8_eq)

private def box17503_9_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram540_run8 0 0 1 10 (173368048372834) false).map Grid.toRows)
private def box17503_9_gram540_left : Option (Grid 11) := box17503_9_gram540_leftRows.map Grid.ofRows
private theorem box17503_9_gram540_left_eq : splitChild? row17503Orientation.signs box17503_9_gram540_run8 0 0 1 10 (173368048372834) false = box17503_9_gram540_left := by decide +kernel

private def box17503_9_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram540_run8 0 0 1 10 (173368048372834) true).map Grid.toRows)
private def box17503_9_gram540_right : Option (Grid 11) := box17503_9_gram540_rightRows.map Grid.ofRows
private theorem box17503_9_gram540_right_eq : splitChild? row17503Orientation.signs box17503_9_gram540_run8 0 0 1 10 (173368048372834) true = box17503_9_gram540_right := by decide +kernel

private def box17503_9_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram540_left.bind (run row17503Orientation.signs 8 0x867151a461949781908191a4431092a1a07140314310))).map Grid.toRows)
private def box17503_9_gram541_run0 : Option (Grid 11) := box17503_9_gram541_run0Rows.map Grid.ofRows
private theorem box17503_9_gram541_run0_eq : (box17503_9_gram540_left.bind (run row17503Orientation.signs 8 0x867151a461949781908191a4431092a1a07140314310)) = box17503_9_gram541_run0 := by decide +kernel

private def box17503_9_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram541_run0.bind (run row17503Orientation.signs 3 0x867151a46194))).map Grid.toRows)
private def box17503_9_gram541_run8 : Option (Grid 11) := box17503_9_gram541_run8Rows.map Grid.ofRows
private theorem box17503_9_gram541_run8_eq : (box17503_9_gram541_run0.bind (run row17503Orientation.signs 3 0x867151a46194)) = box17503_9_gram541_run8 := by decide +kernel

private theorem box17503_9_gram541_run : box17503_9_gram540_left.bind (run row17503Orientation.signs 11 0x867151a461949781908191a4431092a1a07140314310) = box17503_9_gram541_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x867151a461949781908191a4431092a1a07140314310 box17503_9_gram541_run0_eq (box17503_9_gram541_run8_eq)

private def box17503_9_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram541_run8 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram541_left : Option (Grid 11) := box17503_9_gram541_leftRows.map Grid.ofRows
private theorem box17503_9_gram541_left_eq : splitChild? row17503Orientation.signs box17503_9_gram541_run8 0 0 8 10 (-173368048372835) false = box17503_9_gram541_left := by decide +kernel

private def box17503_9_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram541_run8 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram541_right : Option (Grid 11) := box17503_9_gram541_rightRows.map Grid.ofRows
private theorem box17503_9_gram541_right_eq : splitChild? row17503Orientation.signs box17503_9_gram541_run8 0 0 8 10 (-173368048372835) true = box17503_9_gram541_right := by decide +kernel

private def box17503_9_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram541_left.bind (run row17503Orientation.signs 8 0x42966482928142808240429682a5a285825454a14081867184a04280642042966194a084608442814081927184a0421064a991a891a4a084408184a0a980))).map Grid.toRows)
private def box17503_9_gram542_run0 : Option (Grid 11) := box17503_9_gram542_run0Rows.map Grid.ofRows
private theorem box17503_9_gram542_run0_eq : (box17503_9_gram541_left.bind (run row17503Orientation.signs 8 0x42966482928142808240429682a5a285825454a14081867184a04280642042966194a084608442814081927184a0421064a991a891a4a084408184a0a980)) = box17503_9_gram542_run0 := by decide +kernel

private def box17503_9_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram542_run0.bind (run row17503Orientation.signs 8 0x42966482928142808240429682a5a285825454a14081867184a04280642042966194a084608442814081927184a0))).map Grid.toRows)
private def box17503_9_gram542_run8 : Option (Grid 11) := box17503_9_gram542_run8Rows.map Grid.ofRows
private theorem box17503_9_gram542_run8_eq : (box17503_9_gram542_run0.bind (run row17503Orientation.signs 8 0x42966482928142808240429682a5a285825454a14081867184a04280642042966194a084608442814081927184a0)) = box17503_9_gram542_run8 := by decide +kernel

private def box17503_9_gram542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram542_run8.bind (run row17503Orientation.signs 8 0x42966482928142808240429682a5a285825454a14081867184a042806420))).map Grid.toRows)
private def box17503_9_gram542_run16 : Option (Grid 11) := box17503_9_gram542_run16Rows.map Grid.ofRows
private theorem box17503_9_gram542_run16_eq : (box17503_9_gram542_run8.bind (run row17503Orientation.signs 8 0x42966482928142808240429682a5a285825454a14081867184a042806420)) = box17503_9_gram542_run16 := by decide +kernel

private def box17503_9_gram542_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram542_run16.bind (run row17503Orientation.signs 7 0x42966482928142808240429682a5))).map Grid.toRows)
private def box17503_9_gram542_run24 : Option (Grid 11) := box17503_9_gram542_run24Rows.map Grid.ofRows
private theorem box17503_9_gram542_run24_eq : (box17503_9_gram542_run16.bind (run row17503Orientation.signs 7 0x42966482928142808240429682a5)) = box17503_9_gram542_run24 := by decide +kernel

private theorem box17503_9_gram542_run : box17503_9_gram541_left.bind (run row17503Orientation.signs 31 0x42966482928142808240429682a5a285825454a14081867184a04280642042966194a084608442814081927184a0421064a991a891a4a084408184a0a980) = box17503_9_gram542_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x42966482928142808240429682a5a285825454a14081867184a04280642042966194a084608442814081927184a0421064a991a891a4a084408184a0a980 box17503_9_gram542_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x42966482928142808240429682a5a285825454a14081867184a04280642042966194a084608442814081927184a0 box17503_9_gram542_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x42966482928142808240429682a5a285825454a14081867184a042806420 box17503_9_gram542_run16_eq (box17503_9_gram542_run24_eq)))

def box17503_9_gram542 : Tree 11 := .close 31 0x42966482928142808240429682a5a285825454a14081867184a04280642042966194a084608442814081927184a0421064a991a891a4a084408184a0a980
private theorem box17503_9_gram542_checked : box17503_9_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram541_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram542_run (by decide +kernel)

private theorem box17503_9_gram543_run : box17503_9_gram541_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram541_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram541_right

private def box17503_9_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram541_right 0 0 1 8 (27789340888157) false).map Grid.toRows)
private def box17503_9_gram543_left : Option (Grid 11) := box17503_9_gram543_leftRows.map Grid.ofRows
private theorem box17503_9_gram543_left_eq : splitChild? row17503Orientation.signs box17503_9_gram541_right 0 0 1 8 (27789340888157) false = box17503_9_gram543_left := by decide +kernel

private def box17503_9_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram541_right 0 0 1 8 (27789340888157) true).map Grid.toRows)
private def box17503_9_gram543_right : Option (Grid 11) := box17503_9_gram543_rightRows.map Grid.ofRows
private theorem box17503_9_gram543_right_eq : splitChild? row17503Orientation.signs box17503_9_gram541_right 0 0 1 8 (27789340888157) true = box17503_9_gram543_right := by decide +kernel

private def box17503_9_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram543_left.bind (run row17503Orientation.signs 8 0x40838462806286426042428140818671843164806180218082404310421042966084648143819281408186718041873184312180))).map Grid.toRows)
private def box17503_9_gram544_run0 : Option (Grid 11) := box17503_9_gram544_run0Rows.map Grid.ofRows
private theorem box17503_9_gram544_run0_eq : (box17503_9_gram543_left.bind (run row17503Orientation.signs 8 0x40838462806286426042428140818671843164806180218082404310421042966084648143819281408186718041873184312180)) = box17503_9_gram544_run0 := by decide +kernel

private def box17503_9_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram544_run0.bind (run row17503Orientation.signs 8 0x408384628062864260424281408186718431648061802180824043104210429660846481))).map Grid.toRows)
private def box17503_9_gram544_run8 : Option (Grid 11) := box17503_9_gram544_run8Rows.map Grid.ofRows
private theorem box17503_9_gram544_run8_eq : (box17503_9_gram544_run0.bind (run row17503Orientation.signs 8 0x408384628062864260424281408186718431648061802180824043104210429660846481)) = box17503_9_gram544_run8 := by decide +kernel

private def box17503_9_gram544_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram544_run8.bind (run row17503Orientation.signs 8 0x4083846280628642604242814081867184316480))).map Grid.toRows)
private def box17503_9_gram544_run16 : Option (Grid 11) := box17503_9_gram544_run16Rows.map Grid.ofRows
private theorem box17503_9_gram544_run16_eq : (box17503_9_gram544_run8.bind (run row17503Orientation.signs 8 0x4083846280628642604242814081867184316480)) = box17503_9_gram544_run16 := by decide +kernel

private def box17503_9_gram544_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram544_run16.bind (run row17503Orientation.signs 2 0x40838462))).map Grid.toRows)
private def box17503_9_gram544_run24 : Option (Grid 11) := box17503_9_gram544_run24Rows.map Grid.ofRows
private theorem box17503_9_gram544_run24_eq : (box17503_9_gram544_run16.bind (run row17503Orientation.signs 2 0x40838462)) = box17503_9_gram544_run24 := by decide +kernel

private theorem box17503_9_gram544_run : box17503_9_gram543_left.bind (run row17503Orientation.signs 26 0x40838462806286426042428140818671843164806180218082404310421042966084648143819281408186718041873184312180) = box17503_9_gram544_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x40838462806286426042428140818671843164806180218082404310421042966084648143819281408186718041873184312180 box17503_9_gram544_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x408384628062864260424281408186718431648061802180824043104210429660846481 box17503_9_gram544_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x4083846280628642604242814081867184316480 box17503_9_gram544_run16_eq (box17503_9_gram544_run24_eq)))

def box17503_9_gram544 : Tree 11 := .close 26 0x40838462806286426042428140818671843164806180218082404310421042966084648143819281408186718041873184312180
private theorem box17503_9_gram544_checked : box17503_9_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram543_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram544_run (by decide +kernel)

private def box17503_9_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram543_right.bind (run row17503Orientation.signs 8 0x86424280824084206420429682a5a2856084825464806420428140819271843121804310421040818031))).map Grid.toRows)
private def box17503_9_gram545_run0 : Option (Grid 11) := box17503_9_gram545_run0Rows.map Grid.ofRows
private theorem box17503_9_gram545_run0_eq : (box17503_9_gram543_right.bind (run row17503Orientation.signs 8 0x86424280824084206420429682a5a2856084825464806420428140819271843121804310421040818031)) = box17503_9_gram545_run0 := by decide +kernel

private def box17503_9_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram545_run0.bind (run row17503Orientation.signs 8 0x86424280824084206420429682a5a28560848254648064204281))).map Grid.toRows)
private def box17503_9_gram545_run8 : Option (Grid 11) := box17503_9_gram545_run8Rows.map Grid.ofRows
private theorem box17503_9_gram545_run8_eq : (box17503_9_gram545_run0.bind (run row17503Orientation.signs 8 0x86424280824084206420429682a5a28560848254648064204281)) = box17503_9_gram545_run8 := by decide +kernel

private def box17503_9_gram545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram545_run8.bind (run row17503Orientation.signs 5 0x86424280824084206420))).map Grid.toRows)
private def box17503_9_gram545_run16 : Option (Grid 11) := box17503_9_gram545_run16Rows.map Grid.ofRows
private theorem box17503_9_gram545_run16_eq : (box17503_9_gram545_run8.bind (run row17503Orientation.signs 5 0x86424280824084206420)) = box17503_9_gram545_run16 := by decide +kernel

private theorem box17503_9_gram545_run : box17503_9_gram543_right.bind (run row17503Orientation.signs 21 0x86424280824084206420429682a5a2856084825464806420428140819271843121804310421040818031) = box17503_9_gram545_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x86424280824084206420429682a5a2856084825464806420428140819271843121804310421040818031 box17503_9_gram545_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x86424280824084206420429682a5a28560848254648064204281 box17503_9_gram545_run8_eq (box17503_9_gram545_run16_eq))

def box17503_9_gram545 : Tree 11 := .close 21 0x86424280824084206420429682a5a2856084825464806420428140819271843121804310421040818031
private theorem box17503_9_gram545_checked : box17503_9_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram543_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram545_run (by decide +kernel)

def box17503_9_gram543 : Tree 11 := .split 0 0x0 1 8 (27789340888157) box17503_9_gram544 box17503_9_gram545
private theorem box17503_9_gram543_checked : box17503_9_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram541_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram543_run box17503_9_gram543_left_eq box17503_9_gram543_right_eq box17503_9_gram544_checked box17503_9_gram545_checked

def box17503_9_gram541 : Tree 11 := .split 11 0x867151a461949781908191a4431092a1a07140314310 8 10 (-173368048372835) box17503_9_gram542 box17503_9_gram543
private theorem box17503_9_gram541_checked : box17503_9_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram540_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram541_run box17503_9_gram541_left_eq box17503_9_gram541_right_eq box17503_9_gram542_checked box17503_9_gram543_checked

private def box17503_9_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram540_right.bind (run row17503Orientation.signs 8 0x53a8a3859081408153a8a38591a4a34184a0a980908191a4a071a041))).map Grid.toRows)
private def box17503_9_gram546_run0 : Option (Grid 11) := box17503_9_gram546_run0Rows.map Grid.ofRows
private theorem box17503_9_gram546_run0_eq : (box17503_9_gram540_right.bind (run row17503Orientation.signs 8 0x53a8a3859081408153a8a38591a4a34184a0a980908191a4a071a041)) = box17503_9_gram546_run0 := by decide +kernel

private def box17503_9_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram546_run0.bind (run row17503Orientation.signs 6 0x53a8a3859081408153a8a385))).map Grid.toRows)
private def box17503_9_gram546_run8 : Option (Grid 11) := box17503_9_gram546_run8Rows.map Grid.ofRows
private theorem box17503_9_gram546_run8_eq : (box17503_9_gram546_run0.bind (run row17503Orientation.signs 6 0x53a8a3859081408153a8a385)) = box17503_9_gram546_run8 := by decide +kernel

private theorem box17503_9_gram546_run : box17503_9_gram540_right.bind (run row17503Orientation.signs 14 0x53a8a3859081408153a8a38591a4a34184a0a980908191a4a071a041) = box17503_9_gram546_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x53a8a3859081408153a8a38591a4a34184a0a980908191a4a071a041 box17503_9_gram546_run0_eq (box17503_9_gram546_run8_eq)

private def box17503_9_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram546_run8 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram546_left : Option (Grid 11) := box17503_9_gram546_leftRows.map Grid.ofRows
private theorem box17503_9_gram546_left_eq : splitChild? row17503Orientation.signs box17503_9_gram546_run8 0 0 8 10 (-173368048372835) false = box17503_9_gram546_left := by decide +kernel

private def box17503_9_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram546_run8 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram546_right : Option (Grid 11) := box17503_9_gram546_rightRows.map Grid.ofRows
private theorem box17503_9_gram546_right_eq : splitChild? row17503Orientation.signs box17503_9_gram546_run8 0 0 8 10 (-173368048372835) true = box17503_9_gram546_right := by decide +kernel

private def box17503_9_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram546_left.bind (run row17503Orientation.signs 8 0x8462862184a04280218082406420429682a5619460848073a2534281408186719271a34184a042a0431064a953a891a8a38591a470a46194a08487a19781408184a0a980))).map Grid.toRows)
private def box17503_9_gram547_run0 : Option (Grid 11) := box17503_9_gram547_run0Rows.map Grid.ofRows
private theorem box17503_9_gram547_run0_eq : (box17503_9_gram546_left.bind (run row17503Orientation.signs 8 0x8462862184a04280218082406420429682a5619460848073a2534281408186719271a34184a042a0431064a953a891a8a38591a470a46194a08487a19781408184a0a980)) = box17503_9_gram547_run0 := by decide +kernel

private def box17503_9_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram547_run0.bind (run row17503Orientation.signs 8 0x8462862184a04280218082406420429682a5619460848073a2534281408186719271a34184a042a0431064a953a891a8a38591a4))).map Grid.toRows)
private def box17503_9_gram547_run8 : Option (Grid 11) := box17503_9_gram547_run8Rows.map Grid.ofRows
private theorem box17503_9_gram547_run8_eq : (box17503_9_gram547_run0.bind (run row17503Orientation.signs 8 0x8462862184a04280218082406420429682a5619460848073a2534281408186719271a34184a042a0431064a953a891a8a38591a4)) = box17503_9_gram547_run8 := by decide +kernel

private def box17503_9_gram547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram547_run8.bind (run row17503Orientation.signs 8 0x8462862184a04280218082406420429682a5619460848073a2534281408186719271a341))).map Grid.toRows)
private def box17503_9_gram547_run16 : Option (Grid 11) := box17503_9_gram547_run16Rows.map Grid.ofRows
private theorem box17503_9_gram547_run16_eq : (box17503_9_gram547_run8.bind (run row17503Orientation.signs 8 0x8462862184a04280218082406420429682a5619460848073a2534281408186719271a341)) = box17503_9_gram547_run16 := by decide +kernel

private def box17503_9_gram547_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram547_run16.bind (run row17503Orientation.signs 8 0x8462862184a04280218082406420429682a56194))).map Grid.toRows)
private def box17503_9_gram547_run24 : Option (Grid 11) := box17503_9_gram547_run24Rows.map Grid.ofRows
private theorem box17503_9_gram547_run24_eq : (box17503_9_gram547_run16.bind (run row17503Orientation.signs 8 0x8462862184a04280218082406420429682a56194)) = box17503_9_gram547_run24 := by decide +kernel

private def box17503_9_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram547_run24.bind (run row17503Orientation.signs 2 0x84628621))).map Grid.toRows)
private def box17503_9_gram547_run32 : Option (Grid 11) := box17503_9_gram547_run32Rows.map Grid.ofRows
private theorem box17503_9_gram547_run32_eq : (box17503_9_gram547_run24.bind (run row17503Orientation.signs 2 0x84628621)) = box17503_9_gram547_run32 := by decide +kernel

private theorem box17503_9_gram547_run : box17503_9_gram546_left.bind (run row17503Orientation.signs 34 0x8462862184a04280218082406420429682a5619460848073a2534281408186719271a34184a042a0431064a953a891a8a38591a470a46194a08487a19781408184a0a980) = box17503_9_gram547_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x8462862184a04280218082406420429682a5619460848073a2534281408186719271a34184a042a0431064a953a891a8a38591a470a46194a08487a19781408184a0a980 box17503_9_gram547_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x8462862184a04280218082406420429682a5619460848073a2534281408186719271a34184a042a0431064a953a891a8a38591a4 box17503_9_gram547_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x8462862184a04280218082406420429682a5619460848073a2534281408186719271a341 box17503_9_gram547_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8462862184a04280218082406420429682a56194 box17503_9_gram547_run24_eq (box17503_9_gram547_run32_eq))))

def box17503_9_gram547 : Tree 11 := .close 34 0x8462862184a04280218082406420429682a5619460848073a2534281408186719271a34184a042a0431064a953a891a8a38591a470a46194a08487a19781408184a0a980
private theorem box17503_9_gram547_checked : box17503_9_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram546_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram547_run (by decide +kernel)

private def box17503_9_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram546_right.bind (run row17503Orientation.signs 8 0x612043103210218053a882a5a3856194a253408184a042a053a8a285408184a0))).map Grid.toRows)
private def box17503_9_gram548_run0 : Option (Grid 11) := box17503_9_gram548_run0Rows.map Grid.ofRows
private theorem box17503_9_gram548_run0_eq : (box17503_9_gram546_right.bind (run row17503Orientation.signs 8 0x612043103210218053a882a5a3856194a253408184a042a053a8a285408184a0)) = box17503_9_gram548_run0 := by decide +kernel

private def box17503_9_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram548_run0.bind (run row17503Orientation.signs 8 0x612043103210218053a882a5a3856194))).map Grid.toRows)
private def box17503_9_gram548_run8 : Option (Grid 11) := box17503_9_gram548_run8Rows.map Grid.ofRows
private theorem box17503_9_gram548_run8_eq : (box17503_9_gram548_run0.bind (run row17503Orientation.signs 8 0x612043103210218053a882a5a3856194)) = box17503_9_gram548_run8 := by decide +kernel

private theorem box17503_9_gram548_run : box17503_9_gram546_right.bind (run row17503Orientation.signs 16 0x612043103210218053a882a5a3856194a253408184a042a053a8a285408184a0) = box17503_9_gram548_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x612043103210218053a882a5a3856194a253408184a042a053a8a285408184a0 box17503_9_gram548_run0_eq (box17503_9_gram548_run8_eq)

private def box17503_9_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram548_run8 0 0 1 8 (27789340888157) false).map Grid.toRows)
private def box17503_9_gram548_left : Option (Grid 11) := box17503_9_gram548_leftRows.map Grid.ofRows
private theorem box17503_9_gram548_left_eq : splitChild? row17503Orientation.signs box17503_9_gram548_run8 0 0 1 8 (27789340888157) false = box17503_9_gram548_left := by decide +kernel

private def box17503_9_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram548_run8 0 0 1 8 (27789340888157) true).map Grid.toRows)
private def box17503_9_gram548_right : Option (Grid 11) := box17503_9_gram548_rightRows.map Grid.ofRows
private theorem box17503_9_gram548_right_eq : splitChild? row17503Orientation.signs box17503_9_gram548_run8 0 0 1 8 (27789340888157) true = box17503_9_gram548_right := by decide +kernel

private def box17503_9_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram548_left.bind (run row17503Orientation.signs 8 0x806286426042428140818421218082408420429682a56084a2536481a38192814281408186718041873184312180))).map Grid.toRows)
private def box17503_9_gram549_run0 : Option (Grid 11) := box17503_9_gram549_run0Rows.map Grid.ofRows
private theorem box17503_9_gram549_run0_eq : (box17503_9_gram548_left.bind (run row17503Orientation.signs 8 0x806286426042428140818421218082408420429682a56084a2536481a38192814281408186718041873184312180)) = box17503_9_gram549_run0 := by decide +kernel

private def box17503_9_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram549_run0.bind (run row17503Orientation.signs 8 0x806286426042428140818421218082408420429682a56084a2536481a381))).map Grid.toRows)
private def box17503_9_gram549_run8 : Option (Grid 11) := box17503_9_gram549_run8Rows.map Grid.ofRows
private theorem box17503_9_gram549_run8_eq : (box17503_9_gram549_run0.bind (run row17503Orientation.signs 8 0x806286426042428140818421218082408420429682a56084a2536481a381)) = box17503_9_gram549_run8 := by decide +kernel

private def box17503_9_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram549_run8.bind (run row17503Orientation.signs 7 0x8062864260424281408184212180))).map Grid.toRows)
private def box17503_9_gram549_run16 : Option (Grid 11) := box17503_9_gram549_run16Rows.map Grid.ofRows
private theorem box17503_9_gram549_run16_eq : (box17503_9_gram549_run8.bind (run row17503Orientation.signs 7 0x8062864260424281408184212180)) = box17503_9_gram549_run16 := by decide +kernel

private theorem box17503_9_gram549_run : box17503_9_gram548_left.bind (run row17503Orientation.signs 23 0x806286426042428140818421218082408420429682a56084a2536481a38192814281408186718041873184312180) = box17503_9_gram549_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x806286426042428140818421218082408420429682a56084a2536481a38192814281408186718041873184312180 box17503_9_gram549_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x806286426042428140818421218082408420429682a56084a2536481a381 box17503_9_gram549_run8_eq (box17503_9_gram549_run16_eq))

def box17503_9_gram549 : Tree 11 := .close 23 0x806286426042428140818421218082408420429682a56084a2536481a38192814281408186718041873184312180
private theorem box17503_9_gram549_checked : box17503_9_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram548_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram549_run (by decide +kernel)

private def box17503_9_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram548_right.bind (run row17503Orientation.signs 8 0x8621824061204296619491a2a9806480a2539081408186719271843121804310321091a89781408180312180))).map Grid.toRows)
private def box17503_9_gram550_run0 : Option (Grid 11) := box17503_9_gram550_run0Rows.map Grid.ofRows
private theorem box17503_9_gram550_run0_eq : (box17503_9_gram548_right.bind (run row17503Orientation.signs 8 0x8621824061204296619491a2a9806480a2539081408186719271843121804310321091a89781408180312180)) = box17503_9_gram550_run0 := by decide +kernel

private def box17503_9_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram550_run0.bind (run row17503Orientation.signs 8 0x8621824061204296619491a2a9806480a25390814081867192718431))).map Grid.toRows)
private def box17503_9_gram550_run8 : Option (Grid 11) := box17503_9_gram550_run8Rows.map Grid.ofRows
private theorem box17503_9_gram550_run8_eq : (box17503_9_gram550_run0.bind (run row17503Orientation.signs 8 0x8621824061204296619491a2a9806480a25390814081867192718431)) = box17503_9_gram550_run8 := by decide +kernel

private def box17503_9_gram550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram550_run8.bind (run row17503Orientation.signs 6 0x8621824061204296619491a2))).map Grid.toRows)
private def box17503_9_gram550_run16 : Option (Grid 11) := box17503_9_gram550_run16Rows.map Grid.ofRows
private theorem box17503_9_gram550_run16_eq : (box17503_9_gram550_run8.bind (run row17503Orientation.signs 6 0x8621824061204296619491a2)) = box17503_9_gram550_run16 := by decide +kernel

private theorem box17503_9_gram550_run : box17503_9_gram548_right.bind (run row17503Orientation.signs 22 0x8621824061204296619491a2a9806480a2539081408186719271843121804310321091a89781408180312180) = box17503_9_gram550_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8621824061204296619491a2a9806480a2539081408186719271843121804310321091a89781408180312180 box17503_9_gram550_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8621824061204296619491a2a9806480a25390814081867192718431 box17503_9_gram550_run8_eq (box17503_9_gram550_run16_eq))

def box17503_9_gram550 : Tree 11 := .close 22 0x8621824061204296619491a2a9806480a2539081408186719271843121804310321091a89781408180312180
private theorem box17503_9_gram550_checked : box17503_9_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram548_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram550_run (by decide +kernel)

def box17503_9_gram548 : Tree 11 := .split 16 0x612043103210218053a882a5a3856194a253408184a042a053a8a285408184a0 1 8 (27789340888157) box17503_9_gram549 box17503_9_gram550
private theorem box17503_9_gram548_checked : box17503_9_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram546_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram548_run box17503_9_gram548_left_eq box17503_9_gram548_right_eq box17503_9_gram549_checked box17503_9_gram550_checked

def box17503_9_gram546 : Tree 11 := .split 14 0x53a8a3859081408153a8a38591a4a34184a0a980908191a4a071a041 8 10 (-173368048372835) box17503_9_gram547 box17503_9_gram548
private theorem box17503_9_gram546_checked : box17503_9_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram540_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram546_run box17503_9_gram546_left_eq box17503_9_gram546_right_eq box17503_9_gram547_checked box17503_9_gram548_checked

def box17503_9_gram540 : Tree 11 := .split 15 0x4031a9804310403161204310321043817281908170814081904187312180 1 10 (173368048372834) box17503_9_gram541 box17503_9_gram546
private theorem box17503_9_gram540_checked : box17503_9_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram539_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram540_run box17503_9_gram540_left_eq box17503_9_gram540_right_eq box17503_9_gram541_checked box17503_9_gram546_checked

private def box17503_9_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram539_right.bind (run row17503Orientation.signs 8 0x4210408184a964a9a980908191a4a98061209041218091a840818031))).map Grid.toRows)
private def box17503_9_gram551_run0 : Option (Grid 11) := box17503_9_gram551_run0Rows.map Grid.ofRows
private theorem box17503_9_gram551_run0_eq : (box17503_9_gram539_right.bind (run row17503Orientation.signs 8 0x4210408184a964a9a980908191a4a98061209041218091a840818031)) = box17503_9_gram551_run0 := by decide +kernel

private def box17503_9_gram551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram551_run0.bind (run row17503Orientation.signs 6 0x4210408184a964a9a9809081))).map Grid.toRows)
private def box17503_9_gram551_run8 : Option (Grid 11) := box17503_9_gram551_run8Rows.map Grid.ofRows
private theorem box17503_9_gram551_run8_eq : (box17503_9_gram551_run0.bind (run row17503Orientation.signs 6 0x4210408184a964a9a9809081)) = box17503_9_gram551_run8 := by decide +kernel

private theorem box17503_9_gram551_run : box17503_9_gram539_right.bind (run row17503Orientation.signs 14 0x4210408184a964a9a980908191a4a98061209041218091a840818031) = box17503_9_gram551_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x4210408184a964a9a980908191a4a98061209041218091a840818031 box17503_9_gram551_run0_eq (box17503_9_gram551_run8_eq)

private def box17503_9_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram551_run8 0 0 1 10 (173368048372834) false).map Grid.toRows)
private def box17503_9_gram551_left : Option (Grid 11) := box17503_9_gram551_leftRows.map Grid.ofRows
private theorem box17503_9_gram551_left_eq : splitChild? row17503Orientation.signs box17503_9_gram551_run8 0 0 1 10 (173368048372834) false = box17503_9_gram551_left := by decide +kernel

private def box17503_9_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram551_run8 0 0 1 10 (173368048372834) true).map Grid.toRows)
private def box17503_9_gram551_right : Option (Grid 11) := box17503_9_gram551_rightRows.map Grid.ofRows
private theorem box17503_9_gram551_right_eq : splitChild? row17503Orientation.signs box17503_9_gram551_run8 0 0 1 10 (173368048372834) true = box17503_9_gram551_right := by decide +kernel

private def box17503_9_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram551_left.bind (run row17503Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box17503_9_gram552_run0 : Option (Grid 11) := box17503_9_gram552_run0Rows.map Grid.ofRows
private theorem box17503_9_gram552_run0_eq : (box17503_9_gram551_left.bind (run row17503Orientation.signs 1 0x42a1)) = box17503_9_gram552_run0 := by decide +kernel

private theorem box17503_9_gram552_run : box17503_9_gram551_left.bind (run row17503Orientation.signs 1 0x42a1) = box17503_9_gram552_run0 :=
  box17503_9_gram552_run0_eq

private def box17503_9_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram552_run0 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram552_left : Option (Grid 11) := box17503_9_gram552_leftRows.map Grid.ofRows
private theorem box17503_9_gram552_left_eq : splitChild? row17503Orientation.signs box17503_9_gram552_run0 0 0 8 10 (-173368048372835) false = box17503_9_gram552_left := by decide +kernel

private def box17503_9_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram552_run0 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram552_right : Option (Grid 11) := box17503_9_gram552_rightRows.map Grid.ofRows
private theorem box17503_9_gram552_right_eq : splitChild? row17503Orientation.signs box17503_9_gram552_run0 0 0 8 10 (-173368048372835) true = box17503_9_gram552_right := by decide +kernel

private def box17503_9_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram552_left.bind (run row17503Orientation.signs 8 0x8420429682a5a285648242808240429684a964a992a1a980))).map Grid.toRows)
private def box17503_9_gram553_run0 : Option (Grid 11) := box17503_9_gram553_run0Rows.map Grid.ofRows
private theorem box17503_9_gram553_run0_eq : (box17503_9_gram552_left.bind (run row17503Orientation.signs 8 0x8420429682a5a285648242808240429684a964a992a1a980)) = box17503_9_gram553_run0 := by decide +kernel

private def box17503_9_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram553_run0.bind (run row17503Orientation.signs 4 0x8420429682a5a285))).map Grid.toRows)
private def box17503_9_gram553_run8 : Option (Grid 11) := box17503_9_gram553_run8Rows.map Grid.ofRows
private theorem box17503_9_gram553_run8_eq : (box17503_9_gram553_run0.bind (run row17503Orientation.signs 4 0x8420429682a5a285)) = box17503_9_gram553_run8 := by decide +kernel

private theorem box17503_9_gram553_run : box17503_9_gram552_left.bind (run row17503Orientation.signs 12 0x8420429682a5a285648242808240429684a964a992a1a980) = box17503_9_gram553_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8420429682a5a285648242808240429684a964a992a1a980 box17503_9_gram553_run0_eq (box17503_9_gram553_run8_eq)

def box17503_9_gram553 : Tree 11 := .close 12 0x8420429682a5a285648242808240429684a964a992a1a980
private theorem box17503_9_gram553_checked : box17503_9_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram552_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram553_run (by decide +kernel)

private theorem box17503_9_gram554_run : box17503_9_gram552_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram552_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram552_right

private def box17503_9_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram552_right 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram554_left : Option (Grid 11) := box17503_9_gram554_leftRows.map Grid.ofRows
private theorem box17503_9_gram554_left_eq : splitChild? row17503Orientation.signs box17503_9_gram552_right 0 0 1 8 (76568496231627) false = box17503_9_gram554_left := by decide +kernel

private def box17503_9_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram552_right 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram554_right : Option (Grid 11) := box17503_9_gram554_rightRows.map Grid.ofRows
private theorem box17503_9_gram554_right_eq : splitChild? row17503Orientation.signs box17503_9_gram552_right 0 0 1 8 (76568496231627) true = box17503_9_gram554_right := by decide +kernel

private def box17503_9_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram554_left.bind (run row17503Orientation.signs 8 0x829182618621618021806120821021a982a5a285619460848692917297629281728182717261218064206120729682a5a28591a46194825454a291a292a1a98042802180642082a5a28591a482544081a041428084a140818031))).map Grid.toRows)
private def box17503_9_gram555_run0 : Option (Grid 11) := box17503_9_gram555_run0Rows.map Grid.ofRows
private theorem box17503_9_gram555_run0_eq : (box17503_9_gram554_left.bind (run row17503Orientation.signs 8 0x829182618621618021806120821021a982a5a285619460848692917297629281728182717261218064206120729682a5a28591a46194825454a291a292a1a98042802180642082a5a28591a482544081a041428084a140818031)) = box17503_9_gram555_run0 := by decide +kernel

private def box17503_9_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram555_run0.bind (run row17503Orientation.signs 8 0x829182618621618021806120821021a982a5a285619460848692917297629281728182717261218064206120729682a5a28591a46194825454a291a292a1a98042802180642082a5a285))).map Grid.toRows)
private def box17503_9_gram555_run8 : Option (Grid 11) := box17503_9_gram555_run8Rows.map Grid.ofRows
private theorem box17503_9_gram555_run8_eq : (box17503_9_gram555_run0.bind (run row17503Orientation.signs 8 0x829182618621618021806120821021a982a5a285619460848692917297629281728182717261218064206120729682a5a28591a46194825454a291a292a1a98042802180642082a5a285)) = box17503_9_gram555_run8 := by decide +kernel

private def box17503_9_gram555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram555_run8.bind (run row17503Orientation.signs 8 0x829182618621618021806120821021a982a5a285619460848692917297629281728182717261218064206120729682a5a28591a46194825454a2))).map Grid.toRows)
private def box17503_9_gram555_run16 : Option (Grid 11) := box17503_9_gram555_run16Rows.map Grid.ofRows
private theorem box17503_9_gram555_run16_eq : (box17503_9_gram555_run8.bind (run row17503Orientation.signs 8 0x829182618621618021806120821021a982a5a285619460848692917297629281728182717261218064206120729682a5a28591a46194825454a2)) = box17503_9_gram555_run16 := by decide +kernel

private def box17503_9_gram555_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram555_run16.bind (run row17503Orientation.signs 8 0x829182618621618021806120821021a982a5a28561946084869291729762928172818271726121806420))).map Grid.toRows)
private def box17503_9_gram555_run24 : Option (Grid 11) := box17503_9_gram555_run24Rows.map Grid.ofRows
private theorem box17503_9_gram555_run24_eq : (box17503_9_gram555_run16.bind (run row17503Orientation.signs 8 0x829182618621618021806120821021a982a5a28561946084869291729762928172818271726121806420)) = box17503_9_gram555_run24 := by decide +kernel

private def box17503_9_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram555_run24.bind (run row17503Orientation.signs 8 0x829182618621618021806120821021a982a5a285619460848692))).map Grid.toRows)
private def box17503_9_gram555_run32 : Option (Grid 11) := box17503_9_gram555_run32Rows.map Grid.ofRows
private theorem box17503_9_gram555_run32_eq : (box17503_9_gram555_run24.bind (run row17503Orientation.signs 8 0x829182618621618021806120821021a982a5a285619460848692)) = box17503_9_gram555_run32 := by decide +kernel

private def box17503_9_gram555_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram555_run32.bind (run row17503Orientation.signs 5 0x82918261862161802180))).map Grid.toRows)
private def box17503_9_gram555_run40 : Option (Grid 11) := box17503_9_gram555_run40Rows.map Grid.ofRows
private theorem box17503_9_gram555_run40_eq : (box17503_9_gram555_run32.bind (run row17503Orientation.signs 5 0x82918261862161802180)) = box17503_9_gram555_run40 := by decide +kernel

private theorem box17503_9_gram555_run : box17503_9_gram554_left.bind (run row17503Orientation.signs 45 0x829182618621618021806120821021a982a5a285619460848692917297629281728182717261218064206120729682a5a28591a46194825454a291a292a1a98042802180642082a5a28591a482544081a041428084a140818031) = box17503_9_gram555_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x829182618621618021806120821021a982a5a285619460848692917297629281728182717261218064206120729682a5a28591a46194825454a291a292a1a98042802180642082a5a28591a482544081a041428084a140818031 box17503_9_gram555_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x829182618621618021806120821021a982a5a285619460848692917297629281728182717261218064206120729682a5a28591a46194825454a291a292a1a98042802180642082a5a285 box17503_9_gram555_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x829182618621618021806120821021a982a5a285619460848692917297629281728182717261218064206120729682a5a28591a46194825454a2 box17503_9_gram555_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x829182618621618021806120821021a982a5a28561946084869291729762928172818271726121806420 box17503_9_gram555_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x829182618621618021806120821021a982a5a285619460848692 box17503_9_gram555_run32_eq (box17503_9_gram555_run40_eq)))))

def box17503_9_gram555 : Tree 11 := .close 45 0x829182618621618021806120821021a982a5a285619460848692917297629281728182717261218064206120729682a5a28591a46194825454a291a292a1a98042802180642082a5a28591a482544081a041428084a140818031
private theorem box17503_9_gram555_checked : box17503_9_gram555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram554_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram555_run (by decide +kernel)

private def box17503_9_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram554_right.bind (run row17503Orientation.signs 8 0x82919281823121808210321021a982a5a28591a2328182717261a98021806120729682a5a285619492a1908182312180321064a982a5a28591a48254a9804280218091a890a8a098a081908140818031))).map Grid.toRows)
private def box17503_9_gram556_run0 : Option (Grid 11) := box17503_9_gram556_run0Rows.map Grid.ofRows
private theorem box17503_9_gram556_run0_eq : (box17503_9_gram554_right.bind (run row17503Orientation.signs 8 0x82919281823121808210321021a982a5a28591a2328182717261a98021806120729682a5a285619492a1908182312180321064a982a5a28591a48254a9804280218091a890a8a098a081908140818031)) = box17503_9_gram556_run0 := by decide +kernel

private def box17503_9_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram556_run0.bind (run row17503Orientation.signs 8 0x82919281823121808210321021a982a5a28591a2328182717261a98021806120729682a5a285619492a1908182312180321064a982a5a28591a48254a9804280))).map Grid.toRows)
private def box17503_9_gram556_run8 : Option (Grid 11) := box17503_9_gram556_run8Rows.map Grid.ofRows
private theorem box17503_9_gram556_run8_eq : (box17503_9_gram556_run0.bind (run row17503Orientation.signs 8 0x82919281823121808210321021a982a5a28591a2328182717261a98021806120729682a5a285619492a1908182312180321064a982a5a28591a48254a9804280)) = box17503_9_gram556_run8 := by decide +kernel

private def box17503_9_gram556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram556_run8.bind (run row17503Orientation.signs 8 0x82919281823121808210321021a982a5a28591a2328182717261a98021806120729682a5a285619492a1908182312180))).map Grid.toRows)
private def box17503_9_gram556_run16 : Option (Grid 11) := box17503_9_gram556_run16Rows.map Grid.ofRows
private theorem box17503_9_gram556_run16_eq : (box17503_9_gram556_run8.bind (run row17503Orientation.signs 8 0x82919281823121808210321021a982a5a28591a2328182717261a98021806120729682a5a285619492a1908182312180)) = box17503_9_gram556_run16 := by decide +kernel

private def box17503_9_gram556_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram556_run16.bind (run row17503Orientation.signs 8 0x82919281823121808210321021a982a5a28591a2328182717261a98021806120))).map Grid.toRows)
private def box17503_9_gram556_run24 : Option (Grid 11) := box17503_9_gram556_run24Rows.map Grid.ofRows
private theorem box17503_9_gram556_run24_eq : (box17503_9_gram556_run16.bind (run row17503Orientation.signs 8 0x82919281823121808210321021a982a5a28591a2328182717261a98021806120)) = box17503_9_gram556_run24 := by decide +kernel

private def box17503_9_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram556_run24.bind (run row17503Orientation.signs 8 0x82919281823121808210321021a982a5))).map Grid.toRows)
private def box17503_9_gram556_run32 : Option (Grid 11) := box17503_9_gram556_run32Rows.map Grid.ofRows
private theorem box17503_9_gram556_run32_eq : (box17503_9_gram556_run24.bind (run row17503Orientation.signs 8 0x82919281823121808210321021a982a5)) = box17503_9_gram556_run32 := by decide +kernel

private theorem box17503_9_gram556_run : box17503_9_gram554_right.bind (run row17503Orientation.signs 40 0x82919281823121808210321021a982a5a28591a2328182717261a98021806120729682a5a285619492a1908182312180321064a982a5a28591a48254a9804280218091a890a8a098a081908140818031) = box17503_9_gram556_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x82919281823121808210321021a982a5a28591a2328182717261a98021806120729682a5a285619492a1908182312180321064a982a5a28591a48254a9804280218091a890a8a098a081908140818031 box17503_9_gram556_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x82919281823121808210321021a982a5a28591a2328182717261a98021806120729682a5a285619492a1908182312180321064a982a5a28591a48254a9804280 box17503_9_gram556_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x82919281823121808210321021a982a5a28591a2328182717261a98021806120729682a5a285619492a1908182312180 box17503_9_gram556_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x82919281823121808210321021a982a5a28591a2328182717261a98021806120 box17503_9_gram556_run24_eq (box17503_9_gram556_run32_eq))))

def box17503_9_gram556 : Tree 11 := .close 40 0x82919281823121808210321021a982a5a28591a2328182717261a98021806120729682a5a285619492a1908182312180321064a982a5a28591a48254a9804280218091a890a8a098a081908140818031
private theorem box17503_9_gram556_checked : box17503_9_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram554_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram556_run (by decide +kernel)

def box17503_9_gram554 : Tree 11 := .split 0 0x0 1 8 (76568496231627) box17503_9_gram555 box17503_9_gram556
private theorem box17503_9_gram554_checked : box17503_9_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram552_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram554_run box17503_9_gram554_left_eq box17503_9_gram554_right_eq box17503_9_gram555_checked box17503_9_gram556_checked

def box17503_9_gram552 : Tree 11 := .split 1 0x42a1 8 10 (-173368048372835) box17503_9_gram553 box17503_9_gram554
private theorem box17503_9_gram552_checked : box17503_9_gram552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram551_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram552_run box17503_9_gram552_left_eq box17503_9_gram552_right_eq box17503_9_gram553_checked box17503_9_gram554_checked

private def box17503_9_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram551_right.bind (run row17503Orientation.signs 8 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a9729661946084906286719271a031a980648084a97296a38591a46194608486719271a031a980421064a991a46194978190814081a98091a890a891a4718387a184a1a041))).map Grid.toRows)
private def box17503_9_gram557_run0 : Option (Grid 11) := box17503_9_gram557_run0Rows.map Grid.ofRows
private theorem box17503_9_gram557_run0_eq : (box17503_9_gram551_right.bind (run row17503Orientation.signs 8 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a9729661946084906286719271a031a980648084a97296a38591a46194608486719271a031a980421064a991a46194978190814081a98091a890a891a4718387a184a1a041)) = box17503_9_gram557_run0 := by decide +kernel

private def box17503_9_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram557_run0.bind (run row17503Orientation.signs 8 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a9729661946084906286719271a031a980648084a97296a38591a46194608486719271a031a980421064a991a46194978190814081))).map Grid.toRows)
private def box17503_9_gram557_run8 : Option (Grid 11) := box17503_9_gram557_run8Rows.map Grid.ofRows
private theorem box17503_9_gram557_run8_eq : (box17503_9_gram557_run0.bind (run row17503Orientation.signs 8 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a9729661946084906286719271a031a980648084a97296a38591a46194608486719271a031a980421064a991a46194978190814081)) = box17503_9_gram557_run8 := by decide +kernel

private def box17503_9_gram557_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram557_run8.bind (run row17503Orientation.signs 8 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a9729661946084906286719271a031a980648084a97296a38591a46194608486719271a031))).map Grid.toRows)
private def box17503_9_gram557_run16 : Option (Grid 11) := box17503_9_gram557_run16Rows.map Grid.ofRows
private theorem box17503_9_gram557_run16_eq : (box17503_9_gram557_run8.bind (run row17503Orientation.signs 8 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a9729661946084906286719271a031a980648084a97296a38591a46194608486719271a031)) = box17503_9_gram557_run16 := by decide +kernel

private def box17503_9_gram557_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram557_run16.bind (run row17503Orientation.signs 8 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a9729661946084906286719271a031a980648084a9))).map Grid.toRows)
private def box17503_9_gram557_run24 : Option (Grid 11) := box17503_9_gram557_run24Rows.map Grid.ofRows
private theorem box17503_9_gram557_run24_eq : (box17503_9_gram557_run16.bind (run row17503Orientation.signs 8 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a9729661946084906286719271a031a980648084a9)) = box17503_9_gram557_run24 := by decide +kernel

private def box17503_9_gram557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram557_run24.bind (run row17503Orientation.signs 8 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a972966194))).map Grid.toRows)
private def box17503_9_gram557_run32 : Option (Grid 11) := box17503_9_gram557_run32Rows.map Grid.ofRows
private theorem box17503_9_gram557_run32_eq : (box17503_9_gram557_run24.bind (run row17503Orientation.signs 8 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a972966194)) = box17503_9_gram557_run32 := by decide +kernel

private def box17503_9_gram557_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram557_run32.bind (run row17503Orientation.signs 8 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081))).map Grid.toRows)
private def box17503_9_gram557_run40 : Option (Grid 11) := box17503_9_gram557_run40Rows.map Grid.ofRows
private theorem box17503_9_gram557_run40_eq : (box17503_9_gram557_run32.bind (run row17503Orientation.signs 8 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081)) = box17503_9_gram557_run40 := by decide +kernel

private def box17503_9_gram557_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram557_run40.bind (run row17503Orientation.signs 8 0xa42121808240429682a5a2856482428182717261849021808240))).map Grid.toRows)
private def box17503_9_gram557_run48 : Option (Grid 11) := box17503_9_gram557_run48Rows.map Grid.ofRows
private theorem box17503_9_gram557_run48_eq : (box17503_9_gram557_run40.bind (run row17503Orientation.signs 8 0xa42121808240429682a5a2856482428182717261849021808240)) = box17503_9_gram557_run48 := by decide +kernel

private def box17503_9_gram557_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram557_run48.bind (run row17503Orientation.signs 5 0xa42121808240429682a5))).map Grid.toRows)
private def box17503_9_gram557_run56 : Option (Grid 11) := box17503_9_gram557_run56Rows.map Grid.ofRows
private theorem box17503_9_gram557_run56_eq : (box17503_9_gram557_run48.bind (run row17503Orientation.signs 5 0xa42121808240429682a5)) = box17503_9_gram557_run56 := by decide +kernel

private theorem box17503_9_gram557_run : box17503_9_gram551_right.bind (run row17503Orientation.signs 61 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a9729661946084906286719271a031a980648084a97296a38591a46194608486719271a031a980421064a991a46194978190814081a98091a890a891a4718387a184a1a041) = box17503_9_gram557_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a9729661946084906286719271a031a980648084a97296a38591a46194608486719271a031a980421064a991a46194978190814081a98091a890a891a4718387a184a1a041 box17503_9_gram557_run0_eq (run_from_eq row17503Orientation.signs 8 45 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a9729661946084906286719271a031a980648084a97296a38591a46194608486719271a031a980421064a991a46194978190814081 box17503_9_gram557_run8_eq (run_from_eq row17503Orientation.signs 8 37 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a9729661946084906286719271a031a980648084a97296a38591a46194608486719271a031 box17503_9_gram557_run16_eq (run_from_eq row17503Orientation.signs 8 29 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a9729661946084906286719271a031a980648084a9 box17503_9_gram557_run24_eq (run_from_eq row17503Orientation.signs 8 21 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a972966194 box17503_9_gram557_run32_eq (run_from_eq row17503Orientation.signs 8 13 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081 box17503_9_gram557_run40_eq (run_from_eq row17503Orientation.signs 8 5 0xa42121808240429682a5a2856482428182717261849021808240 box17503_9_gram557_run48_eq (box17503_9_gram557_run56_eq)))))))

def box17503_9_gram557 : Tree 11 := .close 61 0xa42121808240429682a5a285648242818271726184902180824084a97296429682a5a285619490626081408186719271a980648084a9729661946084906286719271a031a980648084a97296a38591a46194608486719271a031a980421064a991a46194978190814081a98091a890a891a4718387a184a1a041
private theorem box17503_9_gram557_checked : box17503_9_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram551_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram557_run (by decide +kernel)

def box17503_9_gram551 : Tree 11 := .split 14 0x4210408184a964a9a980908191a4a98061209041218091a840818031 1 10 (173368048372834) box17503_9_gram552 box17503_9_gram557
private theorem box17503_9_gram551_checked : box17503_9_gram551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram539_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram551_run box17503_9_gram551_left_eq box17503_9_gram551_right_eq box17503_9_gram552_checked box17503_9_gram557_checked

def box17503_9_gram539 : Tree 11 := .split 11 0x91a482a5a285a98082a5a285904182a591a4408184a5 1 8 (52178918559892) box17503_9_gram540 box17503_9_gram551
theorem box17503_9_gram539_checked : box17503_9_gram539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram538_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram539_run box17503_9_gram539_left_eq box17503_9_gram539_right_eq box17503_9_gram540_checked box17503_9_gram551_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
