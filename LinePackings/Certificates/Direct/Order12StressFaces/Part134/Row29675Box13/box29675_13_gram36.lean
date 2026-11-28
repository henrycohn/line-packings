module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box13.Bounds

/-! # Gram checks for row 29675 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram2_right.bind (run row29675Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29675_13_gram36_run0 : Option (Grid 12) := box29675_13_gram36_run0Rows.map Grid.ofRows
private theorem box29675_13_gram36_run0_eq : (box29675_13_gram2_right.bind (run row29675Orientation.signs 1 0x8740)) = box29675_13_gram36_run0 := by decide +kernel

private theorem box29675_13_gram36_run : box29675_13_gram2_right.bind (run row29675Orientation.signs 1 0x8740) = box29675_13_gram36_run0 :=
  box29675_13_gram36_run0_eq

private def box29675_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram36_run0 0 0 1 8 (-70646293411742) false).map Grid.toRows)
private def box29675_13_gram36_left : Option (Grid 12) := box29675_13_gram36_leftRows.map Grid.ofRows
private theorem box29675_13_gram36_left_eq : splitChild? row29675Orientation.signs box29675_13_gram36_run0 0 0 1 8 (-70646293411742) false = box29675_13_gram36_left := by decide +kernel

private def box29675_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram36_run0 0 0 1 8 (-70646293411742) true).map Grid.toRows)
private def box29675_13_gram36_right : Option (Grid 12) := box29675_13_gram36_rightRows.map Grid.ofRows
private theorem box29675_13_gram36_right_eq : splitChild? row29675Orientation.signs box29675_13_gram36_run0 0 0 1 8 (-70646293411742) true = box29675_13_gram36_right := by decide +kernel

private def box29675_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram36_left.bind (run row29675Orientation.signs 4 0xb1857184b8919081))).map Grid.toRows)
private def box29675_13_gram37_run0 : Option (Grid 12) := box29675_13_gram37_run0Rows.map Grid.ofRows
private theorem box29675_13_gram37_run0_eq : (box29675_13_gram36_left.bind (run row29675Orientation.signs 4 0xb1857184b8919081)) = box29675_13_gram37_run0 := by decide +kernel

private theorem box29675_13_gram37_run : box29675_13_gram36_left.bind (run row29675Orientation.signs 4 0xb1857184b8919081) = box29675_13_gram37_run0 :=
  box29675_13_gram37_run0_eq

private def box29675_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram37_run0 0 0 0 8 (156022729835017) false).map Grid.toRows)
private def box29675_13_gram37_left : Option (Grid 12) := box29675_13_gram37_leftRows.map Grid.ofRows
private theorem box29675_13_gram37_left_eq : splitChild? row29675Orientation.signs box29675_13_gram37_run0 0 0 0 8 (156022729835017) false = box29675_13_gram37_left := by decide +kernel

private def box29675_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram37_run0 0 0 0 8 (156022729835017) true).map Grid.toRows)
private def box29675_13_gram37_right : Option (Grid 12) := box29675_13_gram37_rightRows.map Grid.ofRows
private theorem box29675_13_gram37_right_eq : splitChild? row29675Orientation.signs box29675_13_gram37_run0 0 0 0 8 (156022729835017) true = box29675_13_gram37_right := by decide +kernel

private def box29675_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram37_left.bind (run row29675Orientation.signs 3 0xa174a4707082))).map Grid.toRows)
private def box29675_13_gram38_run0 : Option (Grid 12) := box29675_13_gram38_run0Rows.map Grid.ofRows
private theorem box29675_13_gram38_run0_eq : (box29675_13_gram37_left.bind (run row29675Orientation.signs 3 0xa174a4707082)) = box29675_13_gram38_run0 := by decide +kernel

private theorem box29675_13_gram38_run : box29675_13_gram37_left.bind (run row29675Orientation.signs 3 0xa174a4707082) = box29675_13_gram38_run0 :=
  box29675_13_gram38_run0_eq

private def box29675_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram38_run0 0 0 0 8 (135915706181967) false).map Grid.toRows)
private def box29675_13_gram38_left : Option (Grid 12) := box29675_13_gram38_leftRows.map Grid.ofRows
private theorem box29675_13_gram38_left_eq : splitChild? row29675Orientation.signs box29675_13_gram38_run0 0 0 0 8 (135915706181967) false = box29675_13_gram38_left := by decide +kernel

private def box29675_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram38_run0 0 0 0 8 (135915706181967) true).map Grid.toRows)
private def box29675_13_gram38_right : Option (Grid 12) := box29675_13_gram38_rightRows.map Grid.ofRows
private theorem box29675_13_gram38_right_eq : splitChild? row29675Orientation.signs box29675_13_gram38_run0 0 0 0 8 (135915706181967) true = box29675_13_gram38_right := by decide +kernel

private theorem box29675_13_gram39_run : box29675_13_gram38_left.bind (run row29675Orientation.signs 0 0x0) = box29675_13_gram38_left :=
  run_from_zero row29675Orientation.signs 0 box29675_13_gram38_left

private def box29675_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram38_left 0 0 1 8 (-86618195320066) false).map Grid.toRows)
private def box29675_13_gram39_left : Option (Grid 12) := box29675_13_gram39_leftRows.map Grid.ofRows
private theorem box29675_13_gram39_left_eq : splitChild? row29675Orientation.signs box29675_13_gram38_left 0 0 1 8 (-86618195320066) false = box29675_13_gram39_left := by decide +kernel

private def box29675_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram38_left 0 0 1 8 (-86618195320066) true).map Grid.toRows)
private def box29675_13_gram39_right : Option (Grid 12) := box29675_13_gram39_rightRows.map Grid.ofRows
private theorem box29675_13_gram39_right_eq : splitChild? row29675Orientation.signs box29675_13_gram38_left 0 0 1 8 (-86618195320066) true = box29675_13_gram39_right := by decide +kernel

private def box29675_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram39_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_13_gram40_run0 : Option (Grid 12) := box29675_13_gram40_run0Rows.map Grid.ofRows
private theorem box29675_13_gram40_run0_eq : (box29675_13_gram39_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_13_gram40_run0 := by decide +kernel

private theorem box29675_13_gram40_run : box29675_13_gram39_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_13_gram40_run0 :=
  box29675_13_gram40_run0_eq

def box29675_13_gram40 : Tree 12 := .close 1 0x8210
private theorem box29675_13_gram40_checked : box29675_13_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box29675_13_gram40_run (by decide +kernel)

private def box29675_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram39_right.bind (run row29675Orientation.signs 7 0xa541a47040314350548143815081))).map Grid.toRows)
private def box29675_13_gram41_run0 : Option (Grid 12) := box29675_13_gram41_run0Rows.map Grid.ofRows
private theorem box29675_13_gram41_run0_eq : (box29675_13_gram39_right.bind (run row29675Orientation.signs 7 0xa541a47040314350548143815081)) = box29675_13_gram41_run0 := by decide +kernel

private theorem box29675_13_gram41_run : box29675_13_gram39_right.bind (run row29675Orientation.signs 7 0xa541a47040314350548143815081) = box29675_13_gram41_run0 :=
  box29675_13_gram41_run0_eq

private def box29675_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram41_run0 0 0 0 8 (125862194355442) false).map Grid.toRows)
private def box29675_13_gram41_left : Option (Grid 12) := box29675_13_gram41_leftRows.map Grid.ofRows
private theorem box29675_13_gram41_left_eq : splitChild? row29675Orientation.signs box29675_13_gram41_run0 0 0 0 8 (125862194355442) false = box29675_13_gram41_left := by decide +kernel

private def box29675_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram41_run0 0 0 0 8 (125862194355442) true).map Grid.toRows)
private def box29675_13_gram41_right : Option (Grid 12) := box29675_13_gram41_rightRows.map Grid.ofRows
private theorem box29675_13_gram41_right_eq : splitChild? row29675Orientation.signs box29675_13_gram41_run0 0 0 0 8 (125862194355442) true = box29675_13_gram41_right := by decide +kernel

private def box29675_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram41_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_13_gram42_run0 : Option (Grid 12) := box29675_13_gram42_run0Rows.map Grid.ofRows
private theorem box29675_13_gram42_run0_eq : (box29675_13_gram41_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_13_gram42_run0 := by decide +kernel

private theorem box29675_13_gram42_run : box29675_13_gram41_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_13_gram42_run0 :=
  box29675_13_gram42_run0_eq

private def box29675_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram42_run0 0 0 1 8 (-78632244365904) false).map Grid.toRows)
private def box29675_13_gram42_left : Option (Grid 12) := box29675_13_gram42_leftRows.map Grid.ofRows
private theorem box29675_13_gram42_left_eq : splitChild? row29675Orientation.signs box29675_13_gram42_run0 0 0 1 8 (-78632244365904) false = box29675_13_gram42_left := by decide +kernel

private def box29675_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram42_run0 0 0 1 8 (-78632244365904) true).map Grid.toRows)
private def box29675_13_gram42_right : Option (Grid 12) := box29675_13_gram42_rightRows.map Grid.ofRows
private theorem box29675_13_gram42_right_eq : splitChild? row29675Orientation.signs box29675_13_gram42_run0 0 0 1 8 (-78632244365904) true = box29675_13_gram42_right := by decide +kernel

private def box29675_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram42_left.bind (run row29675Orientation.signs 32 0x21b6b275b175718461848672648175b0b740b7a6b485618476a2b840b82064a7b485a275b07575b0b470a450a5b6b7a6657275b07680645060b2b250b075a253b740a5406187b7a67584b052b7817681b7a0a470ba408740b0945283b85153414031b485b1857184658361832183b8915481438190815081328061808310))).map Grid.toRows)
private def box29675_13_gram43_run0 : Option (Grid 12) := box29675_13_gram43_run0Rows.map Grid.ofRows
private theorem box29675_13_gram43_run0_eq : (box29675_13_gram42_left.bind (run row29675Orientation.signs 32 0x21b6b275b175718461848672648175b0b740b7a6b485618476a2b840b82064a7b485a275b07575b0b470a450a5b6b7a6657275b07680645060b2b250b075a253b740a5406187b7a67584b052b7817681b7a0a470ba408740b0945283b85153414031b485b1857184658361832183b8915481438190815081328061808310)) = box29675_13_gram43_run0 := by decide +kernel

private def box29675_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram43_run0.bind (run row29675Orientation.signs 31 0x21b6b275b175718461848672648175b0b740b7a6b485618476a2b840b82064a7b485a275b07575b0b470a450a5b6b7a6657275b07680645060b2b250b075))).map Grid.toRows)
private def box29675_13_gram43_run32 : Option (Grid 12) := box29675_13_gram43_run32Rows.map Grid.ofRows
private theorem box29675_13_gram43_run32_eq : (box29675_13_gram43_run0.bind (run row29675Orientation.signs 31 0x21b6b275b175718461848672648175b0b740b7a6b485618476a2b840b82064a7b485a275b07575b0b470a450a5b6b7a6657275b07680645060b2b250b075)) = box29675_13_gram43_run32 := by decide +kernel

private theorem box29675_13_gram43_run : box29675_13_gram42_left.bind (run row29675Orientation.signs 63 0x21b6b275b175718461848672648175b0b740b7a6b485618476a2b840b82064a7b485a275b07575b0b470a450a5b6b7a6657275b07680645060b2b250b075a253b740a5406187b7a67584b052b7817681b7a0a470ba408740b0945283b85153414031b485b1857184658361832183b8915481438190815081328061808310) = box29675_13_gram43_run32 :=
  run_from_eq row29675Orientation.signs 32 31 0x21b6b275b175718461848672648175b0b740b7a6b485618476a2b840b82064a7b485a275b07575b0b470a450a5b6b7a6657275b07680645060b2b250b075a253b740a5406187b7a67584b052b7817681b7a0a470ba408740b0945283b85153414031b485b1857184658361832183b8915481438190815081328061808310 box29675_13_gram43_run0_eq (box29675_13_gram43_run32_eq)

def box29675_13_gram43 : Tree 12 := .close 63 0x21b6b275b175718461848672648175b0b740b7a6b485618476a2b840b82064a7b485a275b07575b0b470a450a5b6b7a6657275b07680645060b2b250b075a253b740a5406187b7a67584b052b7817681b7a0a470ba408740b0945283b85153414031b485b1857184658361832183b8915481438190815081328061808310
private theorem box29675_13_gram43_checked : box29675_13_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box29675_13_gram43_run (by decide +kernel)

private def box29675_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram42_right.bind (run row29675Orientation.signs 13 0x40314350ba40a540b0945341403143505341b485548143815081))).map Grid.toRows)
private def box29675_13_gram44_run0 : Option (Grid 12) := box29675_13_gram44_run0Rows.map Grid.ofRows
private theorem box29675_13_gram44_run0_eq : (box29675_13_gram42_right.bind (run row29675Orientation.signs 13 0x40314350ba40a540b0945341403143505341b485548143815081)) = box29675_13_gram44_run0 := by decide +kernel

private theorem box29675_13_gram44_run : box29675_13_gram42_right.bind (run row29675Orientation.signs 13 0x40314350ba40a540b0945341403143505341b485548143815081) = box29675_13_gram44_run0 :=
  box29675_13_gram44_run0_eq

private def box29675_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram44_run0 0 0 0 8 (120835438442180) false).map Grid.toRows)
private def box29675_13_gram44_left : Option (Grid 12) := box29675_13_gram44_leftRows.map Grid.ofRows
private theorem box29675_13_gram44_left_eq : splitChild? row29675Orientation.signs box29675_13_gram44_run0 0 0 0 8 (120835438442180) false = box29675_13_gram44_left := by decide +kernel

private def box29675_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram44_run0 0 0 0 8 (120835438442180) true).map Grid.toRows)
private def box29675_13_gram44_right : Option (Grid 12) := box29675_13_gram44_rightRows.map Grid.ofRows
private theorem box29675_13_gram44_right_eq : splitChild? row29675Orientation.signs box29675_13_gram44_run0 0 0 0 8 (120835438442180) true = box29675_13_gram44_right := by decide +kernel

private def box29675_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram44_left.bind (run row29675Orientation.signs 32 0xb07575845074875475b2b06270627680b280b870874052b6b7a6b275b07570627680b740b7a6b48560b276a2b870b820a275b07560828672b051a5b6b7a6b17576a26572b750b7a6a2757584718476a2ba408740a540a5b6a275b0947584657240317680a470a4504350ba408740a540a5b665725341403176807584a253653260324381328087408310))).map Grid.toRows)
private def box29675_13_gram45_run0 : Option (Grid 12) := box29675_13_gram45_run0Rows.map Grid.ofRows
private theorem box29675_13_gram45_run0_eq : (box29675_13_gram44_left.bind (run row29675Orientation.signs 32 0xb07575845074875475b2b06270627680b280b870874052b6b7a6b275b07570627680b740b7a6b48560b276a2b870b820a275b07560828672b051a5b6b7a6b17576a26572b750b7a6a2757584718476a2ba408740a540a5b6a275b0947584657240317680a470a4504350ba408740a540a5b665725341403176807584a253653260324381328087408310)) = box29675_13_gram45_run0 := by decide +kernel

private def box29675_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram45_run0.bind (run row29675Orientation.signs 32 0xb07575845074875475b2b06270627680b280b870874052b6b7a6b275b07570627680b740b7a6b48560b276a2b870b820a275b07560828672b051a5b6b7a6b17576a26572b750b7a6a275))).map Grid.toRows)
private def box29675_13_gram45_run32 : Option (Grid 12) := box29675_13_gram45_run32Rows.map Grid.ofRows
private theorem box29675_13_gram45_run32_eq : (box29675_13_gram45_run0.bind (run row29675Orientation.signs 32 0xb07575845074875475b2b06270627680b280b870874052b6b7a6b275b07570627680b740b7a6b48560b276a2b870b820a275b07560828672b051a5b6b7a6b17576a26572b750b7a6a275)) = box29675_13_gram45_run32 := by decide +kernel

private def box29675_13_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram45_run32.bind (run row29675Orientation.signs 5 0xb07575845074875475b2))).map Grid.toRows)
private def box29675_13_gram45_run64 : Option (Grid 12) := box29675_13_gram45_run64Rows.map Grid.ofRows
private theorem box29675_13_gram45_run64_eq : (box29675_13_gram45_run32.bind (run row29675Orientation.signs 5 0xb07575845074875475b2)) = box29675_13_gram45_run64 := by decide +kernel

private theorem box29675_13_gram45_run : box29675_13_gram44_left.bind (run row29675Orientation.signs 69 0xb07575845074875475b2b06270627680b280b870874052b6b7a6b275b07570627680b740b7a6b48560b276a2b870b820a275b07560828672b051a5b6b7a6b17576a26572b750b7a6a2757584718476a2ba408740a540a5b6a275b0947584657240317680a470a4504350ba408740a540a5b665725341403176807584a253653260324381328087408310) = box29675_13_gram45_run64 :=
  run_from_eq row29675Orientation.signs 32 37 0xb07575845074875475b2b06270627680b280b870874052b6b7a6b275b07570627680b740b7a6b48560b276a2b870b820a275b07560828672b051a5b6b7a6b17576a26572b750b7a6a2757584718476a2ba408740a540a5b6a275b0947584657240317680a470a4504350ba408740a540a5b665725341403176807584a253653260324381328087408310 box29675_13_gram45_run0_eq (run_from_eq row29675Orientation.signs 32 5 0xb07575845074875475b2b06270627680b280b870874052b6b7a6b275b07570627680b740b7a6b48560b276a2b870b820a275b07560828672b051a5b6b7a6b17576a26572b750b7a6a275 box29675_13_gram45_run32_eq (box29675_13_gram45_run64_eq))

def box29675_13_gram45 : Tree 12 := .close 69 0xb07575845074875475b2b06270627680b280b870874052b6b7a6b275b07570627680b740b7a6b48560b276a2b870b820a275b07560828672b051a5b6b7a6b17576a26572b750b7a6a2757584718476a2ba408740a540a5b6a275b0947584657240317680a470a4504350ba408740a540a5b665725341403176807584a253653260324381328087408310
private theorem box29675_13_gram45_checked : box29675_13_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box29675_13_gram45_run (by decide +kernel)

private def box29675_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram44_right.bind (run row29675Orientation.signs 32 0xb572b752b7a0b25052b6b275b075657275b0b7a6b07576a2b750b7a6a27575847680ba408740a540a5b6a253657240317680a470ba408740b0947584708265326032438190815081328087408310))).map Grid.toRows)
private def box29675_13_gram46_run0 : Option (Grid 12) := box29675_13_gram46_run0Rows.map Grid.ofRows
private theorem box29675_13_gram46_run0_eq : (box29675_13_gram44_right.bind (run row29675Orientation.signs 32 0xb572b752b7a0b25052b6b275b075657275b0b7a6b07576a2b750b7a6a27575847680ba408740a540a5b6a253657240317680a470ba408740b0947584708265326032438190815081328087408310)) = box29675_13_gram46_run0 := by decide +kernel

private def box29675_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram46_run0.bind (run row29675Orientation.signs 7 0xb572b752b7a0b25052b6b275b075))).map Grid.toRows)
private def box29675_13_gram46_run32 : Option (Grid 12) := box29675_13_gram46_run32Rows.map Grid.ofRows
private theorem box29675_13_gram46_run32_eq : (box29675_13_gram46_run0.bind (run row29675Orientation.signs 7 0xb572b752b7a0b25052b6b275b075)) = box29675_13_gram46_run32 := by decide +kernel

private theorem box29675_13_gram46_run : box29675_13_gram44_right.bind (run row29675Orientation.signs 39 0xb572b752b7a0b25052b6b275b075657275b0b7a6b07576a2b750b7a6a27575847680ba408740a540a5b6a253657240317680a470ba408740b0947584708265326032438190815081328087408310) = box29675_13_gram46_run32 :=
  run_from_eq row29675Orientation.signs 32 7 0xb572b752b7a0b25052b6b275b075657275b0b7a6b07576a2b750b7a6a27575847680ba408740a540a5b6a253657240317680a470ba408740b0947584708265326032438190815081328087408310 box29675_13_gram46_run0_eq (box29675_13_gram46_run32_eq)

def box29675_13_gram46 : Tree 12 := .close 39 0xb572b752b7a0b25052b6b275b075657275b0b7a6b07576a2b750b7a6a27575847680ba408740a540a5b6a253657240317680a470ba408740b0947584708265326032438190815081328087408310
private theorem box29675_13_gram46_checked : box29675_13_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box29675_13_gram46_run (by decide +kernel)

def box29675_13_gram44 : Tree 12 := .split 13 0x40314350ba40a540b0945341403143505341b485548143815081 0 8 (120835438442180) box29675_13_gram45 box29675_13_gram46
private theorem box29675_13_gram44_checked : box29675_13_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box29675_13_gram44_run box29675_13_gram44_left_eq box29675_13_gram44_right_eq box29675_13_gram45_checked box29675_13_gram46_checked

def box29675_13_gram42 : Tree 12 := .split 1 0x6082 1 8 (-78632244365904) box29675_13_gram43 box29675_13_gram44
private theorem box29675_13_gram42_checked : box29675_13_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box29675_13_gram42_run box29675_13_gram42_left_eq box29675_13_gram42_right_eq box29675_13_gram43_checked box29675_13_gram44_checked

private def box29675_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram41_right.bind (run row29675Orientation.signs 18 0xb485b094b732b89153414031a470735075847082b1524381908150813280218087408310))).map Grid.toRows)
private def box29675_13_gram47_run0 : Option (Grid 12) := box29675_13_gram47_run0Rows.map Grid.ofRows
private theorem box29675_13_gram47_run0_eq : (box29675_13_gram41_right.bind (run row29675Orientation.signs 18 0xb485b094b732b89153414031a470735075847082b1524381908150813280218087408310)) = box29675_13_gram47_run0 := by decide +kernel

private theorem box29675_13_gram47_run : box29675_13_gram41_right.bind (run row29675Orientation.signs 18 0xb485b094b732b89153414031a470735075847082b1524381908150813280218087408310) = box29675_13_gram47_run0 :=
  box29675_13_gram47_run0_eq

private def box29675_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram47_run0 0 0 1 8 (-78632244365904) false).map Grid.toRows)
private def box29675_13_gram47_left : Option (Grid 12) := box29675_13_gram47_leftRows.map Grid.ofRows
private theorem box29675_13_gram47_left_eq : splitChild? row29675Orientation.signs box29675_13_gram47_run0 0 0 1 8 (-78632244365904) false = box29675_13_gram47_left := by decide +kernel

private def box29675_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram47_run0 0 0 1 8 (-78632244365904) true).map Grid.toRows)
private def box29675_13_gram47_right : Option (Grid 12) := box29675_13_gram47_rightRows.map Grid.ofRows
private theorem box29675_13_gram47_right_eq : splitChild? row29675Orientation.signs box29675_13_gram47_run0 0 0 1 8 (-78632244365904) true = box29675_13_gram47_right := by decide +kernel

private def box29675_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram47_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_13_gram48_run0 : Option (Grid 12) := box29675_13_gram48_run0Rows.map Grid.ofRows
private theorem box29675_13_gram48_run0_eq : (box29675_13_gram47_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_13_gram48_run0 := by decide +kernel

private theorem box29675_13_gram48_run : box29675_13_gram47_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_13_gram48_run0 :=
  box29675_13_gram48_run0_eq

def box29675_13_gram48 : Tree 12 := .close 1 0x8210
private theorem box29675_13_gram48_checked : box29675_13_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box29675_13_gram48_run (by decide +kernel)

private def box29675_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram47_right.bind (run row29675Orientation.signs 26 0x52b6b275657275b0b7a07540b075b0945283708253414031b7507540b7a6b485b0947584875376325481438150817350ba407540))).map Grid.toRows)
private def box29675_13_gram49_run0 : Option (Grid 12) := box29675_13_gram49_run0Rows.map Grid.ofRows
private theorem box29675_13_gram49_run0_eq : (box29675_13_gram47_right.bind (run row29675Orientation.signs 26 0x52b6b275657275b0b7a07540b075b0945283708253414031b7507540b7a6b485b0947584875376325481438150817350ba407540)) = box29675_13_gram49_run0 := by decide +kernel

private theorem box29675_13_gram49_run : box29675_13_gram47_right.bind (run row29675Orientation.signs 26 0x52b6b275657275b0b7a07540b075b0945283708253414031b7507540b7a6b485b0947584875376325481438150817350ba407540) = box29675_13_gram49_run0 :=
  box29675_13_gram49_run0_eq

def box29675_13_gram49 : Tree 12 := .close 26 0x52b6b275657275b0b7a07540b075b0945283708253414031b7507540b7a6b485b0947584875376325481438150817350ba407540
private theorem box29675_13_gram49_checked : box29675_13_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box29675_13_gram49_run (by decide +kernel)

def box29675_13_gram47 : Tree 12 := .split 18 0xb485b094b732b89153414031a470735075847082b1524381908150813280218087408310 1 8 (-78632244365904) box29675_13_gram48 box29675_13_gram49
private theorem box29675_13_gram47_checked : box29675_13_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram41_right = true :=
  Tree.checkToFrom_split_eq box29675_13_gram47_run box29675_13_gram47_left_eq box29675_13_gram47_right_eq box29675_13_gram48_checked box29675_13_gram49_checked

def box29675_13_gram41 : Tree 12 := .split 7 0xa541a47040314350548143815081 0 8 (125862194355442) box29675_13_gram42 box29675_13_gram47
private theorem box29675_13_gram41_checked : box29675_13_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box29675_13_gram41_run box29675_13_gram41_left_eq box29675_13_gram41_right_eq box29675_13_gram42_checked box29675_13_gram47_checked

def box29675_13_gram39 : Tree 12 := .split 0 0x0 1 8 (-86618195320066) box29675_13_gram40 box29675_13_gram41
private theorem box29675_13_gram39_checked : box29675_13_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box29675_13_gram39_run box29675_13_gram39_left_eq box29675_13_gram39_right_eq box29675_13_gram40_checked box29675_13_gram41_checked

private def box29675_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram38_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_13_gram50_run0 : Option (Grid 12) := box29675_13_gram50_run0Rows.map Grid.ofRows
private theorem box29675_13_gram50_run0_eq : (box29675_13_gram38_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_13_gram50_run0 := by decide +kernel

private theorem box29675_13_gram50_run : box29675_13_gram38_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_13_gram50_run0 :=
  box29675_13_gram50_run0_eq

def box29675_13_gram50 : Tree 12 := .close 1 0x8210
private theorem box29675_13_gram50_checked : box29675_13_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box29675_13_gram50_run (by decide +kernel)

def box29675_13_gram38 : Tree 12 := .split 3 0xa174a4707082 0 8 (135915706181967) box29675_13_gram39 box29675_13_gram50
private theorem box29675_13_gram38_checked : box29675_13_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box29675_13_gram38_run box29675_13_gram38_left_eq box29675_13_gram38_right_eq box29675_13_gram39_checked box29675_13_gram50_checked

private def box29675_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram37_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_13_gram51_run0 : Option (Grid 12) := box29675_13_gram51_run0Rows.map Grid.ofRows
private theorem box29675_13_gram51_run0_eq : (box29675_13_gram37_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_13_gram51_run0 := by decide +kernel

private theorem box29675_13_gram51_run : box29675_13_gram37_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_13_gram51_run0 :=
  box29675_13_gram51_run0_eq

def box29675_13_gram51 : Tree 12 := .close 1 0x8210
private theorem box29675_13_gram51_checked : box29675_13_gram51.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box29675_13_gram51_run (by decide +kernel)

def box29675_13_gram37 : Tree 12 := .split 4 0xb1857184b8919081 0 8 (156022729835017) box29675_13_gram38 box29675_13_gram51
private theorem box29675_13_gram37_checked : box29675_13_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box29675_13_gram37_run box29675_13_gram37_left_eq box29675_13_gram37_right_eq box29675_13_gram38_checked box29675_13_gram51_checked

private def box29675_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram36_right.bind (run row29675Orientation.signs 2 0x51845481))).map Grid.toRows)
private def box29675_13_gram52_run0 : Option (Grid 12) := box29675_13_gram52_run0Rows.map Grid.ofRows
private theorem box29675_13_gram52_run0_eq : (box29675_13_gram36_right.bind (run row29675Orientation.signs 2 0x51845481)) = box29675_13_gram52_run0 := by decide +kernel

private theorem box29675_13_gram52_run : box29675_13_gram36_right.bind (run row29675Orientation.signs 2 0x51845481) = box29675_13_gram52_run0 :=
  box29675_13_gram52_run0_eq

def box29675_13_gram52 : Tree 12 := .close 2 0x51845481
private theorem box29675_13_gram52_checked : box29675_13_gram52.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box29675_13_gram52_run (by decide +kernel)

def box29675_13_gram36 : Tree 12 := .split 1 0x8740 1 8 (-70646293411742) box29675_13_gram37 box29675_13_gram52
theorem box29675_13_gram36_checked : box29675_13_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box29675_13_gram36_run box29675_13_gram36_left_eq box29675_13_gram36_right_eq box29675_13_gram37_checked box29675_13_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
