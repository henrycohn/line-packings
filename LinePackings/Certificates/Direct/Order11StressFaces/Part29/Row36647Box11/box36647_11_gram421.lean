module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_11_gram421_run : box36647_11_gram225_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram225_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram225_right

private def box36647_11_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram225_right 0 0 5 6 (149470853236539) false).map Grid.toRows)
private def box36647_11_gram421_left : Option (Grid 11) := box36647_11_gram421_leftRows.map Grid.ofRows
private theorem box36647_11_gram421_left_eq : splitChild? row36647Orientation.signs box36647_11_gram225_right 0 0 5 6 (149470853236539) false = box36647_11_gram421_left := by decide +kernel

private def box36647_11_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram225_right 0 0 5 6 (149470853236539) true).map Grid.toRows)
private def box36647_11_gram421_right : Option (Grid 11) := box36647_11_gram421_rightRows.map Grid.ofRows
private theorem box36647_11_gram421_right_eq : splitChild? row36647Orientation.signs box36647_11_gram225_right 0 0 5 6 (149470853236539) true = box36647_11_gram421_right := by decide +kernel

private def box36647_11_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram421_left.bind (run row36647Orientation.signs 2 0x21a5a265))).map Grid.toRows)
private def box36647_11_gram422_run0 : Option (Grid 11) := box36647_11_gram422_run0Rows.map Grid.ofRows
private theorem box36647_11_gram422_run0_eq : (box36647_11_gram421_left.bind (run row36647Orientation.signs 2 0x21a5a265)) = box36647_11_gram422_run0 := by decide +kernel

private theorem box36647_11_gram422_run : box36647_11_gram421_left.bind (run row36647Orientation.signs 2 0x21a5a265) = box36647_11_gram422_run0 :=
  box36647_11_gram422_run0_eq

private def box36647_11_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram422_run0 0 0 4 6 (-124518222493662) false).map Grid.toRows)
private def box36647_11_gram422_left : Option (Grid 11) := box36647_11_gram422_leftRows.map Grid.ofRows
private theorem box36647_11_gram422_left_eq : splitChild? row36647Orientation.signs box36647_11_gram422_run0 0 0 4 6 (-124518222493662) false = box36647_11_gram422_left := by decide +kernel

private def box36647_11_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram422_run0 0 0 4 6 (-124518222493662) true).map Grid.toRows)
private def box36647_11_gram422_right : Option (Grid 11) := box36647_11_gram422_rightRows.map Grid.ofRows
private theorem box36647_11_gram422_right_eq : splitChild? row36647Orientation.signs box36647_11_gram422_run0 0 0 4 6 (-124518222493662) true = box36647_11_gram422_right := by decide +kernel

private def box36647_11_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram422_left.bind (run row36647Orientation.signs 2 0x615242a6))).map Grid.toRows)
private def box36647_11_gram423_run0 : Option (Grid 11) := box36647_11_gram423_run0Rows.map Grid.ofRows
private theorem box36647_11_gram423_run0_eq : (box36647_11_gram422_left.bind (run row36647Orientation.signs 2 0x615242a6)) = box36647_11_gram423_run0 := by decide +kernel

private theorem box36647_11_gram423_run : box36647_11_gram422_left.bind (run row36647Orientation.signs 2 0x615242a6) = box36647_11_gram423_run0 :=
  box36647_11_gram423_run0_eq

private def box36647_11_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram423_run0 0 0 4 5 (24707699522148) false).map Grid.toRows)
private def box36647_11_gram423_left : Option (Grid 11) := box36647_11_gram423_leftRows.map Grid.ofRows
private theorem box36647_11_gram423_left_eq : splitChild? row36647Orientation.signs box36647_11_gram423_run0 0 0 4 5 (24707699522148) false = box36647_11_gram423_left := by decide +kernel

private def box36647_11_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram423_run0 0 0 4 5 (24707699522148) true).map Grid.toRows)
private def box36647_11_gram423_right : Option (Grid 11) := box36647_11_gram423_rightRows.map Grid.ofRows
private theorem box36647_11_gram423_right_eq : splitChild? row36647Orientation.signs box36647_11_gram423_run0 0 0 4 5 (24707699522148) true = box36647_11_gram423_right := by decide +kernel

private def box36647_11_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram423_left.bind (run row36647Orientation.signs 8 0x986481949164615221a661949154615221a6619495649154))).map Grid.toRows)
private def box36647_11_gram424_run0 : Option (Grid 11) := box36647_11_gram424_run0Rows.map Grid.ofRows
private theorem box36647_11_gram424_run0_eq : (box36647_11_gram423_left.bind (run row36647Orientation.signs 8 0x986481949164615221a661949154615221a6619495649154)) = box36647_11_gram424_run0 := by decide +kernel

private def box36647_11_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram424_run0.bind (run row36647Orientation.signs 4 0x9864819491646152))).map Grid.toRows)
private def box36647_11_gram424_run8 : Option (Grid 11) := box36647_11_gram424_run8Rows.map Grid.ofRows
private theorem box36647_11_gram424_run8_eq : (box36647_11_gram424_run0.bind (run row36647Orientation.signs 4 0x9864819491646152)) = box36647_11_gram424_run8 := by decide +kernel

private theorem box36647_11_gram424_run : box36647_11_gram423_left.bind (run row36647Orientation.signs 12 0x986481949164615221a661949154615221a6619495649154) = box36647_11_gram424_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x986481949164615221a661949154615221a6619495649154 box36647_11_gram424_run0_eq (box36647_11_gram424_run8_eq)

private def box36647_11_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram424_run8 0 0 5 6 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram424_left : Option (Grid 11) := box36647_11_gram424_leftRows.map Grid.ofRows
private theorem box36647_11_gram424_left_eq : splitChild? row36647Orientation.signs box36647_11_gram424_run8 0 0 5 6 (124518222493661) false = box36647_11_gram424_left := by decide +kernel

private def box36647_11_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram424_run8 0 0 5 6 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram424_right : Option (Grid 11) := box36647_11_gram424_rightRows.map Grid.ofRows
private theorem box36647_11_gram424_right_eq : splitChild? row36647Orientation.signs box36647_11_gram424_run8 0 0 5 6 (124518222493661) true = box36647_11_gram424_right := by decide +kernel

private def box36647_11_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram424_left.bind (run row36647Orientation.signs 8 0x40656052506160414051502186a5a265216585646152))).map Grid.toRows)
private def box36647_11_gram425_run0 : Option (Grid 11) := box36647_11_gram425_run0Rows.map Grid.ofRows
private theorem box36647_11_gram425_run0_eq : (box36647_11_gram424_left.bind (run row36647Orientation.signs 8 0x40656052506160414051502186a5a265216585646152)) = box36647_11_gram425_run0 := by decide +kernel

private def box36647_11_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram425_run0.bind (run row36647Orientation.signs 3 0x406560525061))).map Grid.toRows)
private def box36647_11_gram425_run8 : Option (Grid 11) := box36647_11_gram425_run8Rows.map Grid.ofRows
private theorem box36647_11_gram425_run8_eq : (box36647_11_gram425_run0.bind (run row36647Orientation.signs 3 0x406560525061)) = box36647_11_gram425_run8 := by decide +kernel

private theorem box36647_11_gram425_run : box36647_11_gram424_left.bind (run row36647Orientation.signs 11 0x40656052506160414051502186a5a265216585646152) = box36647_11_gram425_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x40656052506160414051502186a5a265216585646152 box36647_11_gram425_run0_eq (box36647_11_gram425_run8_eq)

private def box36647_11_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram425_run8 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram425_left : Option (Grid 11) := box36647_11_gram425_leftRows.map Grid.ofRows
private theorem box36647_11_gram425_left_eq : splitChild? row36647Orientation.signs box36647_11_gram425_run8 0 0 4 5 (12231384150709) false = box36647_11_gram425_left := by decide +kernel

private def box36647_11_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram425_run8 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram425_right : Option (Grid 11) := box36647_11_gram425_rightRows.map Grid.ofRows
private theorem box36647_11_gram425_right_eq : splitChild? row36647Orientation.signs box36647_11_gram425_run8 0 0 4 5 (12231384150709) true = box36647_11_gram425_right := by decide +kernel

private def box36647_11_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram425_left.bind (run row36647Orientation.signs 7 0x4210406182a5a465426560525041))).map Grid.toRows)
private def box36647_11_gram426_run0 : Option (Grid 11) := box36647_11_gram426_run0Rows.map Grid.ofRows
private theorem box36647_11_gram426_run0_eq : (box36647_11_gram425_left.bind (run row36647Orientation.signs 7 0x4210406182a5a465426560525041)) = box36647_11_gram426_run0 := by decide +kernel

private theorem box36647_11_gram426_run : box36647_11_gram425_left.bind (run row36647Orientation.signs 7 0x4210406182a5a465426560525041) = box36647_11_gram426_run0 :=
  box36647_11_gram426_run0_eq

private def box36647_11_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram426_run0 0 0 4 6 (-136994537865101) false).map Grid.toRows)
private def box36647_11_gram426_left : Option (Grid 11) := box36647_11_gram426_leftRows.map Grid.ofRows
private theorem box36647_11_gram426_left_eq : splitChild? row36647Orientation.signs box36647_11_gram426_run0 0 0 4 6 (-136994537865101) false = box36647_11_gram426_left := by decide +kernel

private def box36647_11_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram426_run0 0 0 4 6 (-136994537865101) true).map Grid.toRows)
private def box36647_11_gram426_right : Option (Grid 11) := box36647_11_gram426_rightRows.map Grid.ofRows
private theorem box36647_11_gram426_right_eq : splitChild? row36647Orientation.signs box36647_11_gram426_run0 0 0 4 6 (-136994537865101) true = box36647_11_gram426_right := by decide +kernel

private def box36647_11_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram426_left.bind (run row36647Orientation.signs 8 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a052874290413270a2108210421082a980a9a09886a4a084a9649864816472547083a0625062874286a1806140619041604182307495a465a16586a46194956491648164))).map Grid.toRows)
private def box36647_11_gram427_run0 : Option (Grid 11) := box36647_11_gram427_run0Rows.map Grid.ofRows
private theorem box36647_11_gram427_run0_eq : (box36647_11_gram426_left.bind (run row36647Orientation.signs 8 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a052874290413270a2108210421082a980a9a09886a4a084a9649864816472547083a0625062874286a1806140619041604182307495a465a16586a46194956491648164)) = box36647_11_gram427_run0 := by decide +kernel

private def box36647_11_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram427_run0.bind (run row36647Orientation.signs 8 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a052874290413270a2108210421082a980a9a09886a4a084a9649864816472547083a0625062874286a180614061904160418230))).map Grid.toRows)
private def box36647_11_gram427_run8 : Option (Grid 11) := box36647_11_gram427_run8Rows.map Grid.ofRows
private theorem box36647_11_gram427_run8_eq : (box36647_11_gram427_run0.bind (run row36647Orientation.signs 8 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a052874290413270a2108210421082a980a9a09886a4a084a9649864816472547083a0625062874286a180614061904160418230)) = box36647_11_gram427_run8 := by decide +kernel

private def box36647_11_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram427_run8.bind (run row36647Orientation.signs 8 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a052874290413270a2108210421082a980a9a09886a4a084a9649864816472547083a062))).map Grid.toRows)
private def box36647_11_gram427_run16 : Option (Grid 11) := box36647_11_gram427_run16Rows.map Grid.ofRows
private theorem box36647_11_gram427_run16_eq : (box36647_11_gram427_run8.bind (run row36647Orientation.signs 8 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a052874290413270a2108210421082a980a9a09886a4a084a9649864816472547083a062)) = box36647_11_gram427_run16 := by decide +kernel

private def box36647_11_gram427_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram427_run16.bind (run row36647Orientation.signs 8 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a052874290413270a2108210421082a980a9a098))).map Grid.toRows)
private def box36647_11_gram427_run24 : Option (Grid 11) := box36647_11_gram427_run24Rows.map Grid.ofRows
private theorem box36647_11_gram427_run24_eq : (box36647_11_gram427_run16.bind (run row36647Orientation.signs 8 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a052874290413270a2108210421082a980a9a098)) = box36647_11_gram427_run24 := by decide +kernel

private def box36647_11_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram427_run24.bind (run row36647Orientation.signs 8 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a0528742))).map Grid.toRows)
private def box36647_11_gram427_run32 : Option (Grid 11) := box36647_11_gram427_run32Rows.map Grid.ofRows
private theorem box36647_11_gram427_run32_eq : (box36647_11_gram427_run24.bind (run row36647Orientation.signs 8 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a0528742)) = box36647_11_gram427_run32 := by decide +kernel

private def box36647_11_gram427_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram427_run32.bind (run row36647Orientation.signs 8 0x652050a660a55062605260a1a098509790757083807387428290))).map Grid.toRows)
private def box36647_11_gram427_run40 : Option (Grid 11) := box36647_11_gram427_run40Rows.map Grid.ofRows
private theorem box36647_11_gram427_run40_eq : (box36647_11_gram427_run32.bind (run row36647Orientation.signs 8 0x652050a660a55062605260a1a098509790757083807387428290)) = box36647_11_gram427_run40 := by decide +kernel

private def box36647_11_gram427_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram427_run40.bind (run row36647Orientation.signs 5 0x652050a660a550626052))).map Grid.toRows)
private def box36647_11_gram427_run48 : Option (Grid 11) := box36647_11_gram427_run48Rows.map Grid.ofRows
private theorem box36647_11_gram427_run48_eq : (box36647_11_gram427_run40.bind (run row36647Orientation.signs 5 0x652050a660a550626052)) = box36647_11_gram427_run48 := by decide +kernel

private theorem box36647_11_gram427_run : box36647_11_gram426_left.bind (run row36647Orientation.signs 53 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a052874290413270a2108210421082a980a9a09886a4a084a9649864816472547083a0625062874286a1806140619041604182307495a465a16586a46194956491648164) = box36647_11_gram427_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a052874290413270a2108210421082a980a9a09886a4a084a9649864816472547083a0625062874286a1806140619041604182307495a465a16586a46194956491648164 box36647_11_gram427_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a052874290413270a2108210421082a980a9a09886a4a084a9649864816472547083a0625062874286a180614061904160418230 box36647_11_gram427_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a052874290413270a2108210421082a980a9a09886a4a084a9649864816472547083a062 box36647_11_gram427_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a052874290413270a2108210421082a980a9a098 box36647_11_gram427_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a0528742 box36647_11_gram427_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x652050a660a55062605260a1a098509790757083807387428290 box36647_11_gram427_run40_eq (box36647_11_gram427_run48_eq))))))

def box36647_11_gram427 : Tree 11 := .close 53 0x652050a660a55062605260a1a09850979075708380738742829082a980a9a098986492548273a052874290413270a2108210421082a980a9a09886a4a084a9649864816472547083a0625062874286a1806140619041604182307495a465a16586a46194956491648164
private theorem box36647_11_gram427_checked : box36647_11_gram427.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram426_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram427_run (by decide +kernel)

private def box36647_11_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram426_right.bind (run row36647Orientation.signs 8 0x8073879280929842829082a980a9a9649864926492548254725470545062a0529041604142107495426586a46194956485649164a061506140616041))).map Grid.toRows)
private def box36647_11_gram428_run0 : Option (Grid 11) := box36647_11_gram428_run0Rows.map Grid.ofRows
private theorem box36647_11_gram428_run0_eq : (box36647_11_gram426_right.bind (run row36647Orientation.signs 8 0x8073879280929842829082a980a9a9649864926492548254725470545062a0529041604142107495426586a46194956485649164a061506140616041)) = box36647_11_gram428_run0 := by decide +kernel

private def box36647_11_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram428_run0.bind (run row36647Orientation.signs 8 0x8073879280929842829082a980a9a9649864926492548254725470545062a0529041604142107495426586a4))).map Grid.toRows)
private def box36647_11_gram428_run8 : Option (Grid 11) := box36647_11_gram428_run8Rows.map Grid.ofRows
private theorem box36647_11_gram428_run8_eq : (box36647_11_gram428_run0.bind (run row36647Orientation.signs 8 0x8073879280929842829082a980a9a9649864926492548254725470545062a0529041604142107495426586a4)) = box36647_11_gram428_run8 := by decide +kernel

private def box36647_11_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram428_run8.bind (run row36647Orientation.signs 8 0x8073879280929842829082a980a9a964986492649254825472547054))).map Grid.toRows)
private def box36647_11_gram428_run16 : Option (Grid 11) := box36647_11_gram428_run16Rows.map Grid.ofRows
private theorem box36647_11_gram428_run16_eq : (box36647_11_gram428_run8.bind (run row36647Orientation.signs 8 0x8073879280929842829082a980a9a964986492649254825472547054)) = box36647_11_gram428_run16 := by decide +kernel

private def box36647_11_gram428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram428_run16.bind (run row36647Orientation.signs 6 0x8073879280929842829082a9))).map Grid.toRows)
private def box36647_11_gram428_run24 : Option (Grid 11) := box36647_11_gram428_run24Rows.map Grid.ofRows
private theorem box36647_11_gram428_run24_eq : (box36647_11_gram428_run16.bind (run row36647Orientation.signs 6 0x8073879280929842829082a9)) = box36647_11_gram428_run24 := by decide +kernel

private theorem box36647_11_gram428_run : box36647_11_gram426_right.bind (run row36647Orientation.signs 30 0x8073879280929842829082a980a9a9649864926492548254725470545062a0529041604142107495426586a46194956485649164a061506140616041) = box36647_11_gram428_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x8073879280929842829082a980a9a9649864926492548254725470545062a0529041604142107495426586a46194956485649164a061506140616041 box36647_11_gram428_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x8073879280929842829082a980a9a9649864926492548254725470545062a0529041604142107495426586a4 box36647_11_gram428_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x8073879280929842829082a980a9a964986492649254825472547054 box36647_11_gram428_run16_eq (box36647_11_gram428_run24_eq)))

def box36647_11_gram428 : Tree 11 := .close 30 0x8073879280929842829082a980a9a9649864926492548254725470545062a0529041604142107495426586a46194956485649164a061506140616041
private theorem box36647_11_gram428_checked : box36647_11_gram428.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram426_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram428_run (by decide +kernel)

def box36647_11_gram426 : Tree 11 := .split 7 0x4210406182a5a465426560525041 4 6 (-136994537865101) box36647_11_gram427 box36647_11_gram428
private theorem box36647_11_gram426_checked : box36647_11_gram426.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram425_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram426_run box36647_11_gram426_left_eq box36647_11_gram426_right_eq box36647_11_gram427_checked box36647_11_gram428_checked

private def box36647_11_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram425_right.bind (run row36647Orientation.signs 2 0x54624251))).map Grid.toRows)
private def box36647_11_gram429_run0 : Option (Grid 11) := box36647_11_gram429_run0Rows.map Grid.ofRows
private theorem box36647_11_gram429_run0_eq : (box36647_11_gram425_right.bind (run row36647Orientation.signs 2 0x54624251)) = box36647_11_gram429_run0 := by decide +kernel

private theorem box36647_11_gram429_run : box36647_11_gram425_right.bind (run row36647Orientation.signs 2 0x54624251) = box36647_11_gram429_run0 :=
  box36647_11_gram429_run0_eq

def box36647_11_gram429 : Tree 11 := .close 2 0x54624251
private theorem box36647_11_gram429_checked : box36647_11_gram429.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram425_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram429_run (by decide +kernel)

def box36647_11_gram425 : Tree 11 := .split 11 0x40656052506160414051502186a5a265216585646152 4 5 (12231384150709) box36647_11_gram426 box36647_11_gram429
private theorem box36647_11_gram425_checked : box36647_11_gram425.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram424_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram425_run box36647_11_gram425_left_eq box36647_11_gram425_right_eq box36647_11_gram426_checked box36647_11_gram429_checked

private def box36647_11_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram424_right.bind (run row36647Orientation.signs 7 0x6152426521654065819460525061))).map Grid.toRows)
private def box36647_11_gram430_run0 : Option (Grid 11) := box36647_11_gram430_run0Rows.map Grid.ofRows
private theorem box36647_11_gram430_run0_eq : (box36647_11_gram424_right.bind (run row36647Orientation.signs 7 0x6152426521654065819460525061)) = box36647_11_gram430_run0 := by decide +kernel

private theorem box36647_11_gram430_run : box36647_11_gram424_right.bind (run row36647Orientation.signs 7 0x6152426521654065819460525061) = box36647_11_gram430_run0 :=
  box36647_11_gram430_run0_eq

private def box36647_11_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram430_run0 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram430_left : Option (Grid 11) := box36647_11_gram430_leftRows.map Grid.ofRows
private theorem box36647_11_gram430_left_eq : splitChild? row36647Orientation.signs box36647_11_gram430_run0 0 0 4 5 (12231384150709) false = box36647_11_gram430_left := by decide +kernel

private def box36647_11_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram430_run0 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram430_right : Option (Grid 11) := box36647_11_gram430_rightRows.map Grid.ofRows
private theorem box36647_11_gram430_right_eq : splitChild? row36647Orientation.signs box36647_11_gram430_run0 0 0 4 5 (12231384150709) true = box36647_11_gram430_right := by decide +kernel

private def box36647_11_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram430_left.bind (run row36647Orientation.signs 8 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164645260529041604150414210a098a06586a4a084a964986440619041a46586a4619491646452a052504280615041421086a44061a46542656052405242515041))).map Grid.toRows)
private def box36647_11_gram431_run0 : Option (Grid 11) := box36647_11_gram431_run0Rows.map Grid.ofRows
private theorem box36647_11_gram431_run0_eq : (box36647_11_gram430_left.bind (run row36647Orientation.signs 8 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164645260529041604150414210a098a06586a4a084a964986440619041a46586a4619491646452a052504280615041421086a44061a46542656052405242515041)) = box36647_11_gram431_run0 := by decide +kernel

private def box36647_11_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram431_run0.bind (run row36647Orientation.signs 8 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164645260529041604150414210a098a06586a4a084a964986440619041a46586a4619491646452a0525042806150414210))).map Grid.toRows)
private def box36647_11_gram431_run8 : Option (Grid 11) := box36647_11_gram431_run8Rows.map Grid.ofRows
private theorem box36647_11_gram431_run8_eq : (box36647_11_gram431_run0.bind (run row36647Orientation.signs 8 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164645260529041604150414210a098a06586a4a084a964986440619041a46586a4619491646452a0525042806150414210)) = box36647_11_gram431_run8 := by decide +kernel

private def box36647_11_gram431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram431_run8.bind (run row36647Orientation.signs 8 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164645260529041604150414210a098a06586a4a084a964986440619041a46586a4))).map Grid.toRows)
private def box36647_11_gram431_run16 : Option (Grid 11) := box36647_11_gram431_run16Rows.map Grid.ofRows
private theorem box36647_11_gram431_run16_eq : (box36647_11_gram431_run8.bind (run row36647Orientation.signs 8 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164645260529041604150414210a098a06586a4a084a964986440619041a46586a4)) = box36647_11_gram431_run16 := by decide +kernel

private def box36647_11_gram431_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram431_run16.bind (run row36647Orientation.signs 8 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164645260529041604150414210a098a065))).map Grid.toRows)
private def box36647_11_gram431_run24 : Option (Grid 11) := box36647_11_gram431_run24Rows.map Grid.ofRows
private theorem box36647_11_gram431_run24_eq : (box36647_11_gram431_run16.bind (run row36647Orientation.signs 8 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164645260529041604150414210a098a065)) = box36647_11_gram431_run24 := by decide +kernel

private def box36647_11_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram431_run24.bind (run row36647Orientation.signs 8 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164))).map Grid.toRows)
private def box36647_11_gram431_run32 : Option (Grid 11) := box36647_11_gram431_run32Rows.map Grid.ofRows
private theorem box36647_11_gram431_run32_eq : (box36647_11_gram431_run24.bind (run row36647Orientation.signs 8 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164)) = box36647_11_gram431_run32 := by decide +kernel

private def box36647_11_gram431_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram431_run32.bind (run row36647Orientation.signs 8 0xa0655064605265a0a09850a690866052504286a19041))).map Grid.toRows)
private def box36647_11_gram431_run40 : Option (Grid 11) := box36647_11_gram431_run40Rows.map Grid.ofRows
private theorem box36647_11_gram431_run40_eq : (box36647_11_gram431_run32.bind (run row36647Orientation.signs 8 0xa0655064605265a0a09850a690866052504286a19041)) = box36647_11_gram431_run40 := by decide +kernel

private def box36647_11_gram431_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram431_run40.bind (run row36647Orientation.signs 3 0xa06550646052))).map Grid.toRows)
private def box36647_11_gram431_run48 : Option (Grid 11) := box36647_11_gram431_run48Rows.map Grid.ofRows
private theorem box36647_11_gram431_run48_eq : (box36647_11_gram431_run40.bind (run row36647Orientation.signs 3 0xa06550646052)) = box36647_11_gram431_run48 := by decide +kernel

private theorem box36647_11_gram431_run : box36647_11_gram430_left.bind (run row36647Orientation.signs 51 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164645260529041604150414210a098a06586a4a084a964986440619041a46586a4619491646452a052504280615041421086a44061a46542656052405242515041) = box36647_11_gram431_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164645260529041604150414210a098a06586a4a084a964986440619041a46586a4619491646452a052504280615041421086a44061a46542656052405242515041 box36647_11_gram431_run0_eq (run_from_eq row36647Orientation.signs 8 35 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164645260529041604150414210a098a06586a4a084a964986440619041a46586a4619491646452a0525042806150414210 box36647_11_gram431_run8_eq (run_from_eq row36647Orientation.signs 8 27 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164645260529041604150414210a098a06586a4a084a964986440619041a46586a4 box36647_11_gram431_run16_eq (run_from_eq row36647Orientation.signs 8 19 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164645260529041604150414210a098a065 box36647_11_gram431_run24_eq (run_from_eq row36647Orientation.signs 8 11 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164 box36647_11_gram431_run32_eq (run_from_eq row36647Orientation.signs 8 3 0xa0655064605265a0a09850a690866052504286a19041 box36647_11_gram431_run40_eq (box36647_11_gram431_run48_eq))))))

def box36647_11_gram431 : Tree 11 := .close 51 0xa0655064605265a0a09850a690866052504286a19041816080a9a09850a6a964986491648164645260529041604150414210a098a06586a4a084a964986440619041a46586a4619491646452a052504280615041421086a44061a46542656052405242515041
private theorem box36647_11_gram431_checked : box36647_11_gram431.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram430_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram431_run (by decide +kernel)

private def box36647_11_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram430_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_11_gram432_run0 : Option (Grid 11) := box36647_11_gram432_run0Rows.map Grid.ofRows
private theorem box36647_11_gram432_run0_eq : (box36647_11_gram430_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_11_gram432_run0 := by decide +kernel

private theorem box36647_11_gram432_run : box36647_11_gram430_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_11_gram432_run0 :=
  box36647_11_gram432_run0_eq

def box36647_11_gram432 : Tree 11 := .close 2 0x65424251
private theorem box36647_11_gram432_checked : box36647_11_gram432.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram430_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram432_run (by decide +kernel)

def box36647_11_gram430 : Tree 11 := .split 7 0x6152426521654065819460525061 4 5 (12231384150709) box36647_11_gram431 box36647_11_gram432
private theorem box36647_11_gram430_checked : box36647_11_gram430.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram424_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram430_run box36647_11_gram430_left_eq box36647_11_gram430_right_eq box36647_11_gram431_checked box36647_11_gram432_checked

def box36647_11_gram424 : Tree 11 := .split 12 0x986481949164615221a661949154615221a6619495649154 5 6 (124518222493661) box36647_11_gram425 box36647_11_gram430
private theorem box36647_11_gram424_checked : box36647_11_gram424.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram423_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram424_run box36647_11_gram424_left_eq box36647_11_gram424_right_eq box36647_11_gram425_checked box36647_11_gram430_checked

private def box36647_11_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram423_right.bind (run row36647Orientation.signs 8 0x6542425121a661949154615221a64265619495649154))).map Grid.toRows)
private def box36647_11_gram433_run0 : Option (Grid 11) := box36647_11_gram433_run0Rows.map Grid.ofRows
private theorem box36647_11_gram433_run0_eq : (box36647_11_gram423_right.bind (run row36647Orientation.signs 8 0x6542425121a661949154615221a64265619495649154)) = box36647_11_gram433_run0 := by decide +kernel

private def box36647_11_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram433_run0.bind (run row36647Orientation.signs 3 0x6542425121a6))).map Grid.toRows)
private def box36647_11_gram433_run8 : Option (Grid 11) := box36647_11_gram433_run8Rows.map Grid.ofRows
private theorem box36647_11_gram433_run8_eq : (box36647_11_gram433_run0.bind (run row36647Orientation.signs 3 0x6542425121a6)) = box36647_11_gram433_run8 := by decide +kernel

private theorem box36647_11_gram433_run : box36647_11_gram423_right.bind (run row36647Orientation.signs 11 0x6542425121a661949154615221a64265619495649154) = box36647_11_gram433_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x6542425121a661949154615221a64265619495649154 box36647_11_gram433_run0_eq (box36647_11_gram433_run8_eq)

def box36647_11_gram433 : Tree 11 := .close 11 0x6542425121a661949154615221a64265619495649154
private theorem box36647_11_gram433_checked : box36647_11_gram433.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram423_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram433_run (by decide +kernel)

def box36647_11_gram423 : Tree 11 := .split 2 0x615242a6 4 5 (24707699522148) box36647_11_gram424 box36647_11_gram433
private theorem box36647_11_gram423_checked : box36647_11_gram423.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram422_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram423_run box36647_11_gram423_left_eq box36647_11_gram423_right_eq box36647_11_gram424_checked box36647_11_gram433_checked

private def box36647_11_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram422_right.bind (run row36647Orientation.signs 6 0x615221a661949154615242a6))).map Grid.toRows)
private def box36647_11_gram434_run0 : Option (Grid 11) := box36647_11_gram434_run0Rows.map Grid.ofRows
private theorem box36647_11_gram434_run0_eq : (box36647_11_gram422_right.bind (run row36647Orientation.signs 6 0x615221a661949154615242a6)) = box36647_11_gram434_run0 := by decide +kernel

private theorem box36647_11_gram434_run : box36647_11_gram422_right.bind (run row36647Orientation.signs 6 0x615221a661949154615242a6) = box36647_11_gram434_run0 :=
  box36647_11_gram434_run0_eq

private def box36647_11_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram434_run0 0 0 4 5 (24707699522148) false).map Grid.toRows)
private def box36647_11_gram434_left : Option (Grid 11) := box36647_11_gram434_leftRows.map Grid.ofRows
private theorem box36647_11_gram434_left_eq : splitChild? row36647Orientation.signs box36647_11_gram434_run0 0 0 4 5 (24707699522148) false = box36647_11_gram434_left := by decide +kernel

private def box36647_11_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram434_run0 0 0 4 5 (24707699522148) true).map Grid.toRows)
private def box36647_11_gram434_right : Option (Grid 11) := box36647_11_gram434_rightRows.map Grid.ofRows
private theorem box36647_11_gram434_right_eq : splitChild? row36647Orientation.signs box36647_11_gram434_run0 0 0 4 5 (24707699522148) true = box36647_11_gram434_right := by decide +kernel

private def box36647_11_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram434_left.bind (run row36647Orientation.signs 8 0x6152216586a4819461949164615221a6a46561949154))).map Grid.toRows)
private def box36647_11_gram435_run0 : Option (Grid 11) := box36647_11_gram435_run0Rows.map Grid.ofRows
private theorem box36647_11_gram435_run0_eq : (box36647_11_gram434_left.bind (run row36647Orientation.signs 8 0x6152216586a4819461949164615221a6a46561949154)) = box36647_11_gram435_run0 := by decide +kernel

private def box36647_11_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram435_run0.bind (run row36647Orientation.signs 3 0x6152216586a4))).map Grid.toRows)
private def box36647_11_gram435_run8 : Option (Grid 11) := box36647_11_gram435_run8Rows.map Grid.ofRows
private theorem box36647_11_gram435_run8_eq : (box36647_11_gram435_run0.bind (run row36647Orientation.signs 3 0x6152216586a4)) = box36647_11_gram435_run8 := by decide +kernel

private theorem box36647_11_gram435_run : box36647_11_gram434_left.bind (run row36647Orientation.signs 11 0x6152216586a4819461949164615221a6a46561949154) = box36647_11_gram435_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x6152216586a4819461949164615221a6a46561949154 box36647_11_gram435_run0_eq (box36647_11_gram435_run8_eq)

private def box36647_11_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram435_run8 0 0 5 6 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram435_left : Option (Grid 11) := box36647_11_gram435_leftRows.map Grid.ofRows
private theorem box36647_11_gram435_left_eq : splitChild? row36647Orientation.signs box36647_11_gram435_run8 0 0 5 6 (124518222493661) false = box36647_11_gram435_left := by decide +kernel

private def box36647_11_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram435_run8 0 0 5 6 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram435_right : Option (Grid 11) := box36647_11_gram435_rightRows.map Grid.ofRows
private theorem box36647_11_gram435_right_eq : splitChild? row36647Orientation.signs box36647_11_gram435_run8 0 0 5 6 (124518222493661) true = box36647_11_gram435_right := by decide +kernel

private def box36647_11_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram435_left.bind (run row36647Orientation.signs 8 0x5462421040655062605250616041406560525061502121656152))).map Grid.toRows)
private def box36647_11_gram436_run0 : Option (Grid 11) := box36647_11_gram436_run0Rows.map Grid.ofRows
private theorem box36647_11_gram436_run0_eq : (box36647_11_gram435_left.bind (run row36647Orientation.signs 8 0x5462421040655062605250616041406560525061502121656152)) = box36647_11_gram436_run0 := by decide +kernel

private def box36647_11_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram436_run0.bind (run row36647Orientation.signs 5 0x54624210406550626052))).map Grid.toRows)
private def box36647_11_gram436_run8 : Option (Grid 11) := box36647_11_gram436_run8Rows.map Grid.ofRows
private theorem box36647_11_gram436_run8_eq : (box36647_11_gram436_run0.bind (run row36647Orientation.signs 5 0x54624210406550626052)) = box36647_11_gram436_run8 := by decide +kernel

private theorem box36647_11_gram436_run : box36647_11_gram435_left.bind (run row36647Orientation.signs 13 0x5462421040655062605250616041406560525061502121656152) = box36647_11_gram436_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x5462421040655062605250616041406560525061502121656152 box36647_11_gram436_run0_eq (box36647_11_gram436_run8_eq)

def box36647_11_gram436 : Tree 11 := .close 13 0x5462421040655062605250616041406560525061502121656152
private theorem box36647_11_gram436_checked : box36647_11_gram436.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram435_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram436_run (by decide +kernel)

private def box36647_11_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram435_right.bind (run row36647Orientation.signs 8 0x40a88096a06598649054a0625062605286a15061406160414065956481645062615260525061))).map Grid.toRows)
private def box36647_11_gram437_run0 : Option (Grid 11) := box36647_11_gram437_run0Rows.map Grid.ofRows
private theorem box36647_11_gram437_run0_eq : (box36647_11_gram435_right.bind (run row36647Orientation.signs 8 0x40a88096a06598649054a0625062605286a15061406160414065956481645062615260525061)) = box36647_11_gram437_run0 := by decide +kernel

private def box36647_11_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram437_run0.bind (run row36647Orientation.signs 8 0x40a88096a06598649054a0625062605286a150614061))).map Grid.toRows)
private def box36647_11_gram437_run8 : Option (Grid 11) := box36647_11_gram437_run8Rows.map Grid.ofRows
private theorem box36647_11_gram437_run8_eq : (box36647_11_gram437_run0.bind (run row36647Orientation.signs 8 0x40a88096a06598649054a0625062605286a150614061)) = box36647_11_gram437_run8 := by decide +kernel

private def box36647_11_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram437_run8.bind (run row36647Orientation.signs 3 0x40a88096a065))).map Grid.toRows)
private def box36647_11_gram437_run16 : Option (Grid 11) := box36647_11_gram437_run16Rows.map Grid.ofRows
private theorem box36647_11_gram437_run16_eq : (box36647_11_gram437_run8.bind (run row36647Orientation.signs 3 0x40a88096a065)) = box36647_11_gram437_run16 := by decide +kernel

private theorem box36647_11_gram437_run : box36647_11_gram435_right.bind (run row36647Orientation.signs 19 0x40a88096a06598649054a0625062605286a15061406160414065956481645062615260525061) = box36647_11_gram437_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x40a88096a06598649054a0625062605286a15061406160414065956481645062615260525061 box36647_11_gram437_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x40a88096a06598649054a0625062605286a150614061 box36647_11_gram437_run8_eq (box36647_11_gram437_run16_eq))

def box36647_11_gram437 : Tree 11 := .close 19 0x40a88096a06598649054a0625062605286a15061406160414065956481645062615260525061
private theorem box36647_11_gram437_checked : box36647_11_gram437.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram435_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram437_run (by decide +kernel)

def box36647_11_gram435 : Tree 11 := .split 11 0x6152216586a4819461949164615221a6a46561949154 5 6 (124518222493661) box36647_11_gram436 box36647_11_gram437
private theorem box36647_11_gram435_checked : box36647_11_gram435.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram434_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram435_run box36647_11_gram435_left_eq box36647_11_gram435_right_eq box36647_11_gram436_checked box36647_11_gram437_checked

private def box36647_11_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram434_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_11_gram438_run0 : Option (Grid 11) := box36647_11_gram438_run0Rows.map Grid.ofRows
private theorem box36647_11_gram438_run0_eq : (box36647_11_gram434_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_11_gram438_run0 := by decide +kernel

private theorem box36647_11_gram438_run : box36647_11_gram434_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_11_gram438_run0 :=
  box36647_11_gram438_run0_eq

def box36647_11_gram438 : Tree 11 := .close 2 0x65424251
private theorem box36647_11_gram438_checked : box36647_11_gram438.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram434_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram438_run (by decide +kernel)

def box36647_11_gram434 : Tree 11 := .split 6 0x615221a661949154615242a6 4 5 (24707699522148) box36647_11_gram435 box36647_11_gram438
private theorem box36647_11_gram434_checked : box36647_11_gram434.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram422_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram434_run box36647_11_gram434_left_eq box36647_11_gram434_right_eq box36647_11_gram435_checked box36647_11_gram438_checked

def box36647_11_gram422 : Tree 11 := .split 2 0x21a5a265 4 6 (-124518222493662) box36647_11_gram423 box36647_11_gram434
private theorem box36647_11_gram422_checked : box36647_11_gram422.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram421_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram422_run box36647_11_gram422_left_eq box36647_11_gram422_right_eq box36647_11_gram423_checked box36647_11_gram434_checked

private def box36647_11_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram421_right.bind (run row36647Orientation.signs 4 0x5062605250626052))).map Grid.toRows)
private def box36647_11_gram439_run0 : Option (Grid 11) := box36647_11_gram439_run0Rows.map Grid.ofRows
private theorem box36647_11_gram439_run0_eq : (box36647_11_gram421_right.bind (run row36647Orientation.signs 4 0x5062605250626052)) = box36647_11_gram439_run0 := by decide +kernel

private theorem box36647_11_gram439_run : box36647_11_gram421_right.bind (run row36647Orientation.signs 4 0x5062605250626052) = box36647_11_gram439_run0 :=
  box36647_11_gram439_run0_eq

private def box36647_11_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram439_run0 0 0 4 6 (-124518222493662) false).map Grid.toRows)
private def box36647_11_gram439_left : Option (Grid 11) := box36647_11_gram439_leftRows.map Grid.ofRows
private theorem box36647_11_gram439_left_eq : splitChild? row36647Orientation.signs box36647_11_gram439_run0 0 0 4 6 (-124518222493662) false = box36647_11_gram439_left := by decide +kernel

private def box36647_11_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram439_run0 0 0 4 6 (-124518222493662) true).map Grid.toRows)
private def box36647_11_gram439_right : Option (Grid 11) := box36647_11_gram439_rightRows.map Grid.ofRows
private theorem box36647_11_gram439_right_eq : splitChild? row36647Orientation.signs box36647_11_gram439_run0 0 0 4 6 (-124518222493662) true = box36647_11_gram439_right := by decide +kernel

private theorem box36647_11_gram440_run : box36647_11_gram439_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram439_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram439_left

private def box36647_11_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram439_left 0 0 5 6 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram440_left : Option (Grid 11) := box36647_11_gram440_leftRows.map Grid.ofRows
private theorem box36647_11_gram440_left_eq : splitChild? row36647Orientation.signs box36647_11_gram439_left 0 0 5 6 (174423483979417) false = box36647_11_gram440_left := by decide +kernel

private def box36647_11_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram439_left 0 0 5 6 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram440_right : Option (Grid 11) := box36647_11_gram440_rightRows.map Grid.ofRows
private theorem box36647_11_gram440_right_eq : splitChild? row36647Orientation.signs box36647_11_gram439_left 0 0 5 6 (174423483979417) true = box36647_11_gram440_right := by decide +kernel

private def box36647_11_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram440_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265))).map Grid.toRows)
private def box36647_11_gram441_run0 : Option (Grid 11) := box36647_11_gram441_run0Rows.map Grid.ofRows
private theorem box36647_11_gram441_run0_eq : (box36647_11_gram440_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265)) = box36647_11_gram441_run0 := by decide +kernel

private theorem box36647_11_gram441_run : box36647_11_gram440_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265) = box36647_11_gram441_run0 :=
  box36647_11_gram441_run0_eq

private def box36647_11_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram441_run0 0 0 4 5 (24707699522148) false).map Grid.toRows)
private def box36647_11_gram441_left : Option (Grid 11) := box36647_11_gram441_leftRows.map Grid.ofRows
private theorem box36647_11_gram441_left_eq : splitChild? row36647Orientation.signs box36647_11_gram441_run0 0 0 4 5 (24707699522148) false = box36647_11_gram441_left := by decide +kernel

private def box36647_11_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram441_run0 0 0 4 5 (24707699522148) true).map Grid.toRows)
private def box36647_11_gram441_right : Option (Grid 11) := box36647_11_gram441_rightRows.map Grid.ofRows
private theorem box36647_11_gram441_right_eq : splitChild? row36647Orientation.signs box36647_11_gram441_run0 0 0 4 5 (24707699522148) true = box36647_11_gram441_right := by decide +kernel

private def box36647_11_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram441_left.bind (run row36647Orientation.signs 1 0x4265))).map Grid.toRows)
private def box36647_11_gram442_run0 : Option (Grid 11) := box36647_11_gram442_run0Rows.map Grid.ofRows
private theorem box36647_11_gram442_run0_eq : (box36647_11_gram441_left.bind (run row36647Orientation.signs 1 0x4265)) = box36647_11_gram442_run0 := by decide +kernel

private theorem box36647_11_gram442_run : box36647_11_gram441_left.bind (run row36647Orientation.signs 1 0x4265) = box36647_11_gram442_run0 :=
  box36647_11_gram442_run0_eq

private def box36647_11_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram442_run0 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram442_left : Option (Grid 11) := box36647_11_gram442_leftRows.map Grid.ofRows
private theorem box36647_11_gram442_left_eq : splitChild? row36647Orientation.signs box36647_11_gram442_run0 0 0 4 5 (12231384150709) false = box36647_11_gram442_left := by decide +kernel

private def box36647_11_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram442_run0 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram442_right : Option (Grid 11) := box36647_11_gram442_rightRows.map Grid.ofRows
private theorem box36647_11_gram442_right_eq : splitChild? row36647Orientation.signs box36647_11_gram442_run0 0 0 4 5 (12231384150709) true = box36647_11_gram442_right := by decide +kernel

private def box36647_11_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram442_left.bind (run row36647Orientation.signs 8 0xa4656452421040515042421082a686a4405250424210a465426591542154506260524052425140515041))).map Grid.toRows)
private def box36647_11_gram443_run0 : Option (Grid 11) := box36647_11_gram443_run0Rows.map Grid.ofRows
private theorem box36647_11_gram443_run0_eq : (box36647_11_gram442_left.bind (run row36647Orientation.signs 8 0xa4656452421040515042421082a686a4405250424210a465426591542154506260524052425140515041)) = box36647_11_gram443_run0 := by decide +kernel

private def box36647_11_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram443_run0.bind (run row36647Orientation.signs 8 0xa4656452421040515042421082a686a4405250424210a4654265))).map Grid.toRows)
private def box36647_11_gram443_run8 : Option (Grid 11) := box36647_11_gram443_run8Rows.map Grid.ofRows
private theorem box36647_11_gram443_run8_eq : (box36647_11_gram443_run0.bind (run row36647Orientation.signs 8 0xa4656452421040515042421082a686a4405250424210a4654265)) = box36647_11_gram443_run8 := by decide +kernel

private def box36647_11_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram443_run8.bind (run row36647Orientation.signs 5 0xa4656452421040515042))).map Grid.toRows)
private def box36647_11_gram443_run16 : Option (Grid 11) := box36647_11_gram443_run16Rows.map Grid.ofRows
private theorem box36647_11_gram443_run16_eq : (box36647_11_gram443_run8.bind (run row36647Orientation.signs 5 0xa4656452421040515042)) = box36647_11_gram443_run16 := by decide +kernel

private theorem box36647_11_gram443_run : box36647_11_gram442_left.bind (run row36647Orientation.signs 21 0xa4656452421040515042421082a686a4405250424210a465426591542154506260524052425140515041) = box36647_11_gram443_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0xa4656452421040515042421082a686a4405250424210a465426591542154506260524052425140515041 box36647_11_gram443_run0_eq (run_from_eq row36647Orientation.signs 8 5 0xa4656452421040515042421082a686a4405250424210a4654265 box36647_11_gram443_run8_eq (box36647_11_gram443_run16_eq))

private def box36647_11_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram443_run16 0 0 5 6 (161947168607978) false).map Grid.toRows)
private def box36647_11_gram443_left : Option (Grid 11) := box36647_11_gram443_leftRows.map Grid.ofRows
private theorem box36647_11_gram443_left_eq : splitChild? row36647Orientation.signs box36647_11_gram443_run16 0 0 5 6 (161947168607978) false = box36647_11_gram443_left := by decide +kernel

private def box36647_11_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram443_run16 0 0 5 6 (161947168607978) true).map Grid.toRows)
private def box36647_11_gram443_right : Option (Grid 11) := box36647_11_gram443_rightRows.map Grid.ofRows
private theorem box36647_11_gram443_right_eq : splitChild? row36647Orientation.signs box36647_11_gram443_run16 0 0 5 6 (161947168607978) true = box36647_11_gram443_right := by decide +kernel

private def box36647_11_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram443_left.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a96498649164905464526152a05260525042406142108096a46542652165406586a4619498649564645261529041))).map Grid.toRows)
private def box36647_11_gram444_run0 : Option (Grid 11) := box36647_11_gram444_run0Rows.map Grid.ofRows
private theorem box36647_11_gram444_run0_eq : (box36647_11_gram443_left.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a96498649164905464526152a05260525042406142108096a46542652165406586a4619498649564645261529041)) = box36647_11_gram444_run0 := by decide +kernel

private def box36647_11_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram444_run0.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a96498649164905464526152a05260525042406142108096a46542652165))).map Grid.toRows)
private def box36647_11_gram444_run8 : Option (Grid 11) := box36647_11_gram444_run8Rows.map Grid.ofRows
private theorem box36647_11_gram444_run8_eq : (box36647_11_gram444_run0.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a96498649164905464526152a05260525042406142108096a46542652165)) = box36647_11_gram444_run8 := by decide +kernel

private def box36647_11_gram444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram444_run8.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a96498649164905464526152a052))).map Grid.toRows)
private def box36647_11_gram444_run16 : Option (Grid 11) := box36647_11_gram444_run16Rows.map Grid.ofRows
private theorem box36647_11_gram444_run16_eq : (box36647_11_gram444_run8.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a96498649164905464526152a052)) = box36647_11_gram444_run16 := by decide +kernel

private def box36647_11_gram444_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram444_run16.bind (run row36647Orientation.signs 6 0x941090a840a88096a06586a4))).map Grid.toRows)
private def box36647_11_gram444_run24 : Option (Grid 11) := box36647_11_gram444_run24Rows.map Grid.ofRows
private theorem box36647_11_gram444_run24_eq : (box36647_11_gram444_run16.bind (run row36647Orientation.signs 6 0x941090a840a88096a06586a4)) = box36647_11_gram444_run24 := by decide +kernel

private theorem box36647_11_gram444_run : box36647_11_gram443_left.bind (run row36647Orientation.signs 30 0x941090a840a88096a06586a4a084a96498649164905464526152a05260525042406142108096a46542652165406586a4619498649564645261529041) = box36647_11_gram444_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x941090a840a88096a06586a4a084a96498649164905464526152a05260525042406142108096a46542652165406586a4619498649564645261529041 box36647_11_gram444_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x941090a840a88096a06586a4a084a96498649164905464526152a05260525042406142108096a46542652165 box36647_11_gram444_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x941090a840a88096a06586a4a084a96498649164905464526152a052 box36647_11_gram444_run16_eq (box36647_11_gram444_run24_eq)))

def box36647_11_gram444 : Tree 11 := .close 30 0x941090a840a88096a06586a4a084a96498649164905464526152a05260525042406142108096a46542652165406586a4619498649564645261529041
private theorem box36647_11_gram444_checked : box36647_11_gram444.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram443_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram444_run (by decide +kernel)

private def box36647_11_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram443_right.bind (run row36647Orientation.signs 8 0x40858065608450848564865480545462645285426542504286a1854181608140421040a88096a06586a482a46194a084986491549054605464526152a052605240525042421082a98096a465a2654265406586a4a964986495646452605250429041))).map Grid.toRows)
private def box36647_11_gram445_run0 : Option (Grid 11) := box36647_11_gram445_run0Rows.map Grid.ofRows
private theorem box36647_11_gram445_run0_eq : (box36647_11_gram443_right.bind (run row36647Orientation.signs 8 0x40858065608450848564865480545462645285426542504286a1854181608140421040a88096a06586a482a46194a084986491549054605464526152a052605240525042421082a98096a465a2654265406586a4a964986495646452605250429041)) = box36647_11_gram445_run0 := by decide +kernel

private def box36647_11_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram445_run0.bind (run row36647Orientation.signs 8 0x40858065608450848564865480545462645285426542504286a1854181608140421040a88096a06586a482a46194a084986491549054605464526152a052605240525042421082a98096a465a26542654065))).map Grid.toRows)
private def box36647_11_gram445_run8 : Option (Grid 11) := box36647_11_gram445_run8Rows.map Grid.ofRows
private theorem box36647_11_gram445_run8_eq : (box36647_11_gram445_run0.bind (run row36647Orientation.signs 8 0x40858065608450848564865480545462645285426542504286a1854181608140421040a88096a06586a482a46194a084986491549054605464526152a052605240525042421082a98096a465a26542654065)) = box36647_11_gram445_run8 := by decide +kernel

private def box36647_11_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram445_run8.bind (run row36647Orientation.signs 8 0x40858065608450848564865480545462645285426542504286a1854181608140421040a88096a06586a482a46194a084986491549054605464526152a05260524052))).map Grid.toRows)
private def box36647_11_gram445_run16 : Option (Grid 11) := box36647_11_gram445_run16Rows.map Grid.ofRows
private theorem box36647_11_gram445_run16_eq : (box36647_11_gram445_run8.bind (run row36647Orientation.signs 8 0x40858065608450848564865480545462645285426542504286a1854181608140421040a88096a06586a482a46194a084986491549054605464526152a05260524052)) = box36647_11_gram445_run16 := by decide +kernel

private def box36647_11_gram445_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram445_run16.bind (run row36647Orientation.signs 8 0x40858065608450848564865480545462645285426542504286a1854181608140421040a88096a06586a482a46194a0849864))).map Grid.toRows)
private def box36647_11_gram445_run24 : Option (Grid 11) := box36647_11_gram445_run24Rows.map Grid.ofRows
private theorem box36647_11_gram445_run24_eq : (box36647_11_gram445_run16.bind (run row36647Orientation.signs 8 0x40858065608450848564865480545462645285426542504286a1854181608140421040a88096a06586a482a46194a0849864)) = box36647_11_gram445_run24 := by decide +kernel

private def box36647_11_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram445_run24.bind (run row36647Orientation.signs 8 0x40858065608450848564865480545462645285426542504286a18541816081404210))).map Grid.toRows)
private def box36647_11_gram445_run32 : Option (Grid 11) := box36647_11_gram445_run32Rows.map Grid.ofRows
private theorem box36647_11_gram445_run32_eq : (box36647_11_gram445_run24.bind (run row36647Orientation.signs 8 0x40858065608450848564865480545462645285426542504286a18541816081404210)) = box36647_11_gram445_run32 := by decide +kernel

private def box36647_11_gram445_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram445_run32.bind (run row36647Orientation.signs 8 0x408580656084508485648654805454626452))).map Grid.toRows)
private def box36647_11_gram445_run40 : Option (Grid 11) := box36647_11_gram445_run40Rows.map Grid.ofRows
private theorem box36647_11_gram445_run40_eq : (box36647_11_gram445_run32.bind (run row36647Orientation.signs 8 0x408580656084508485648654805454626452)) = box36647_11_gram445_run40 := by decide +kernel

private def box36647_11_gram445_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram445_run40.bind (run row36647Orientation.signs 1 0x4085))).map Grid.toRows)
private def box36647_11_gram445_run48 : Option (Grid 11) := box36647_11_gram445_run48Rows.map Grid.ofRows
private theorem box36647_11_gram445_run48_eq : (box36647_11_gram445_run40.bind (run row36647Orientation.signs 1 0x4085)) = box36647_11_gram445_run48 := by decide +kernel

private theorem box36647_11_gram445_run : box36647_11_gram443_right.bind (run row36647Orientation.signs 49 0x40858065608450848564865480545462645285426542504286a1854181608140421040a88096a06586a482a46194a084986491549054605464526152a052605240525042421082a98096a465a2654265406586a4a964986495646452605250429041) = box36647_11_gram445_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x40858065608450848564865480545462645285426542504286a1854181608140421040a88096a06586a482a46194a084986491549054605464526152a052605240525042421082a98096a465a2654265406586a4a964986495646452605250429041 box36647_11_gram445_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x40858065608450848564865480545462645285426542504286a1854181608140421040a88096a06586a482a46194a084986491549054605464526152a052605240525042421082a98096a465a26542654065 box36647_11_gram445_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x40858065608450848564865480545462645285426542504286a1854181608140421040a88096a06586a482a46194a084986491549054605464526152a05260524052 box36647_11_gram445_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x40858065608450848564865480545462645285426542504286a1854181608140421040a88096a06586a482a46194a0849864 box36647_11_gram445_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x40858065608450848564865480545462645285426542504286a18541816081404210 box36647_11_gram445_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x408580656084508485648654805454626452 box36647_11_gram445_run40_eq (box36647_11_gram445_run48_eq))))))

def box36647_11_gram445 : Tree 11 := .close 49 0x40858065608450848564865480545462645285426542504286a1854181608140421040a88096a06586a482a46194a084986491549054605464526152a052605240525042421082a98096a465a2654265406586a4a964986495646452605250429041
private theorem box36647_11_gram445_checked : box36647_11_gram445.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram443_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram445_run (by decide +kernel)

def box36647_11_gram443 : Tree 11 := .split 21 0xa4656452421040515042421082a686a4405250424210a465426591542154506260524052425140515041 5 6 (161947168607978) box36647_11_gram444 box36647_11_gram445
private theorem box36647_11_gram443_checked : box36647_11_gram443.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram442_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram443_run box36647_11_gram443_left_eq box36647_11_gram443_right_eq box36647_11_gram444_checked box36647_11_gram445_checked

private def box36647_11_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram442_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_11_gram446_run0 : Option (Grid 11) := box36647_11_gram446_run0Rows.map Grid.ofRows
private theorem box36647_11_gram446_run0_eq : (box36647_11_gram442_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_11_gram446_run0 := by decide +kernel

private theorem box36647_11_gram446_run : box36647_11_gram442_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_11_gram446_run0 :=
  box36647_11_gram446_run0_eq

def box36647_11_gram446 : Tree 11 := .close 2 0x65424251
private theorem box36647_11_gram446_checked : box36647_11_gram446.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram442_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram446_run (by decide +kernel)

def box36647_11_gram442 : Tree 11 := .split 1 0x4265 4 5 (12231384150709) box36647_11_gram443 box36647_11_gram446
private theorem box36647_11_gram442_checked : box36647_11_gram442.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram441_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram442_run box36647_11_gram442_left_eq box36647_11_gram442_right_eq box36647_11_gram443_checked box36647_11_gram446_checked

private def box36647_11_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram441_right.bind (run row36647Orientation.signs 8 0x6254546264526542425121a642656194915442a6a4659564))).map Grid.toRows)
private def box36647_11_gram447_run0 : Option (Grid 11) := box36647_11_gram447_run0Rows.map Grid.ofRows
private theorem box36647_11_gram447_run0_eq : (box36647_11_gram441_right.bind (run row36647Orientation.signs 8 0x6254546264526542425121a642656194915442a6a4659564)) = box36647_11_gram447_run0 := by decide +kernel

private def box36647_11_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram447_run0.bind (run row36647Orientation.signs 4 0x6254546264526542))).map Grid.toRows)
private def box36647_11_gram447_run8 : Option (Grid 11) := box36647_11_gram447_run8Rows.map Grid.ofRows
private theorem box36647_11_gram447_run8_eq : (box36647_11_gram447_run0.bind (run row36647Orientation.signs 4 0x6254546264526542)) = box36647_11_gram447_run8 := by decide +kernel

private theorem box36647_11_gram447_run : box36647_11_gram441_right.bind (run row36647Orientation.signs 12 0x6254546264526542425121a642656194915442a6a4659564) = box36647_11_gram447_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x6254546264526542425121a642656194915442a6a4659564 box36647_11_gram447_run0_eq (box36647_11_gram447_run8_eq)

def box36647_11_gram447 : Tree 11 := .close 12 0x6254546264526542425121a642656194915442a6a4659564
private theorem box36647_11_gram447_checked : box36647_11_gram447.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram441_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram447_run (by decide +kernel)

def box36647_11_gram441 : Tree 11 := .split 4 0x615242a621a5a265 4 5 (24707699522148) box36647_11_gram442 box36647_11_gram447
private theorem box36647_11_gram441_checked : box36647_11_gram441.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram440_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram441_run box36647_11_gram441_left_eq box36647_11_gram441_right_eq box36647_11_gram442_checked box36647_11_gram447_checked

private def box36647_11_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram440_right.bind (run row36647Orientation.signs 5 0x429676a5a75221a5a265))).map Grid.toRows)
private def box36647_11_gram448_run0 : Option (Grid 11) := box36647_11_gram448_run0Rows.map Grid.ofRows
private theorem box36647_11_gram448_run0_eq : (box36647_11_gram440_right.bind (run row36647Orientation.signs 5 0x429676a5a75221a5a265)) = box36647_11_gram448_run0 := by decide +kernel

private theorem box36647_11_gram448_run : box36647_11_gram440_right.bind (run row36647Orientation.signs 5 0x429676a5a75221a5a265) = box36647_11_gram448_run0 :=
  box36647_11_gram448_run0_eq

private def box36647_11_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram448_run0 0 0 4 5 (24707699522148) false).map Grid.toRows)
private def box36647_11_gram448_left : Option (Grid 11) := box36647_11_gram448_leftRows.map Grid.ofRows
private theorem box36647_11_gram448_left_eq : splitChild? row36647Orientation.signs box36647_11_gram448_run0 0 0 4 5 (24707699522148) false = box36647_11_gram448_left := by decide +kernel

private def box36647_11_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram448_run0 0 0 4 5 (24707699522148) true).map Grid.toRows)
private def box36647_11_gram448_right : Option (Grid 11) := box36647_11_gram448_rightRows.map Grid.ofRows
private theorem box36647_11_gram448_right_eq : splitChild? row36647Orientation.signs box36647_11_gram448_run0 0 0 4 5 (24707699522148) true = box36647_11_gram448_right := by decide +kernel

private def box36647_11_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram448_left.bind (run row36647Orientation.signs 4 0x9041956491544051))).map Grid.toRows)
private def box36647_11_gram449_run0 : Option (Grid 11) := box36647_11_gram449_run0Rows.map Grid.ofRows
private theorem box36647_11_gram449_run0_eq : (box36647_11_gram448_left.bind (run row36647Orientation.signs 4 0x9041956491544051)) = box36647_11_gram449_run0 := by decide +kernel

private theorem box36647_11_gram449_run : box36647_11_gram448_left.bind (run row36647Orientation.signs 4 0x9041956491544051) = box36647_11_gram449_run0 :=
  box36647_11_gram449_run0_eq

private def box36647_11_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram449_run0 0 0 5 6 (186899799350856) false).map Grid.toRows)
private def box36647_11_gram449_left : Option (Grid 11) := box36647_11_gram449_leftRows.map Grid.ofRows
private theorem box36647_11_gram449_left_eq : splitChild? row36647Orientation.signs box36647_11_gram449_run0 0 0 5 6 (186899799350856) false = box36647_11_gram449_left := by decide +kernel

private def box36647_11_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram449_run0 0 0 5 6 (186899799350856) true).map Grid.toRows)
private def box36647_11_gram449_right : Option (Grid 11) := box36647_11_gram449_rightRows.map Grid.ofRows
private theorem box36647_11_gram449_right_eq : splitChild? row36647Orientation.signs box36647_11_gram449_run0 0 0 5 6 (186899799350856) true = box36647_11_gram449_right := by decide +kernel

private def box36647_11_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram449_left.bind (run row36647Orientation.signs 6 0x986486a421a5a465a2654265))).map Grid.toRows)
private def box36647_11_gram450_run0 : Option (Grid 11) := box36647_11_gram450_run0Rows.map Grid.ofRows
private theorem box36647_11_gram450_run0_eq : (box36647_11_gram449_left.bind (run row36647Orientation.signs 6 0x986486a421a5a465a2654265)) = box36647_11_gram450_run0 := by decide +kernel

private theorem box36647_11_gram450_run : box36647_11_gram449_left.bind (run row36647Orientation.signs 6 0x986486a421a5a465a2654265) = box36647_11_gram450_run0 :=
  box36647_11_gram450_run0_eq

private def box36647_11_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram450_run0 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram450_left : Option (Grid 11) := box36647_11_gram450_leftRows.map Grid.ofRows
private theorem box36647_11_gram450_left_eq : splitChild? row36647Orientation.signs box36647_11_gram450_run0 0 0 4 5 (12231384150709) false = box36647_11_gram450_left := by decide +kernel

private def box36647_11_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram450_run0 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram450_right : Option (Grid 11) := box36647_11_gram450_rightRows.map Grid.ofRows
private theorem box36647_11_gram450_right_eq : splitChild? row36647Orientation.signs box36647_11_gram450_run0 0 0 4 5 (12231384150709) true = box36647_11_gram450_right := by decide +kernel

private def box36647_11_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram450_left.bind (run row36647Orientation.signs 8 0x914090a840a88096a06586a4a084a96498649054645260525042421040a88096a06586a4a08421549054a05260524052504242108096a4654265905450626052405242515041))).map Grid.toRows)
private def box36647_11_gram451_run0 : Option (Grid 11) := box36647_11_gram451_run0Rows.map Grid.ofRows
private theorem box36647_11_gram451_run0_eq : (box36647_11_gram450_left.bind (run row36647Orientation.signs 8 0x914090a840a88096a06586a4a084a96498649054645260525042421040a88096a06586a4a08421549054a05260524052504242108096a4654265905450626052405242515041)) = box36647_11_gram451_run0 := by decide +kernel

private def box36647_11_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram451_run0.bind (run row36647Orientation.signs 8 0x914090a840a88096a06586a4a084a96498649054645260525042421040a88096a06586a4a08421549054a05260524052504242108096))).map Grid.toRows)
private def box36647_11_gram451_run8 : Option (Grid 11) := box36647_11_gram451_run8Rows.map Grid.ofRows
private theorem box36647_11_gram451_run8_eq : (box36647_11_gram451_run0.bind (run row36647Orientation.signs 8 0x914090a840a88096a06586a4a084a96498649054645260525042421040a88096a06586a4a08421549054a05260524052504242108096)) = box36647_11_gram451_run8 := by decide +kernel

private def box36647_11_gram451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram451_run8.bind (run row36647Orientation.signs 8 0x914090a840a88096a06586a4a084a96498649054645260525042421040a88096a06586a4a084))).map Grid.toRows)
private def box36647_11_gram451_run16 : Option (Grid 11) := box36647_11_gram451_run16Rows.map Grid.ofRows
private theorem box36647_11_gram451_run16_eq : (box36647_11_gram451_run8.bind (run row36647Orientation.signs 8 0x914090a840a88096a06586a4a084a96498649054645260525042421040a88096a06586a4a084)) = box36647_11_gram451_run16 := by decide +kernel

private def box36647_11_gram451_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram451_run16.bind (run row36647Orientation.signs 8 0x914090a840a88096a06586a4a084a964986490546452))).map Grid.toRows)
private def box36647_11_gram451_run24 : Option (Grid 11) := box36647_11_gram451_run24Rows.map Grid.ofRows
private theorem box36647_11_gram451_run24_eq : (box36647_11_gram451_run16.bind (run row36647Orientation.signs 8 0x914090a840a88096a06586a4a084a964986490546452)) = box36647_11_gram451_run24 := by decide +kernel

private def box36647_11_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram451_run24.bind (run row36647Orientation.signs 3 0x914090a840a8))).map Grid.toRows)
private def box36647_11_gram451_run32 : Option (Grid 11) := box36647_11_gram451_run32Rows.map Grid.ofRows
private theorem box36647_11_gram451_run32_eq : (box36647_11_gram451_run24.bind (run row36647Orientation.signs 3 0x914090a840a8)) = box36647_11_gram451_run32 := by decide +kernel

private theorem box36647_11_gram451_run : box36647_11_gram450_left.bind (run row36647Orientation.signs 35 0x914090a840a88096a06586a4a084a96498649054645260525042421040a88096a06586a4a08421549054a05260524052504242108096a4654265905450626052405242515041) = box36647_11_gram451_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x914090a840a88096a06586a4a084a96498649054645260525042421040a88096a06586a4a08421549054a05260524052504242108096a4654265905450626052405242515041 box36647_11_gram451_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x914090a840a88096a06586a4a084a96498649054645260525042421040a88096a06586a4a08421549054a05260524052504242108096 box36647_11_gram451_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x914090a840a88096a06586a4a084a96498649054645260525042421040a88096a06586a4a084 box36647_11_gram451_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x914090a840a88096a06586a4a084a964986490546452 box36647_11_gram451_run24_eq (box36647_11_gram451_run32_eq))))

def box36647_11_gram451 : Tree 11 := .close 35 0x914090a840a88096a06586a4a084a96498649054645260525042421040a88096a06586a4a08421549054a05260524052504242108096a4654265905450626052405242515041
private theorem box36647_11_gram451_checked : box36647_11_gram451.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram450_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram451_run (by decide +kernel)

private def box36647_11_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram450_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_11_gram452_run0 : Option (Grid 11) := box36647_11_gram452_run0Rows.map Grid.ofRows
private theorem box36647_11_gram452_run0_eq : (box36647_11_gram450_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_11_gram452_run0 := by decide +kernel

private theorem box36647_11_gram452_run : box36647_11_gram450_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_11_gram452_run0 :=
  box36647_11_gram452_run0_eq

def box36647_11_gram452 : Tree 11 := .close 2 0x65424251
private theorem box36647_11_gram452_checked : box36647_11_gram452.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram450_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram452_run (by decide +kernel)

def box36647_11_gram450 : Tree 11 := .split 6 0x986486a421a5a465a2654265 4 5 (12231384150709) box36647_11_gram451 box36647_11_gram452
private theorem box36647_11_gram450_checked : box36647_11_gram450.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram449_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram450_run box36647_11_gram450_left_eq box36647_11_gram450_right_eq box36647_11_gram451_checked box36647_11_gram452_checked

private def box36647_11_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram449_right.bind (run row36647Orientation.signs 8 0x43a85062a321317621a5a1756175716563726072615270413270957676a521a5a17571a2a75272a521a57495a765a4657465a2654265))).map Grid.toRows)
private def box36647_11_gram453_run0 : Option (Grid 11) := box36647_11_gram453_run0Rows.map Grid.ofRows
private theorem box36647_11_gram453_run0_eq : (box36647_11_gram449_right.bind (run row36647Orientation.signs 8 0x43a85062a321317621a5a1756175716563726072615270413270957676a521a5a17571a2a75272a521a57495a765a4657465a2654265)) = box36647_11_gram453_run0 := by decide +kernel

private def box36647_11_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram453_run0.bind (run row36647Orientation.signs 8 0x43a85062a321317621a5a1756175716563726072615270413270957676a521a5a17571a2a752))).map Grid.toRows)
private def box36647_11_gram453_run8 : Option (Grid 11) := box36647_11_gram453_run8Rows.map Grid.ofRows
private theorem box36647_11_gram453_run8_eq : (box36647_11_gram453_run0.bind (run row36647Orientation.signs 8 0x43a85062a321317621a5a1756175716563726072615270413270957676a521a5a17571a2a752)) = box36647_11_gram453_run8 := by decide +kernel

private def box36647_11_gram453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram453_run8.bind (run row36647Orientation.signs 8 0x43a85062a321317621a5a17561757165637260726152))).map Grid.toRows)
private def box36647_11_gram453_run16 : Option (Grid 11) := box36647_11_gram453_run16Rows.map Grid.ofRows
private theorem box36647_11_gram453_run16_eq : (box36647_11_gram453_run8.bind (run row36647Orientation.signs 8 0x43a85062a321317621a5a17561757165637260726152)) = box36647_11_gram453_run16 := by decide +kernel

private def box36647_11_gram453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram453_run16.bind (run row36647Orientation.signs 3 0x43a85062a321))).map Grid.toRows)
private def box36647_11_gram453_run24 : Option (Grid 11) := box36647_11_gram453_run24Rows.map Grid.ofRows
private theorem box36647_11_gram453_run24_eq : (box36647_11_gram453_run16.bind (run row36647Orientation.signs 3 0x43a85062a321)) = box36647_11_gram453_run24 := by decide +kernel

private theorem box36647_11_gram453_run : box36647_11_gram449_right.bind (run row36647Orientation.signs 27 0x43a85062a321317621a5a1756175716563726072615270413270957676a521a5a17571a2a75272a521a57495a765a4657465a2654265) = box36647_11_gram453_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x43a85062a321317621a5a1756175716563726072615270413270957676a521a5a17571a2a75272a521a57495a765a4657465a2654265 box36647_11_gram453_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x43a85062a321317621a5a1756175716563726072615270413270957676a521a5a17571a2a752 box36647_11_gram453_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x43a85062a321317621a5a17561757165637260726152 box36647_11_gram453_run16_eq (box36647_11_gram453_run24_eq)))

private def box36647_11_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram453_run24 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram453_left : Option (Grid 11) := box36647_11_gram453_leftRows.map Grid.ofRows
private theorem box36647_11_gram453_left_eq : splitChild? row36647Orientation.signs box36647_11_gram453_run24 0 0 4 5 (12231384150709) false = box36647_11_gram453_left := by decide +kernel

private def box36647_11_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram453_run24 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram453_right : Option (Grid 11) := box36647_11_gram453_rightRows.map Grid.ofRows
private theorem box36647_11_gram453_right_eq : splitChild? row36647Orientation.signs box36647_11_gram453_run24 0 0 4 5 (12231384150709) true = box36647_11_gram453_right := by decide +kernel

private def box36647_11_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram453_left.bind (run row36647Orientation.signs 8 0x72a0a720a08370638043a3726052405263a132a1a361a06131604210639742656194935491545062a052605253415041))).map Grid.toRows)
private def box36647_11_gram454_run0 : Option (Grid 11) := box36647_11_gram454_run0Rows.map Grid.ofRows
private theorem box36647_11_gram454_run0_eq : (box36647_11_gram453_left.bind (run row36647Orientation.signs 8 0x72a0a720a08370638043a3726052405263a132a1a361a06131604210639742656194935491545062a052605253415041)) = box36647_11_gram454_run0 := by decide +kernel

private def box36647_11_gram454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram454_run0.bind (run row36647Orientation.signs 8 0x72a0a720a08370638043a3726052405263a132a1a361a0613160421063974265))).map Grid.toRows)
private def box36647_11_gram454_run8 : Option (Grid 11) := box36647_11_gram454_run8Rows.map Grid.ofRows
private theorem box36647_11_gram454_run8_eq : (box36647_11_gram454_run0.bind (run row36647Orientation.signs 8 0x72a0a720a08370638043a3726052405263a132a1a361a0613160421063974265)) = box36647_11_gram454_run8 := by decide +kernel

private def box36647_11_gram454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram454_run8.bind (run row36647Orientation.signs 8 0x72a0a720a08370638043a37260524052))).map Grid.toRows)
private def box36647_11_gram454_run16 : Option (Grid 11) := box36647_11_gram454_run16Rows.map Grid.ofRows
private theorem box36647_11_gram454_run16_eq : (box36647_11_gram454_run8.bind (run row36647Orientation.signs 8 0x72a0a720a08370638043a37260524052)) = box36647_11_gram454_run16 := by decide +kernel

private theorem box36647_11_gram454_run : box36647_11_gram453_left.bind (run row36647Orientation.signs 24 0x72a0a720a08370638043a3726052405263a132a1a361a06131604210639742656194935491545062a052605253415041) = box36647_11_gram454_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x72a0a720a08370638043a3726052405263a132a1a361a06131604210639742656194935491545062a052605253415041 box36647_11_gram454_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x72a0a720a08370638043a3726052405263a132a1a361a0613160421063974265 box36647_11_gram454_run8_eq (box36647_11_gram454_run16_eq))

def box36647_11_gram454 : Tree 11 := .close 24 0x72a0a720a08370638043a3726052405263a132a1a361a06131604210639742656194935491545062a052605253415041
private theorem box36647_11_gram454_checked : box36647_11_gram454.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram453_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram454_run (by decide +kernel)

private def box36647_11_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram453_right.bind (run row36647Orientation.signs 2 0x52644251))).map Grid.toRows)
private def box36647_11_gram455_run0 : Option (Grid 11) := box36647_11_gram455_run0Rows.map Grid.ofRows
private theorem box36647_11_gram455_run0_eq : (box36647_11_gram453_right.bind (run row36647Orientation.signs 2 0x52644251)) = box36647_11_gram455_run0 := by decide +kernel

private theorem box36647_11_gram455_run : box36647_11_gram453_right.bind (run row36647Orientation.signs 2 0x52644251) = box36647_11_gram455_run0 :=
  box36647_11_gram455_run0_eq

def box36647_11_gram455 : Tree 11 := .close 2 0x52644251
private theorem box36647_11_gram455_checked : box36647_11_gram455.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram453_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram455_run (by decide +kernel)

def box36647_11_gram453 : Tree 11 := .split 27 0x43a85062a321317621a5a1756175716563726072615270413270957676a521a5a17571a2a75272a521a57495a765a4657465a2654265 4 5 (12231384150709) box36647_11_gram454 box36647_11_gram455
private theorem box36647_11_gram453_checked : box36647_11_gram453.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram449_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram453_run box36647_11_gram453_left_eq box36647_11_gram453_right_eq box36647_11_gram454_checked box36647_11_gram455_checked

def box36647_11_gram449 : Tree 11 := .split 4 0x9041956491544051 5 6 (186899799350856) box36647_11_gram450 box36647_11_gram453
private theorem box36647_11_gram449_checked : box36647_11_gram449.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram448_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram449_run box36647_11_gram449_left_eq box36647_11_gram449_right_eq box36647_11_gram450_checked box36647_11_gram453_checked

private def box36647_11_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram448_right.bind (run row36647Orientation.signs 8 0x964242512176619492649254645276424251429621766194925491547462615242514276749574659564))).map Grid.toRows)
private def box36647_11_gram456_run0 : Option (Grid 11) := box36647_11_gram456_run0Rows.map Grid.ofRows
private theorem box36647_11_gram456_run0_eq : (box36647_11_gram448_right.bind (run row36647Orientation.signs 8 0x964242512176619492649254645276424251429621766194925491547462615242514276749574659564)) = box36647_11_gram456_run0 := by decide +kernel

private def box36647_11_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram456_run0.bind (run row36647Orientation.signs 8 0x9642425121766194926492546452764242514296217661949254))).map Grid.toRows)
private def box36647_11_gram456_run8 : Option (Grid 11) := box36647_11_gram456_run8Rows.map Grid.ofRows
private theorem box36647_11_gram456_run8_eq : (box36647_11_gram456_run0.bind (run row36647Orientation.signs 8 0x9642425121766194926492546452764242514296217661949254)) = box36647_11_gram456_run8 := by decide +kernel

private def box36647_11_gram456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram456_run8.bind (run row36647Orientation.signs 5 0x96424251217661949264))).map Grid.toRows)
private def box36647_11_gram456_run16 : Option (Grid 11) := box36647_11_gram456_run16Rows.map Grid.ofRows
private theorem box36647_11_gram456_run16_eq : (box36647_11_gram456_run8.bind (run row36647Orientation.signs 5 0x96424251217661949264)) = box36647_11_gram456_run16 := by decide +kernel

private theorem box36647_11_gram456_run : box36647_11_gram448_right.bind (run row36647Orientation.signs 21 0x964242512176619492649254645276424251429621766194925491547462615242514276749574659564) = box36647_11_gram456_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x964242512176619492649254645276424251429621766194925491547462615242514276749574659564 box36647_11_gram456_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x9642425121766194926492546452764242514296217661949254 box36647_11_gram456_run8_eq (box36647_11_gram456_run16_eq))

def box36647_11_gram456 : Tree 11 := .close 21 0x964242512176619492649254645276424251429621766194925491547462615242514276749574659564
private theorem box36647_11_gram456_checked : box36647_11_gram456.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram448_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram456_run (by decide +kernel)

def box36647_11_gram448 : Tree 11 := .split 5 0x429676a5a75221a5a265 4 5 (24707699522148) box36647_11_gram449 box36647_11_gram456
private theorem box36647_11_gram448_checked : box36647_11_gram448.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram440_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram448_run box36647_11_gram448_left_eq box36647_11_gram448_right_eq box36647_11_gram449_checked box36647_11_gram456_checked

def box36647_11_gram440 : Tree 11 := .split 0 0x0 5 6 (174423483979417) box36647_11_gram441 box36647_11_gram448
private theorem box36647_11_gram440_checked : box36647_11_gram440.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram439_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram440_run box36647_11_gram440_left_eq box36647_11_gram440_right_eq box36647_11_gram441_checked box36647_11_gram448_checked

private def box36647_11_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram439_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_11_gram457_run0 : Option (Grid 11) := box36647_11_gram457_run0Rows.map Grid.ofRows
private theorem box36647_11_gram457_run0_eq : (box36647_11_gram439_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_11_gram457_run0 := by decide +kernel

private theorem box36647_11_gram457_run : box36647_11_gram439_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_11_gram457_run0 :=
  box36647_11_gram457_run0_eq

private def box36647_11_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram457_run0 0 0 5 6 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram457_left : Option (Grid 11) := box36647_11_gram457_leftRows.map Grid.ofRows
private theorem box36647_11_gram457_left_eq : splitChild? row36647Orientation.signs box36647_11_gram457_run0 0 0 5 6 (174423483979417) false = box36647_11_gram457_left := by decide +kernel

private def box36647_11_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram457_run0 0 0 5 6 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram457_right : Option (Grid 11) := box36647_11_gram457_rightRows.map Grid.ofRows
private theorem box36647_11_gram457_right_eq : splitChild? row36647Orientation.signs box36647_11_gram457_run0 0 0 5 6 (174423483979417) true = box36647_11_gram457_right := by decide +kernel

private def box36647_11_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram457_left.bind (run row36647Orientation.signs 3 0x21a5a2654265))).map Grid.toRows)
private def box36647_11_gram458_run0 : Option (Grid 11) := box36647_11_gram458_run0Rows.map Grid.ofRows
private theorem box36647_11_gram458_run0_eq : (box36647_11_gram457_left.bind (run row36647Orientation.signs 3 0x21a5a2654265)) = box36647_11_gram458_run0 := by decide +kernel

private theorem box36647_11_gram458_run : box36647_11_gram457_left.bind (run row36647Orientation.signs 3 0x21a5a2654265) = box36647_11_gram458_run0 :=
  box36647_11_gram458_run0_eq

private def box36647_11_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram458_run0 0 0 4 5 (24707699522148) false).map Grid.toRows)
private def box36647_11_gram458_left : Option (Grid 11) := box36647_11_gram458_leftRows.map Grid.ofRows
private theorem box36647_11_gram458_left_eq : splitChild? row36647Orientation.signs box36647_11_gram458_run0 0 0 4 5 (24707699522148) false = box36647_11_gram458_left := by decide +kernel

private def box36647_11_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram458_run0 0 0 4 5 (24707699522148) true).map Grid.toRows)
private def box36647_11_gram458_right : Option (Grid 11) := box36647_11_gram458_rightRows.map Grid.ofRows
private theorem box36647_11_gram458_right_eq : splitChild? row36647Orientation.signs box36647_11_gram458_run0 0 0 4 5 (24707699522148) true = box36647_11_gram458_right := by decide +kernel

private def box36647_11_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram458_left.bind (run row36647Orientation.signs 8 0x65424210405121505042426542514051))).map Grid.toRows)
private def box36647_11_gram459_run0 : Option (Grid 11) := box36647_11_gram459_run0Rows.map Grid.ofRows
private theorem box36647_11_gram459_run0_eq : (box36647_11_gram458_left.bind (run row36647Orientation.signs 8 0x65424210405121505042426542514051)) = box36647_11_gram459_run0 := by decide +kernel

private theorem box36647_11_gram459_run : box36647_11_gram458_left.bind (run row36647Orientation.signs 8 0x65424210405121505042426542514051) = box36647_11_gram459_run0 :=
  box36647_11_gram459_run0_eq

def box36647_11_gram459 : Tree 11 := .close 8 0x65424210405121505042426542514051
private theorem box36647_11_gram459_checked : box36647_11_gram459.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram458_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram459_run (by decide +kernel)

private def box36647_11_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram458_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_11_gram460_run0 : Option (Grid 11) := box36647_11_gram460_run0Rows.map Grid.ofRows
private theorem box36647_11_gram460_run0_eq : (box36647_11_gram458_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_11_gram460_run0 := by decide +kernel

private theorem box36647_11_gram460_run : box36647_11_gram458_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_11_gram460_run0 :=
  box36647_11_gram460_run0_eq

def box36647_11_gram460 : Tree 11 := .close 2 0x65424251
private theorem box36647_11_gram460_checked : box36647_11_gram460.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram458_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram460_run (by decide +kernel)

def box36647_11_gram458 : Tree 11 := .split 3 0x21a5a2654265 4 5 (24707699522148) box36647_11_gram459 box36647_11_gram460
private theorem box36647_11_gram458_checked : box36647_11_gram458.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram457_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram458_run box36647_11_gram458_left_eq box36647_11_gram458_right_eq box36647_11_gram459_checked box36647_11_gram460_checked

private def box36647_11_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram457_right.bind (run row36647Orientation.signs 5 0x4265427621a5a2657652))).map Grid.toRows)
private def box36647_11_gram461_run0 : Option (Grid 11) := box36647_11_gram461_run0Rows.map Grid.ofRows
private theorem box36647_11_gram461_run0_eq : (box36647_11_gram457_right.bind (run row36647Orientation.signs 5 0x4265427621a5a2657652)) = box36647_11_gram461_run0 := by decide +kernel

private theorem box36647_11_gram461_run : box36647_11_gram457_right.bind (run row36647Orientation.signs 5 0x4265427621a5a2657652) = box36647_11_gram461_run0 :=
  box36647_11_gram461_run0_eq

private def box36647_11_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram461_run0 0 0 4 5 (24707699522148) false).map Grid.toRows)
private def box36647_11_gram461_left : Option (Grid 11) := box36647_11_gram461_leftRows.map Grid.ofRows
private theorem box36647_11_gram461_left_eq : splitChild? row36647Orientation.signs box36647_11_gram461_run0 0 0 4 5 (24707699522148) false = box36647_11_gram461_left := by decide +kernel

private def box36647_11_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram461_run0 0 0 4 5 (24707699522148) true).map Grid.toRows)
private def box36647_11_gram461_right : Option (Grid 11) := box36647_11_gram461_rightRows.map Grid.ofRows
private theorem box36647_11_gram461_right_eq : splitChild? row36647Orientation.signs box36647_11_gram461_run0 0 0 4 5 (24707699522148) true = box36647_11_gram461_right := by decide +kernel

private def box36647_11_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram461_left.bind (run row36647Orientation.signs 4 0x2154426542514051))).map Grid.toRows)
private def box36647_11_gram462_run0 : Option (Grid 11) := box36647_11_gram462_run0Rows.map Grid.ofRows
private theorem box36647_11_gram462_run0_eq : (box36647_11_gram461_left.bind (run row36647Orientation.signs 4 0x2154426542514051)) = box36647_11_gram462_run0 := by decide +kernel

private theorem box36647_11_gram462_run : box36647_11_gram461_left.bind (run row36647Orientation.signs 4 0x2154426542514051) = box36647_11_gram462_run0 :=
  box36647_11_gram462_run0_eq

private def box36647_11_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram462_run0 0 0 4 6 (-112041907122223) false).map Grid.toRows)
private def box36647_11_gram462_left : Option (Grid 11) := box36647_11_gram462_leftRows.map Grid.ofRows
private theorem box36647_11_gram462_left_eq : splitChild? row36647Orientation.signs box36647_11_gram462_run0 0 0 4 6 (-112041907122223) false = box36647_11_gram462_left := by decide +kernel

private def box36647_11_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram462_run0 0 0 4 6 (-112041907122223) true).map Grid.toRows)
private def box36647_11_gram462_right : Option (Grid 11) := box36647_11_gram462_rightRows.map Grid.ofRows
private theorem box36647_11_gram462_right_eq : splitChild? row36647Orientation.signs box36647_11_gram462_run0 0 0 4 6 (-112041907122223) true = box36647_11_gram462_right := by decide +kernel

private def box36647_11_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram462_left.bind (run row36647Orientation.signs 6 0x986486a461949154a4659564))).map Grid.toRows)
private def box36647_11_gram463_run0 : Option (Grid 11) := box36647_11_gram463_run0Rows.map Grid.ofRows
private theorem box36647_11_gram463_run0_eq : (box36647_11_gram462_left.bind (run row36647Orientation.signs 6 0x986486a461949154a4659564)) = box36647_11_gram463_run0 := by decide +kernel

private theorem box36647_11_gram463_run : box36647_11_gram462_left.bind (run row36647Orientation.signs 6 0x986486a461949154a4659564) = box36647_11_gram463_run0 :=
  box36647_11_gram463_run0_eq

private def box36647_11_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram463_run0 0 0 5 6 (186899799350856) false).map Grid.toRows)
private def box36647_11_gram463_left : Option (Grid 11) := box36647_11_gram463_leftRows.map Grid.ofRows
private theorem box36647_11_gram463_left_eq : splitChild? row36647Orientation.signs box36647_11_gram463_run0 0 0 5 6 (186899799350856) false = box36647_11_gram463_left := by decide +kernel

private def box36647_11_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram463_run0 0 0 5 6 (186899799350856) true).map Grid.toRows)
private def box36647_11_gram463_right : Option (Grid 11) := box36647_11_gram463_rightRows.map Grid.ofRows
private theorem box36647_11_gram463_right_eq : splitChild? row36647Orientation.signs box36647_11_gram463_run0 0 0 5 6 (186899799350856) true = box36647_11_gram463_right := by decide +kernel

private def box36647_11_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram463_left.bind (run row36647Orientation.signs 8 0xa210a0988096a08498649054a0526052806150614061905160514051809586a48194a9649164615250429051405190415021a465a26542652165619491646152))).map Grid.toRows)
private def box36647_11_gram464_run0 : Option (Grid 11) := box36647_11_gram464_run0Rows.map Grid.ofRows
private theorem box36647_11_gram464_run0_eq : (box36647_11_gram463_left.bind (run row36647Orientation.signs 8 0xa210a0988096a08498649054a0526052806150614061905160514051809586a48194a9649164615250429051405190415021a465a26542652165619491646152)) = box36647_11_gram464_run0 := by decide +kernel

private def box36647_11_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram464_run0.bind (run row36647Orientation.signs 8 0xa210a0988096a08498649054a0526052806150614061905160514051809586a48194a964916461525042905140519041))).map Grid.toRows)
private def box36647_11_gram464_run8 : Option (Grid 11) := box36647_11_gram464_run8Rows.map Grid.ofRows
private theorem box36647_11_gram464_run8_eq : (box36647_11_gram464_run0.bind (run row36647Orientation.signs 8 0xa210a0988096a08498649054a0526052806150614061905160514051809586a48194a964916461525042905140519041)) = box36647_11_gram464_run8 := by decide +kernel

private def box36647_11_gram464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram464_run8.bind (run row36647Orientation.signs 8 0xa210a0988096a08498649054a0526052806150614061905160514051809586a4))).map Grid.toRows)
private def box36647_11_gram464_run16 : Option (Grid 11) := box36647_11_gram464_run16Rows.map Grid.ofRows
private theorem box36647_11_gram464_run16_eq : (box36647_11_gram464_run8.bind (run row36647Orientation.signs 8 0xa210a0988096a08498649054a0526052806150614061905160514051809586a4)) = box36647_11_gram464_run16 := by decide +kernel

private def box36647_11_gram464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram464_run16.bind (run row36647Orientation.signs 8 0xa210a0988096a08498649054a0526052))).map Grid.toRows)
private def box36647_11_gram464_run24 : Option (Grid 11) := box36647_11_gram464_run24Rows.map Grid.ofRows
private theorem box36647_11_gram464_run24_eq : (box36647_11_gram464_run16.bind (run row36647Orientation.signs 8 0xa210a0988096a08498649054a0526052)) = box36647_11_gram464_run24 := by decide +kernel

private theorem box36647_11_gram464_run : box36647_11_gram463_left.bind (run row36647Orientation.signs 32 0xa210a0988096a08498649054a0526052806150614061905160514051809586a48194a9649164615250429051405190415021a465a26542652165619491646152) = box36647_11_gram464_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0xa210a0988096a08498649054a0526052806150614061905160514051809586a48194a9649164615250429051405190415021a465a26542652165619491646152 box36647_11_gram464_run0_eq (run_from_eq row36647Orientation.signs 8 16 0xa210a0988096a08498649054a0526052806150614061905160514051809586a48194a964916461525042905140519041 box36647_11_gram464_run8_eq (run_from_eq row36647Orientation.signs 8 8 0xa210a0988096a08498649054a0526052806150614061905160514051809586a4 box36647_11_gram464_run16_eq (box36647_11_gram464_run24_eq)))

def box36647_11_gram464 : Tree 11 := .close 32 0xa210a0988096a08498649054a0526052806150614061905160514051809586a48194a9649164615250429051405190415021a465a26542652165619491646152
private theorem box36647_11_gram464_checked : box36647_11_gram464.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram463_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram464_run (by decide +kernel)

private def box36647_11_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram463_right.bind (run row36647Orientation.signs 8 0x2154546242102165619491646152405121509154504242659564))).map Grid.toRows)
private def box36647_11_gram465_run0 : Option (Grid 11) := box36647_11_gram465_run0Rows.map Grid.ofRows
private theorem box36647_11_gram465_run0_eq : (box36647_11_gram463_right.bind (run row36647Orientation.signs 8 0x2154546242102165619491646152405121509154504242659564)) = box36647_11_gram465_run0 := by decide +kernel

private def box36647_11_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram465_run0.bind (run row36647Orientation.signs 5 0x21545462421021656194))).map Grid.toRows)
private def box36647_11_gram465_run8 : Option (Grid 11) := box36647_11_gram465_run8Rows.map Grid.ofRows
private theorem box36647_11_gram465_run8_eq : (box36647_11_gram465_run0.bind (run row36647Orientation.signs 5 0x21545462421021656194)) = box36647_11_gram465_run8 := by decide +kernel

private theorem box36647_11_gram465_run : box36647_11_gram463_right.bind (run row36647Orientation.signs 13 0x2154546242102165619491646152405121509154504242659564) = box36647_11_gram465_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x2154546242102165619491646152405121509154504242659564 box36647_11_gram465_run0_eq (box36647_11_gram465_run8_eq)

def box36647_11_gram465 : Tree 11 := .close 13 0x2154546242102165619491646152405121509154504242659564
private theorem box36647_11_gram465_checked : box36647_11_gram465.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram463_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram465_run (by decide +kernel)

def box36647_11_gram463 : Tree 11 := .split 6 0x986486a461949154a4659564 5 6 (186899799350856) box36647_11_gram464 box36647_11_gram465
private theorem box36647_11_gram463_checked : box36647_11_gram463.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram462_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram463_run box36647_11_gram463_left_eq box36647_11_gram463_right_eq box36647_11_gram464_checked box36647_11_gram465_checked

private def box36647_11_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram462_right.bind (run row36647Orientation.signs 5 0x42514265546265424265))).map Grid.toRows)
private def box36647_11_gram466_run0 : Option (Grid 11) := box36647_11_gram466_run0Rows.map Grid.ofRows
private theorem box36647_11_gram466_run0_eq : (box36647_11_gram462_right.bind (run row36647Orientation.signs 5 0x42514265546265424265)) = box36647_11_gram466_run0 := by decide +kernel

private theorem box36647_11_gram466_run : box36647_11_gram462_right.bind (run row36647Orientation.signs 5 0x42514265546265424265) = box36647_11_gram466_run0 :=
  box36647_11_gram466_run0_eq

def box36647_11_gram466 : Tree 11 := .close 5 0x42514265546265424265
private theorem box36647_11_gram466_checked : box36647_11_gram466.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram462_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram466_run (by decide +kernel)

def box36647_11_gram462 : Tree 11 := .split 4 0x2154426542514051 4 6 (-112041907122223) box36647_11_gram463 box36647_11_gram466
private theorem box36647_11_gram462_checked : box36647_11_gram462.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram461_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram462_run box36647_11_gram462_left_eq box36647_11_gram462_right_eq box36647_11_gram463_checked box36647_11_gram466_checked

private def box36647_11_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram461_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_11_gram467_run0 : Option (Grid 11) := box36647_11_gram467_run0Rows.map Grid.ofRows
private theorem box36647_11_gram467_run0_eq : (box36647_11_gram461_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_11_gram467_run0 := by decide +kernel

private theorem box36647_11_gram467_run : box36647_11_gram461_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_11_gram467_run0 :=
  box36647_11_gram467_run0_eq

def box36647_11_gram467 : Tree 11 := .close 2 0x65424251
private theorem box36647_11_gram467_checked : box36647_11_gram467.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram461_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram467_run (by decide +kernel)

def box36647_11_gram461 : Tree 11 := .split 5 0x4265427621a5a2657652 4 5 (24707699522148) box36647_11_gram462 box36647_11_gram467
private theorem box36647_11_gram461_checked : box36647_11_gram461.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram457_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram461_run box36647_11_gram461_left_eq box36647_11_gram461_right_eq box36647_11_gram462_checked box36647_11_gram467_checked

def box36647_11_gram457 : Tree 11 := .split 1 0x4296 5 6 (174423483979417) box36647_11_gram458 box36647_11_gram461
private theorem box36647_11_gram457_checked : box36647_11_gram457.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram439_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram457_run box36647_11_gram457_left_eq box36647_11_gram457_right_eq box36647_11_gram458_checked box36647_11_gram461_checked

def box36647_11_gram439 : Tree 11 := .split 4 0x5062605250626052 4 6 (-124518222493662) box36647_11_gram440 box36647_11_gram457
private theorem box36647_11_gram439_checked : box36647_11_gram439.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram421_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram439_run box36647_11_gram439_left_eq box36647_11_gram439_right_eq box36647_11_gram440_checked box36647_11_gram457_checked

def box36647_11_gram421 : Tree 11 := .split 0 0x0 5 6 (149470853236539) box36647_11_gram422 box36647_11_gram439
theorem box36647_11_gram421_checked : box36647_11_gram421.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram225_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram421_run box36647_11_gram421_left_eq box36647_11_gram421_right_eq box36647_11_gram422_checked box36647_11_gram439_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
