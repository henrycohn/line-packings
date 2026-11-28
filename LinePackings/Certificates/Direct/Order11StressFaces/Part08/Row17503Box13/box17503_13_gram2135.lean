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
private def box17503_13_gram2135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2087_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a94191a451a4a18354a1a941a310519891a451a4a941a03191a8a18387a1a081a371))).map Grid.toRows)
private def box17503_13_gram2135_run0 : Option (Grid 11) := box17503_13_gram2135_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2135_run0_eq : (box17503_13_gram2087_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a94191a451a4a18354a1a941a310519891a451a4a941a03191a8a18387a1a081a371)) = box17503_13_gram2135_run0 := by decide +kernel

private def box17503_13_gram2135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2135_run0.bind (run row17503Orientation.signs 8 0x91a451a454a1a94191a451a4a18354a1a941a310519891a4))).map Grid.toRows)
private def box17503_13_gram2135_run8 : Option (Grid 11) := box17503_13_gram2135_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2135_run8_eq : (box17503_13_gram2135_run0.bind (run row17503Orientation.signs 8 0x91a451a454a1a94191a451a4a18354a1a941a310519891a4)) = box17503_13_gram2135_run8 := by decide +kernel

private def box17503_13_gram2135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2135_run8.bind (run row17503Orientation.signs 4 0x91a451a454a1a941))).map Grid.toRows)
private def box17503_13_gram2135_run16 : Option (Grid 11) := box17503_13_gram2135_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2135_run16_eq : (box17503_13_gram2135_run8.bind (run row17503Orientation.signs 4 0x91a451a454a1a941)) = box17503_13_gram2135_run16 := by decide +kernel

private theorem box17503_13_gram2135_run : box17503_13_gram2087_right.bind (run row17503Orientation.signs 20 0x91a451a454a1a94191a451a4a18354a1a941a310519891a451a4a941a03191a8a18387a1a081a371) = box17503_13_gram2135_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x91a451a454a1a94191a451a4a18354a1a941a310519891a451a4a941a03191a8a18387a1a081a371 box17503_13_gram2135_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x91a451a454a1a94191a451a4a18354a1a941a310519891a4 box17503_13_gram2135_run8_eq (box17503_13_gram2135_run16_eq))

private def box17503_13_gram2135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2135_run16 0 0 8 10 (-76457783358415) false).map Grid.toRows)
private def box17503_13_gram2135_left : Option (Grid 11) := box17503_13_gram2135_leftRows.map Grid.ofRows
private theorem box17503_13_gram2135_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2135_run16 0 0 8 10 (-76457783358415) false = box17503_13_gram2135_left := by decide +kernel

private def box17503_13_gram2135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2135_run16 0 0 8 10 (-76457783358415) true).map Grid.toRows)
private def box17503_13_gram2135_right : Option (Grid 11) := box17503_13_gram2135_rightRows.map Grid.ofRows
private theorem box17503_13_gram2135_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2135_run16 0 0 8 10 (-76457783358415) true = box17503_13_gram2135_right := by decide +kernel

private def box17503_13_gram2136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2135_left.bind (run row17503Orientation.signs 8 0x31202196329591a4619495a392a3a3919381a251a9416480215081a953a891a861a851a850a886a7a687a38791a481a3a18387a184a150a140a18491a981a081))).map Grid.toRows)
private def box17503_13_gram2136_run0 : Option (Grid 11) := box17503_13_gram2136_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2136_run0_eq : (box17503_13_gram2135_left.bind (run row17503Orientation.signs 8 0x31202196329591a4619495a392a3a3919381a251a9416480215081a953a891a861a851a850a886a7a687a38791a481a3a18387a184a150a140a18491a981a081)) = box17503_13_gram2136_run0 := by decide +kernel

private def box17503_13_gram2136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2136_run0.bind (run row17503Orientation.signs 8 0x31202196329591a4619495a392a3a3919381a251a9416480215081a953a891a861a851a850a886a7a687a38791a481a3))).map Grid.toRows)
private def box17503_13_gram2136_run8 : Option (Grid 11) := box17503_13_gram2136_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2136_run8_eq : (box17503_13_gram2136_run0.bind (run row17503Orientation.signs 8 0x31202196329591a4619495a392a3a3919381a251a9416480215081a953a891a861a851a850a886a7a687a38791a481a3)) = box17503_13_gram2136_run8 := by decide +kernel

private def box17503_13_gram2136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2136_run8.bind (run row17503Orientation.signs 8 0x31202196329591a4619495a392a3a3919381a251a9416480215081a953a891a8))).map Grid.toRows)
private def box17503_13_gram2136_run16 : Option (Grid 11) := box17503_13_gram2136_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2136_run16_eq : (box17503_13_gram2136_run8.bind (run row17503Orientation.signs 8 0x31202196329591a4619495a392a3a3919381a251a9416480215081a953a891a8)) = box17503_13_gram2136_run16 := by decide +kernel

private def box17503_13_gram2136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2136_run16.bind (run row17503Orientation.signs 8 0x31202196329591a4619495a392a3a391))).map Grid.toRows)
private def box17503_13_gram2136_run24 : Option (Grid 11) := box17503_13_gram2136_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2136_run24_eq : (box17503_13_gram2136_run16.bind (run row17503Orientation.signs 8 0x31202196329591a4619495a392a3a391)) = box17503_13_gram2136_run24 := by decide +kernel

private theorem box17503_13_gram2136_run : box17503_13_gram2135_left.bind (run row17503Orientation.signs 32 0x31202196329591a4619495a392a3a3919381a251a9416480215081a953a891a861a851a850a886a7a687a38791a481a3a18387a184a150a140a18491a981a081) = box17503_13_gram2136_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x31202196329591a4619495a392a3a3919381a251a9416480215081a953a891a861a851a850a886a7a687a38791a481a3a18387a184a150a140a18491a981a081 box17503_13_gram2136_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x31202196329591a4619495a392a3a3919381a251a9416480215081a953a891a861a851a850a886a7a687a38791a481a3 box17503_13_gram2136_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x31202196329591a4619495a392a3a3919381a251a9416480215081a953a891a8 box17503_13_gram2136_run16_eq (box17503_13_gram2136_run24_eq)))

def box17503_13_gram2136 : Tree 11 := .close 32 0x31202196329591a4619495a392a3a3919381a251a9416480215081a953a891a861a851a850a886a7a687a38791a481a3a18387a184a150a140a18491a981a081
private theorem box17503_13_gram2136_checked : box17503_13_gram2136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2135_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2136_run (by decide +kernel)

private theorem box17503_13_gram2137_run : box17503_13_gram2135_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram2135_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram2135_right

private def box17503_13_gram2137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2135_right 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram2137_left : Option (Grid 11) := box17503_13_gram2137_leftRows.map Grid.ofRows
private theorem box17503_13_gram2137_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2135_right 0 0 1 8 (176191523173517) false = box17503_13_gram2137_left := by decide +kernel

private def box17503_13_gram2137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2135_right 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram2137_right : Option (Grid 11) := box17503_13_gram2137_rightRows.map Grid.ofRows
private theorem box17503_13_gram2137_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2135_right 0 0 1 8 (176191523173517) true = box17503_13_gram2137_right := by decide +kernel

private def box17503_13_gram2138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2137_left.bind (run row17503Orientation.signs 8 0x95a3a183718393a853a8a08150818031))).map Grid.toRows)
private def box17503_13_gram2138_run0 : Option (Grid 11) := box17503_13_gram2138_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2138_run0_eq : (box17503_13_gram2137_left.bind (run row17503Orientation.signs 8 0x95a3a183718393a853a8a08150818031)) = box17503_13_gram2138_run0 := by decide +kernel

private theorem box17503_13_gram2138_run : box17503_13_gram2137_left.bind (run row17503Orientation.signs 8 0x95a3a183718393a853a8a08150818031) = box17503_13_gram2138_run0 :=
  box17503_13_gram2138_run0_eq

private def box17503_13_gram2138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2138_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram2138_left : Option (Grid 11) := box17503_13_gram2138_leftRows.map Grid.ofRows
private theorem box17503_13_gram2138_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2138_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram2138_left := by decide +kernel

private def box17503_13_gram2138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2138_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram2138_right : Option (Grid 11) := box17503_13_gram2138_rightRows.map Grid.ofRows
private theorem box17503_13_gram2138_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2138_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram2138_right := by decide +kernel

private def box17503_13_gram2139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2138_left.bind (run row17503Orientation.signs 8 0x9052504240a1927172614251a0319031215097a895a893a850a8429691a451a46194a18354a192717251a941a03164802150a31097a875a891a861a851a850a886a791a4a18387a184a140a1a981a081))).map Grid.toRows)
private def box17503_13_gram2139_run0 : Option (Grid 11) := box17503_13_gram2139_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2139_run0_eq : (box17503_13_gram2138_left.bind (run row17503Orientation.signs 8 0x9052504240a1927172614251a0319031215097a895a893a850a8429691a451a46194a18354a192717251a941a03164802150a31097a875a891a861a851a850a886a791a4a18387a184a140a1a981a081)) = box17503_13_gram2139_run0 := by decide +kernel

private def box17503_13_gram2139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2139_run0.bind (run row17503Orientation.signs 8 0x9052504240a1927172614251a0319031215097a895a893a850a8429691a451a46194a18354a192717251a941a03164802150a31097a875a891a861a851a850a8))).map Grid.toRows)
private def box17503_13_gram2139_run8 : Option (Grid 11) := box17503_13_gram2139_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2139_run8_eq : (box17503_13_gram2139_run0.bind (run row17503Orientation.signs 8 0x9052504240a1927172614251a0319031215097a895a893a850a8429691a451a46194a18354a192717251a941a03164802150a31097a875a891a861a851a850a8)) = box17503_13_gram2139_run8 := by decide +kernel

private def box17503_13_gram2139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2139_run8.bind (run row17503Orientation.signs 8 0x9052504240a1927172614251a0319031215097a895a893a850a8429691a451a46194a18354a192717251a941a0316480))).map Grid.toRows)
private def box17503_13_gram2139_run16 : Option (Grid 11) := box17503_13_gram2139_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2139_run16_eq : (box17503_13_gram2139_run8.bind (run row17503Orientation.signs 8 0x9052504240a1927172614251a0319031215097a895a893a850a8429691a451a46194a18354a192717251a941a0316480)) = box17503_13_gram2139_run16 := by decide +kernel

private def box17503_13_gram2139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2139_run16.bind (run row17503Orientation.signs 8 0x9052504240a1927172614251a0319031215097a895a893a850a8429691a451a4))).map Grid.toRows)
private def box17503_13_gram2139_run24 : Option (Grid 11) := box17503_13_gram2139_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2139_run24_eq : (box17503_13_gram2139_run16.bind (run row17503Orientation.signs 8 0x9052504240a1927172614251a0319031215097a895a893a850a8429691a451a4)) = box17503_13_gram2139_run24 := by decide +kernel

private def box17503_13_gram2139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2139_run24.bind (run row17503Orientation.signs 8 0x9052504240a1927172614251a0319031))).map Grid.toRows)
private def box17503_13_gram2139_run32 : Option (Grid 11) := box17503_13_gram2139_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2139_run32_eq : (box17503_13_gram2139_run24.bind (run row17503Orientation.signs 8 0x9052504240a1927172614251a0319031)) = box17503_13_gram2139_run32 := by decide +kernel

private theorem box17503_13_gram2139_run : box17503_13_gram2138_left.bind (run row17503Orientation.signs 40 0x9052504240a1927172614251a0319031215097a895a893a850a8429691a451a46194a18354a192717251a941a03164802150a31097a875a891a861a851a850a886a791a4a18387a184a140a1a981a081) = box17503_13_gram2139_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9052504240a1927172614251a0319031215097a895a893a850a8429691a451a46194a18354a192717251a941a03164802150a31097a875a891a861a851a850a886a791a4a18387a184a140a1a981a081 box17503_13_gram2139_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9052504240a1927172614251a0319031215097a895a893a850a8429691a451a46194a18354a192717251a941a03164802150a31097a875a891a861a851a850a8 box17503_13_gram2139_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9052504240a1927172614251a0319031215097a895a893a850a8429691a451a46194a18354a192717251a941a0316480 box17503_13_gram2139_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9052504240a1927172614251a0319031215097a895a893a850a8429691a451a4 box17503_13_gram2139_run24_eq (box17503_13_gram2139_run32_eq))))

def box17503_13_gram2139 : Tree 11 := .close 40 0x9052504240a1927172614251a0319031215097a895a893a850a8429691a451a46194a18354a192717251a941a03164802150a31097a875a891a861a851a850a886a791a4a18387a184a140a1a981a081
private theorem box17503_13_gram2139_checked : box17503_13_gram2139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2138_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2139_run (by decide +kernel)

private def box17503_13_gram2140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2138_right.bind (run row17503Orientation.signs 8 0x84a34381321093a853a884a360524381a3717251a941215050a884a3718384a1438175a851a886a787a3a18384a1a371a1837183a371a03187a3))).map Grid.toRows)
private def box17503_13_gram2140_run0 : Option (Grid 11) := box17503_13_gram2140_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2140_run0_eq : (box17503_13_gram2138_right.bind (run row17503Orientation.signs 8 0x84a34381321093a853a884a360524381a3717251a941215050a884a3718384a1438175a851a886a787a3a18384a1a371a1837183a371a03187a3)) = box17503_13_gram2140_run0 := by decide +kernel

private def box17503_13_gram2140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2140_run0.bind (run row17503Orientation.signs 8 0x84a34381321093a853a884a360524381a3717251a941215050a884a3718384a1438175a851a886a787a3))).map Grid.toRows)
private def box17503_13_gram2140_run8 : Option (Grid 11) := box17503_13_gram2140_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2140_run8_eq : (box17503_13_gram2140_run0.bind (run row17503Orientation.signs 8 0x84a34381321093a853a884a360524381a3717251a941215050a884a3718384a1438175a851a886a787a3)) = box17503_13_gram2140_run8 := by decide +kernel

private def box17503_13_gram2140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2140_run8.bind (run row17503Orientation.signs 8 0x84a34381321093a853a884a360524381a3717251a941215050a8))).map Grid.toRows)
private def box17503_13_gram2140_run16 : Option (Grid 11) := box17503_13_gram2140_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2140_run16_eq : (box17503_13_gram2140_run8.bind (run row17503Orientation.signs 8 0x84a34381321093a853a884a360524381a3717251a941215050a8)) = box17503_13_gram2140_run16 := by decide +kernel

private def box17503_13_gram2140_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2140_run16.bind (run row17503Orientation.signs 5 0x84a34381321093a853a8))).map Grid.toRows)
private def box17503_13_gram2140_run24 : Option (Grid 11) := box17503_13_gram2140_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2140_run24_eq : (box17503_13_gram2140_run16.bind (run row17503Orientation.signs 5 0x84a34381321093a853a8)) = box17503_13_gram2140_run24 := by decide +kernel

private theorem box17503_13_gram2140_run : box17503_13_gram2138_right.bind (run row17503Orientation.signs 29 0x84a34381321093a853a884a360524381a3717251a941215050a884a3718384a1438175a851a886a787a3a18384a1a371a1837183a371a03187a3) = box17503_13_gram2140_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x84a34381321093a853a884a360524381a3717251a941215050a884a3718384a1438175a851a886a787a3a18384a1a371a1837183a371a03187a3 box17503_13_gram2140_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x84a34381321093a853a884a360524381a3717251a941215050a884a3718384a1438175a851a886a787a3 box17503_13_gram2140_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x84a34381321093a853a884a360524381a3717251a941215050a8 box17503_13_gram2140_run16_eq (box17503_13_gram2140_run24_eq)))

private def box17503_13_gram2140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2140_run24 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2140_left : Option (Grid 11) := box17503_13_gram2140_leftRows.map Grid.ofRows
private theorem box17503_13_gram2140_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2140_run24 0 0 1 8 (164169362333132) false = box17503_13_gram2140_left := by decide +kernel

private def box17503_13_gram2140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2140_run24 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2140_right : Option (Grid 11) := box17503_13_gram2140_rightRows.map Grid.ofRows
private theorem box17503_13_gram2140_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2140_run24 0 0 1 8 (164169362333132) true = box17503_13_gram2140_right := by decide +kernel

private def box17503_13_gram2141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2140_left.bind (run row17503Orientation.signs 8 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271a25172514251a03190316480217097a895a893a853a851a886a7a69791a451a4608487a384a354a3a18371837083a94384a140a19781a3814381a08170818031))).map Grid.toRows)
private def box17503_13_gram2141_run0 : Option (Grid 11) := box17503_13_gram2141_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2141_run0_eq : (box17503_13_gram2140_left.bind (run row17503Orientation.signs 8 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271a25172514251a03190316480217097a895a893a853a851a886a7a69791a451a4608487a384a354a3a18371837083a94384a140a19781a3814381a08170818031)) = box17503_13_gram2141_run0 := by decide +kernel

private def box17503_13_gram2141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2141_run0.bind (run row17503Orientation.signs 8 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271a25172514251a03190316480217097a895a893a853a851a886a7a69791a451a4608487a384a354a3a18371837083a943))).map Grid.toRows)
private def box17503_13_gram2141_run8 : Option (Grid 11) := box17503_13_gram2141_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2141_run8_eq : (box17503_13_gram2141_run0.bind (run row17503Orientation.signs 8 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271a25172514251a03190316480217097a895a893a853a851a886a7a69791a451a4608487a384a354a3a18371837083a943)) = box17503_13_gram2141_run8 := by decide +kernel

private def box17503_13_gram2141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2141_run8.bind (run row17503Orientation.signs 8 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271a25172514251a03190316480217097a895a893a853a851a886a7a69791a451a4))).map Grid.toRows)
private def box17503_13_gram2141_run16 : Option (Grid 11) := box17503_13_gram2141_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2141_run16_eq : (box17503_13_gram2141_run8.bind (run row17503Orientation.signs 8 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271a25172514251a03190316480217097a895a893a853a851a886a7a69791a451a4)) = box17503_13_gram2141_run16 := by decide +kernel

private def box17503_13_gram2141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2141_run16.bind (run row17503Orientation.signs 8 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271a25172514251a03190316480217097a8))).map Grid.toRows)
private def box17503_13_gram2141_run24 : Option (Grid 11) := box17503_13_gram2141_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2141_run24_eq : (box17503_13_gram2141_run16.bind (run row17503Orientation.signs 8 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271a25172514251a03190316480217097a8)) = box17503_13_gram2141_run24 := by decide +kernel

private def box17503_13_gram2141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2141_run24.bind (run row17503Orientation.signs 8 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271))).map Grid.toRows)
private def box17503_13_gram2141_run32 : Option (Grid 11) := box17503_13_gram2141_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2141_run32_eq : (box17503_13_gram2141_run24.bind (run row17503Orientation.signs 8 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271)) = box17503_13_gram2141_run32 := by decide +kernel

private def box17503_13_gram2141_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2141_run32.bind (run row17503Orientation.signs 8 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a183))).map Grid.toRows)
private def box17503_13_gram2141_run40 : Option (Grid 11) := box17503_13_gram2141_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2141_run40_eq : (box17503_13_gram2141_run32.bind (run row17503Orientation.signs 8 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a183)) = box17503_13_gram2141_run40 := by decide +kernel

private def box17503_13_gram2141_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2141_run40.bind (run row17503Orientation.signs 8 0xa29192717261a241a921a28091802180824021306120321097a8))).map Grid.toRows)
private def box17503_13_gram2141_run48 : Option (Grid 11) := box17503_13_gram2141_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2141_run48_eq : (box17503_13_gram2141_run40.bind (run row17503Orientation.signs 8 0xa29192717261a241a921a28091802180824021306120321097a8)) = box17503_13_gram2141_run48 := by decide +kernel

private def box17503_13_gram2141_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2141_run48.bind (run row17503Orientation.signs 5 0xa29192717261a241a921))).map Grid.toRows)
private def box17503_13_gram2141_run56 : Option (Grid 11) := box17503_13_gram2141_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2141_run56_eq : (box17503_13_gram2141_run48.bind (run row17503Orientation.signs 5 0xa29192717261a241a921)) = box17503_13_gram2141_run56 := by decide +kernel

private theorem box17503_13_gram2141_run : box17503_13_gram2140_left.bind (run row17503Orientation.signs 61 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271a25172514251a03190316480217097a895a893a853a851a886a7a69791a451a4608487a384a354a3a18371837083a94384a140a19781a3814381a08170818031) = box17503_13_gram2141_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271a25172514251a03190316480217097a895a893a853a851a886a7a69791a451a4608487a384a354a3a18371837083a94384a140a19781a3814381a08170818031 box17503_13_gram2141_run0_eq (run_from_eq row17503Orientation.signs 8 45 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271a25172514251a03190316480217097a895a893a853a851a886a7a69791a451a4608487a384a354a3a18371837083a943 box17503_13_gram2141_run8_eq (run_from_eq row17503Orientation.signs 8 37 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271a25172514251a03190316480217097a895a893a853a851a886a7a69791a451a4 box17503_13_gram2141_run16_eq (run_from_eq row17503Orientation.signs 8 29 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271a25172514251a03190316480217097a8 box17503_13_gram2141_run24_eq (run_from_eq row17503Orientation.signs 8 21 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271 box17503_13_gram2141_run32_eq (run_from_eq row17503Orientation.signs 8 13 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a183 box17503_13_gram2141_run40_eq (run_from_eq row17503Orientation.signs 8 5 0xa29192717261a241a921a28091802180824021306120321097a8 box17503_13_gram2141_run48_eq (box17503_13_gram2141_run56_eq)))))))

def box17503_13_gram2141 : Tree 11 := .close 61 0xa29192717261a241a921a28091802180824021306120321097a842968295329591a4619484a3a293a1837183a943905284a140a14381a3719271a25172514251a03190316480217097a895a893a853a851a886a7a69791a451a4608487a384a354a3a18371837083a94384a140a19781a3814381a08170818031
private theorem box17503_13_gram2141_checked : box17503_13_gram2141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2140_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2141_run (by decide +kernel)

private def box17503_13_gram2142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2140_right.bind (run row17503Orientation.signs 8 0x906260529271607172619031217093a891a861a850a8619886a7a69791a4608497837083a94387a184a170a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_13_gram2142_run0 : Option (Grid 11) := box17503_13_gram2142_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2142_run0_eq : (box17503_13_gram2140_right.bind (run row17503Orientation.signs 8 0x906260529271607172619031217093a891a861a850a8619886a7a69791a4608497837083a94387a184a170a140a1a3814381a0818031)) = box17503_13_gram2142_run0 := by decide +kernel

private def box17503_13_gram2142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2142_run0.bind (run row17503Orientation.signs 8 0x906260529271607172619031217093a891a861a850a8619886a7a69791a4608497837083a943))).map Grid.toRows)
private def box17503_13_gram2142_run8 : Option (Grid 11) := box17503_13_gram2142_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2142_run8_eq : (box17503_13_gram2142_run0.bind (run row17503Orientation.signs 8 0x906260529271607172619031217093a891a861a850a8619886a7a69791a4608497837083a943)) = box17503_13_gram2142_run8 := by decide +kernel

private def box17503_13_gram2142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2142_run8.bind (run row17503Orientation.signs 8 0x906260529271607172619031217093a891a861a850a8))).map Grid.toRows)
private def box17503_13_gram2142_run16 : Option (Grid 11) := box17503_13_gram2142_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2142_run16_eq : (box17503_13_gram2142_run8.bind (run row17503Orientation.signs 8 0x906260529271607172619031217093a891a861a850a8)) = box17503_13_gram2142_run16 := by decide +kernel

private def box17503_13_gram2142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2142_run16.bind (run row17503Orientation.signs 3 0x906260529271))).map Grid.toRows)
private def box17503_13_gram2142_run24 : Option (Grid 11) := box17503_13_gram2142_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2142_run24_eq : (box17503_13_gram2142_run16.bind (run row17503Orientation.signs 3 0x906260529271)) = box17503_13_gram2142_run24 := by decide +kernel

private theorem box17503_13_gram2142_run : box17503_13_gram2140_right.bind (run row17503Orientation.signs 27 0x906260529271607172619031217093a891a861a850a8619886a7a69791a4608497837083a94387a184a170a140a1a3814381a0818031) = box17503_13_gram2142_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x906260529271607172619031217093a891a861a850a8619886a7a69791a4608497837083a94387a184a170a140a1a3814381a0818031 box17503_13_gram2142_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x906260529271607172619031217093a891a861a850a8619886a7a69791a4608497837083a943 box17503_13_gram2142_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x906260529271607172619031217093a891a861a850a8 box17503_13_gram2142_run16_eq (box17503_13_gram2142_run24_eq)))

def box17503_13_gram2142 : Tree 11 := .close 27 0x906260529271607172619031217093a891a861a850a8619886a7a69791a4608497837083a94387a184a170a140a1a3814381a0818031
private theorem box17503_13_gram2142_checked : box17503_13_gram2142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2140_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2142_run (by decide +kernel)

def box17503_13_gram2140 : Tree 11 := .split 29 0x84a34381321093a853a884a360524381a3717251a941215050a884a3718384a1438175a851a886a787a3a18384a1a371a1837183a371a03187a3 1 8 (164169362333132) box17503_13_gram2141 box17503_13_gram2142
private theorem box17503_13_gram2140_checked : box17503_13_gram2140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2138_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2140_run box17503_13_gram2140_left_eq box17503_13_gram2140_right_eq box17503_13_gram2141_checked box17503_13_gram2142_checked

def box17503_13_gram2138 : Tree 11 := .split 8 0x95a3a183718393a853a8a08150818031 8 10 (-64079977208828) box17503_13_gram2139 box17503_13_gram2140
private theorem box17503_13_gram2138_checked : box17503_13_gram2138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2137_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2138_run box17503_13_gram2138_left_eq box17503_13_gram2138_right_eq box17503_13_gram2139_checked box17503_13_gram2140_checked

private def box17503_13_gram2143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2137_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_13_gram2143_run0 : Option (Grid 11) := box17503_13_gram2143_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2143_run0_eq : (box17503_13_gram2137_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_13_gram2143_run0 := by decide +kernel

private theorem box17503_13_gram2143_run : box17503_13_gram2137_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_13_gram2143_run0 :=
  box17503_13_gram2143_run0_eq

def box17503_13_gram2143 : Tree 11 := .close 1 0x8051
private theorem box17503_13_gram2143_checked : box17503_13_gram2143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2137_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2143_run (by decide +kernel)

def box17503_13_gram2137 : Tree 11 := .split 0 0x0 1 8 (176191523173517) box17503_13_gram2138 box17503_13_gram2143
private theorem box17503_13_gram2137_checked : box17503_13_gram2137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2135_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2137_run box17503_13_gram2137_left_eq box17503_13_gram2137_right_eq box17503_13_gram2138_checked box17503_13_gram2143_checked

def box17503_13_gram2135 : Tree 11 := .split 20 0x91a451a454a1a94191a451a4a18354a1a941a310519891a451a4a941a03191a8a18387a1a081a371 8 10 (-76457783358415) box17503_13_gram2136 box17503_13_gram2137
theorem box17503_13_gram2135_checked : box17503_13_gram2135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2087_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2135_run box17503_13_gram2135_left_eq box17503_13_gram2135_right_eq box17503_13_gram2136_checked box17503_13_gram2137_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
