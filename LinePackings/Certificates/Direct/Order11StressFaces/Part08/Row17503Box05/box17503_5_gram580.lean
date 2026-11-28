module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram579_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_5_gram580_run0 : Option (Grid 11) := box17503_5_gram580_run0Rows.map Grid.ofRows
private theorem box17503_5_gram580_run0_eq : (box17503_5_gram579_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_5_gram580_run0 := by decide +kernel

private theorem box17503_5_gram580_run : box17503_5_gram579_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_5_gram580_run0 :=
  box17503_5_gram580_run0_eq

private def box17503_5_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram580_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram580_left : Option (Grid 11) := box17503_5_gram580_leftRows.map Grid.ofRows
private theorem box17503_5_gram580_left_eq : splitChild? row17503Orientation.signs box17503_5_gram580_run0 0 0 1 8 (172069478299726) false = box17503_5_gram580_left := by decide +kernel

private def box17503_5_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram580_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram580_right : Option (Grid 11) := box17503_5_gram580_rightRows.map Grid.ofRows
private theorem box17503_5_gram580_right_eq : splitChild? row17503Orientation.signs box17503_5_gram580_run0 0 0 1 8 (172069478299726) true = box17503_5_gram580_right := by decide +kernel

private def box17503_5_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram580_left.bind (run row17503Orientation.signs 4 0x75a851a893818031))).map Grid.toRows)
private def box17503_5_gram581_run0 : Option (Grid 11) := box17503_5_gram581_run0Rows.map Grid.ofRows
private theorem box17503_5_gram581_run0_eq : (box17503_5_gram580_left.bind (run row17503Orientation.signs 4 0x75a851a893818031)) = box17503_5_gram581_run0 := by decide +kernel

private theorem box17503_5_gram581_run : box17503_5_gram580_left.bind (run row17503Orientation.signs 4 0x75a851a893818031) = box17503_5_gram581_run0 :=
  box17503_5_gram581_run0_eq

private def box17503_5_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram581_run0 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram581_left : Option (Grid 11) := box17503_5_gram581_leftRows.map Grid.ofRows
private theorem box17503_5_gram581_left_eq : splitChild? row17503Orientation.signs box17503_5_gram581_run0 0 0 1 10 (107421595418691) false = box17503_5_gram581_left := by decide +kernel

private def box17503_5_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram581_run0 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram581_right : Option (Grid 11) := box17503_5_gram581_rightRows.map Grid.ofRows
private theorem box17503_5_gram581_right_eq : splitChild? row17503Orientation.signs box17503_5_gram581_run0 0 0 1 10 (107421595418691) true = box17503_5_gram581_right := by decide +kernel

private def box17503_5_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram581_left.bind (run row17503Orientation.signs 2 0x75a184a1))).map Grid.toRows)
private def box17503_5_gram582_run0 : Option (Grid 11) := box17503_5_gram582_run0Rows.map Grid.ofRows
private theorem box17503_5_gram582_run0_eq : (box17503_5_gram581_left.bind (run row17503Orientation.signs 2 0x75a184a1)) = box17503_5_gram582_run0 := by decide +kernel

private theorem box17503_5_gram582_run : box17503_5_gram581_left.bind (run row17503Orientation.signs 2 0x75a184a1) = box17503_5_gram582_run0 :=
  box17503_5_gram582_run0_eq

private def box17503_5_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram582_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram582_left : Option (Grid 11) := box17503_5_gram582_leftRows.map Grid.ofRows
private theorem box17503_5_gram582_left_eq : splitChild? row17503Orientation.signs box17503_5_gram582_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram582_left := by decide +kernel

private def box17503_5_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram582_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram582_right : Option (Grid 11) := box17503_5_gram582_rightRows.map Grid.ofRows
private theorem box17503_5_gram582_right_eq : splitChild? row17503Orientation.signs box17503_5_gram582_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram582_right := by decide +kernel

private def box17503_5_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram582_left.bind (run row17503Orientation.signs 8 0x90a1a041403154a14381a941903153a891a851a8a28584a1a381a081))).map Grid.toRows)
private def box17503_5_gram583_run0 : Option (Grid 11) := box17503_5_gram583_run0Rows.map Grid.ofRows
private theorem box17503_5_gram583_run0_eq : (box17503_5_gram582_left.bind (run row17503Orientation.signs 8 0x90a1a041403154a14381a941903153a891a851a8a28584a1a381a081)) = box17503_5_gram583_run0 := by decide +kernel

private def box17503_5_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram583_run0.bind (run row17503Orientation.signs 6 0x90a1a041403154a14381a941))).map Grid.toRows)
private def box17503_5_gram583_run8 : Option (Grid 11) := box17503_5_gram583_run8Rows.map Grid.ofRows
private theorem box17503_5_gram583_run8_eq : (box17503_5_gram583_run0.bind (run row17503Orientation.signs 6 0x90a1a041403154a14381a941)) = box17503_5_gram583_run8 := by decide +kernel

private theorem box17503_5_gram583_run : box17503_5_gram582_left.bind (run row17503Orientation.signs 14 0x90a1a041403154a14381a941903153a891a851a8a28584a1a381a081) = box17503_5_gram583_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x90a1a041403154a14381a941903153a891a851a8a28584a1a381a081 box17503_5_gram583_run0_eq (box17503_5_gram583_run8_eq)

private def box17503_5_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram583_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram583_left : Option (Grid 11) := box17503_5_gram583_leftRows.map Grid.ofRows
private theorem box17503_5_gram583_left_eq : splitChild? row17503Orientation.signs box17503_5_gram583_run8 0 0 1 8 (159705755286427) false = box17503_5_gram583_left := by decide +kernel

private def box17503_5_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram583_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram583_right : Option (Grid 11) := box17503_5_gram583_rightRows.map Grid.ofRows
private theorem box17503_5_gram583_right_eq : splitChild? row17503Orientation.signs box17503_5_gram583_run8 0 0 1 8 (159705755286427) true = box17503_5_gram583_right := by decide +kernel

private def box17503_5_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram583_left.bind (run row17503Orientation.signs 8 0xa9329381a251a941918021305120321021a992765043905297a192a1a251725121a053a8927671839543504387a175a1a3817251a341a04171a497a175a174a154a1438140817451a25151a85198954384a193814381a08190818031))).map Grid.toRows)
private def box17503_5_gram584_run0 : Option (Grid 11) := box17503_5_gram584_run0Rows.map Grid.ofRows
private theorem box17503_5_gram584_run0_eq : (box17503_5_gram583_left.bind (run row17503Orientation.signs 8 0xa9329381a251a941918021305120321021a992765043905297a192a1a251725121a053a8927671839543504387a175a1a3817251a341a04171a497a175a174a154a1438140817451a25151a85198954384a193814381a08190818031)) = box17503_5_gram584_run0 := by decide +kernel

private def box17503_5_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram584_run0.bind (run row17503Orientation.signs 8 0xa9329381a251a941918021305120321021a992765043905297a192a1a251725121a053a8927671839543504387a175a1a3817251a341a04171a497a175a174a154a1438140817451a25151a8))).map Grid.toRows)
private def box17503_5_gram584_run8 : Option (Grid 11) := box17503_5_gram584_run8Rows.map Grid.ofRows
private theorem box17503_5_gram584_run8_eq : (box17503_5_gram584_run0.bind (run row17503Orientation.signs 8 0xa9329381a251a941918021305120321021a992765043905297a192a1a251725121a053a8927671839543504387a175a1a3817251a341a04171a497a175a174a154a1438140817451a25151a8)) = box17503_5_gram584_run8 := by decide +kernel

private def box17503_5_gram584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram584_run8.bind (run row17503Orientation.signs 8 0xa9329381a251a941918021305120321021a992765043905297a192a1a251725121a053a8927671839543504387a175a1a3817251a341a04171a497a1))).map Grid.toRows)
private def box17503_5_gram584_run16 : Option (Grid 11) := box17503_5_gram584_run16Rows.map Grid.ofRows
private theorem box17503_5_gram584_run16_eq : (box17503_5_gram584_run8.bind (run row17503Orientation.signs 8 0xa9329381a251a941918021305120321021a992765043905297a192a1a251725121a053a8927671839543504387a175a1a3817251a341a04171a497a1)) = box17503_5_gram584_run16 := by decide +kernel

private def box17503_5_gram584_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram584_run16.bind (run row17503Orientation.signs 8 0xa9329381a251a941918021305120321021a992765043905297a192a1a251725121a053a89276718395435043))).map Grid.toRows)
private def box17503_5_gram584_run24 : Option (Grid 11) := box17503_5_gram584_run24Rows.map Grid.ofRows
private theorem box17503_5_gram584_run24_eq : (box17503_5_gram584_run16.bind (run row17503Orientation.signs 8 0xa9329381a251a941918021305120321021a992765043905297a192a1a251725121a053a89276718395435043)) = box17503_5_gram584_run24 := by decide +kernel

private def box17503_5_gram584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram584_run24.bind (run row17503Orientation.signs 8 0xa9329381a251a941918021305120321021a992765043905297a192a1))).map Grid.toRows)
private def box17503_5_gram584_run32 : Option (Grid 11) := box17503_5_gram584_run32Rows.map Grid.ofRows
private theorem box17503_5_gram584_run32_eq : (box17503_5_gram584_run24.bind (run row17503Orientation.signs 8 0xa9329381a251a941918021305120321021a992765043905297a192a1)) = box17503_5_gram584_run32 := by decide +kernel

private def box17503_5_gram584_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram584_run32.bind (run row17503Orientation.signs 6 0xa9329381a251a94191802130))).map Grid.toRows)
private def box17503_5_gram584_run40 : Option (Grid 11) := box17503_5_gram584_run40Rows.map Grid.ofRows
private theorem box17503_5_gram584_run40_eq : (box17503_5_gram584_run32.bind (run row17503Orientation.signs 6 0xa9329381a251a94191802130)) = box17503_5_gram584_run40 := by decide +kernel

private theorem box17503_5_gram584_run : box17503_5_gram583_left.bind (run row17503Orientation.signs 46 0xa9329381a251a941918021305120321021a992765043905297a192a1a251725121a053a8927671839543504387a175a1a3817251a341a04171a497a175a174a154a1438140817451a25151a85198954384a193814381a08190818031) = box17503_5_gram584_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0xa9329381a251a941918021305120321021a992765043905297a192a1a251725121a053a8927671839543504387a175a1a3817251a341a04171a497a175a174a154a1438140817451a25151a85198954384a193814381a08190818031 box17503_5_gram584_run0_eq (run_from_eq row17503Orientation.signs 8 30 0xa9329381a251a941918021305120321021a992765043905297a192a1a251725121a053a8927671839543504387a175a1a3817251a341a04171a497a175a174a154a1438140817451a25151a8 box17503_5_gram584_run8_eq (run_from_eq row17503Orientation.signs 8 22 0xa9329381a251a941918021305120321021a992765043905297a192a1a251725121a053a8927671839543504387a175a1a3817251a341a04171a497a1 box17503_5_gram584_run16_eq (run_from_eq row17503Orientation.signs 8 14 0xa9329381a251a941918021305120321021a992765043905297a192a1a251725121a053a89276718395435043 box17503_5_gram584_run24_eq (run_from_eq row17503Orientation.signs 8 6 0xa9329381a251a941918021305120321021a992765043905297a192a1 box17503_5_gram584_run32_eq (box17503_5_gram584_run40_eq)))))

def box17503_5_gram584 : Tree 11 := .close 46 0xa9329381a251a941918021305120321021a992765043905297a192a1a251725121a053a8927671839543504387a175a1a3817251a341a04171a497a175a174a154a1438140817451a25151a85198954384a193814381a08190818031
private theorem box17503_5_gram584_checked : box17503_5_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram583_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram584_run (by decide +kernel)

private def box17503_5_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram583_right.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a251725121a0519871a47183954387a175a174a154a19381a941a341a041403153a891a851a8519871a4918474837183954387a184a140a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_5_gram585_run0 : Option (Grid 11) := box17503_5_gram585_run0Rows.map Grid.ofRows
private theorem box17503_5_gram585_run0_eq : (box17503_5_gram583_right.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a251725121a0519871a47183954387a175a174a154a19381a941a341a041403153a891a851a8519871a4918474837183954387a184a140a1a38193814381a08184318031)) = box17503_5_gram585_run0 := by decide +kernel

private def box17503_5_gram585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram585_run0.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a251725121a0519871a47183954387a175a174a154a19381a941a341a041403153a891a851a8519871a4918474837183954387a1))).map Grid.toRows)
private def box17503_5_gram585_run8 : Option (Grid 11) := box17503_5_gram585_run8Rows.map Grid.ofRows
private theorem box17503_5_gram585_run8_eq : (box17503_5_gram585_run0.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a251725121a0519871a47183954387a175a174a154a19381a941a341a041403153a891a851a8519871a4918474837183954387a1)) = box17503_5_gram585_run8 := by decide +kernel

private def box17503_5_gram585_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram585_run8.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a251725121a0519871a47183954387a175a174a154a19381a941a341a041403153a891a8))).map Grid.toRows)
private def box17503_5_gram585_run16 : Option (Grid 11) := box17503_5_gram585_run16Rows.map Grid.ofRows
private theorem box17503_5_gram585_run16_eq : (box17503_5_gram585_run8.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a251725121a0519871a47183954387a175a174a154a19381a941a341a041403153a891a8)) = box17503_5_gram585_run16 := by decide +kernel

private def box17503_5_gram585_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram585_run16.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a251725121a0519871a47183954387a175a174a1))).map Grid.toRows)
private def box17503_5_gram585_run24 : Option (Grid 11) := box17503_5_gram585_run24Rows.map Grid.ofRows
private theorem box17503_5_gram585_run24_eq : (box17503_5_gram585_run16.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a251725121a0519871a47183954387a175a174a1)) = box17503_5_gram585_run24 := by decide +kernel

private def box17503_5_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram585_run24.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a2517251))).map Grid.toRows)
private def box17503_5_gram585_run32 : Option (Grid 11) := box17503_5_gram585_run32Rows.map Grid.ofRows
private theorem box17503_5_gram585_run32_eq : (box17503_5_gram585_run24.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a2517251)) = box17503_5_gram585_run32 := by decide +kernel

private def box17503_5_gram585_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram585_run32.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a2103210))).map Grid.toRows)
private def box17503_5_gram585_run40 : Option (Grid 11) := box17503_5_gram585_run40Rows.map Grid.ofRows
private theorem box17503_5_gram585_run40_eq : (box17503_5_gram585_run32.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a2103210)) = box17503_5_gram585_run40 := by decide +kernel

private def box17503_5_gram585_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram585_run40.bind (run row17503Orientation.signs 2 0x93529532))).map Grid.toRows)
private def box17503_5_gram585_run48 : Option (Grid 11) := box17503_5_gram585_run48Rows.map Grid.ofRows
private theorem box17503_5_gram585_run48_eq : (box17503_5_gram585_run40.bind (run row17503Orientation.signs 2 0x93529532)) = box17503_5_gram585_run48 := by decide +kernel

private theorem box17503_5_gram585_run : box17503_5_gram583_right.bind (run row17503Orientation.signs 50 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a251725121a0519871a47183954387a175a174a154a19381a941a341a041403153a891a851a8519871a4918474837183954387a184a140a1a38193814381a08184318031) = box17503_5_gram585_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a251725121a0519871a47183954387a175a174a154a19381a941a341a041403153a891a851a8519871a4918474837183954387a184a140a1a38193814381a08184318031 box17503_5_gram585_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a251725121a0519871a47183954387a175a174a154a19381a941a341a041403153a891a851a8519871a4918474837183954387a1 box17503_5_gram585_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a251725121a0519871a47183954387a175a174a154a19381a941a341a041403153a891a8 box17503_5_gram585_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a251725121a0519871a47183954387a175a174a1 box17503_5_gram585_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a2517251 box17503_5_gram585_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x9352953292a1a2513251532121305120a2103210 box17503_5_gram585_run40_eq (box17503_5_gram585_run48_eq))))))

def box17503_5_gram585 : Tree 11 := .close 50 0x9352953292a1a2513251532121305120a210321032a921a953a89276504397a1a251725121a0519871a47183954387a175a174a154a19381a941a341a041403153a891a851a8519871a4918474837183954387a184a140a1a38193814381a08184318031
private theorem box17503_5_gram585_checked : box17503_5_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram583_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram585_run (by decide +kernel)

def box17503_5_gram583 : Tree 11 := .split 14 0x90a1a041403154a14381a941903153a891a851a8a28584a1a381a081 1 8 (159705755286427) box17503_5_gram584 box17503_5_gram585
private theorem box17503_5_gram583_checked : box17503_5_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram582_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram583_run box17503_5_gram583_left_eq box17503_5_gram583_right_eq box17503_5_gram584_checked box17503_5_gram585_checked

private def box17503_5_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram582_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_5_gram586_run0 : Option (Grid 11) := box17503_5_gram586_run0Rows.map Grid.ofRows
private theorem box17503_5_gram586_run0_eq : (box17503_5_gram582_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_5_gram586_run0 := by decide +kernel

private theorem box17503_5_gram586_run : box17503_5_gram582_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_5_gram586_run0 :=
  box17503_5_gram586_run0_eq

private def box17503_5_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram586_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram586_left : Option (Grid 11) := box17503_5_gram586_leftRows.map Grid.ofRows
private theorem box17503_5_gram586_left_eq : splitChild? row17503Orientation.signs box17503_5_gram586_run0 0 0 1 8 (159705755286427) false = box17503_5_gram586_left := by decide +kernel

private def box17503_5_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram586_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram586_right : Option (Grid 11) := box17503_5_gram586_rightRows.map Grid.ofRows
private theorem box17503_5_gram586_right_eq : splitChild? row17503Orientation.signs box17503_5_gram586_run0 0 0 1 8 (159705755286427) true = box17503_5_gram586_right := by decide +kernel

private def box17503_5_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram586_left.bind (run row17503Orientation.signs 8 0xa291a25121305120321021a932a89276a28597a1725182a0a980215075a851a850a8518771a49084904387a140a174814381a081918487a3a083908384a1a38193818031))).map Grid.toRows)
private def box17503_5_gram587_run0 : Option (Grid 11) := box17503_5_gram587_run0Rows.map Grid.ofRows
private theorem box17503_5_gram587_run0_eq : (box17503_5_gram586_left.bind (run row17503Orientation.signs 8 0xa291a25121305120321021a932a89276a28597a1725182a0a980215075a851a850a8518771a49084904387a140a174814381a081918487a3a083908384a1a38193818031)) = box17503_5_gram587_run0 := by decide +kernel

private def box17503_5_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram587_run0.bind (run row17503Orientation.signs 8 0xa291a25121305120321021a932a89276a28597a1725182a0a980215075a851a850a8518771a49084904387a140a174814381a081))).map Grid.toRows)
private def box17503_5_gram587_run8 : Option (Grid 11) := box17503_5_gram587_run8Rows.map Grid.ofRows
private theorem box17503_5_gram587_run8_eq : (box17503_5_gram587_run0.bind (run row17503Orientation.signs 8 0xa291a25121305120321021a932a89276a28597a1725182a0a980215075a851a850a8518771a49084904387a140a174814381a081)) = box17503_5_gram587_run8 := by decide +kernel

private def box17503_5_gram587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram587_run8.bind (run row17503Orientation.signs 8 0xa291a25121305120321021a932a89276a28597a1725182a0a980215075a851a850a85187))).map Grid.toRows)
private def box17503_5_gram587_run16 : Option (Grid 11) := box17503_5_gram587_run16Rows.map Grid.ofRows
private theorem box17503_5_gram587_run16_eq : (box17503_5_gram587_run8.bind (run row17503Orientation.signs 8 0xa291a25121305120321021a932a89276a28597a1725182a0a980215075a851a850a85187)) = box17503_5_gram587_run16 := by decide +kernel

private def box17503_5_gram587_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram587_run16.bind (run row17503Orientation.signs 8 0xa291a25121305120321021a932a89276a28597a1))).map Grid.toRows)
private def box17503_5_gram587_run24 : Option (Grid 11) := box17503_5_gram587_run24Rows.map Grid.ofRows
private theorem box17503_5_gram587_run24_eq : (box17503_5_gram587_run16.bind (run row17503Orientation.signs 8 0xa291a25121305120321021a932a89276a28597a1)) = box17503_5_gram587_run24 := by decide +kernel

private def box17503_5_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram587_run24.bind (run row17503Orientation.signs 2 0xa291a251))).map Grid.toRows)
private def box17503_5_gram587_run32 : Option (Grid 11) := box17503_5_gram587_run32Rows.map Grid.ofRows
private theorem box17503_5_gram587_run32_eq : (box17503_5_gram587_run24.bind (run row17503Orientation.signs 2 0xa291a251)) = box17503_5_gram587_run32 := by decide +kernel

private theorem box17503_5_gram587_run : box17503_5_gram586_left.bind (run row17503Orientation.signs 34 0xa291a25121305120321021a932a89276a28597a1725182a0a980215075a851a850a8518771a49084904387a140a174814381a081918487a3a083908384a1a38193818031) = box17503_5_gram587_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa291a25121305120321021a932a89276a28597a1725182a0a980215075a851a850a8518771a49084904387a140a174814381a081918487a3a083908384a1a38193818031 box17503_5_gram587_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa291a25121305120321021a932a89276a28597a1725182a0a980215075a851a850a8518771a49084904387a140a174814381a081 box17503_5_gram587_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa291a25121305120321021a932a89276a28597a1725182a0a980215075a851a850a85187 box17503_5_gram587_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa291a25121305120321021a932a89276a28597a1 box17503_5_gram587_run24_eq (box17503_5_gram587_run32_eq))))

def box17503_5_gram587 : Tree 11 := .close 34 0xa291a25121305120321021a932a89276a28597a1725182a0a980215075a851a850a8518771a49084904387a140a174814381a081918487a3a083908384a1a38193818031
private theorem box17503_5_gram587_checked : box17503_5_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram586_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram587_run (by decide +kernel)

private def box17503_5_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram586_right.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a98571a49543504375a174a154a19081a251a041403151a8519874539543904354a190a193814381a9419041a031403153a891a851a884a1a3814381a08184318031))).map Grid.toRows)
private def box17503_5_gram588_run0 : Option (Grid 11) := box17503_5_gram588_run0Rows.map Grid.ofRows
private theorem box17503_5_gram588_run0_eq : (box17503_5_gram586_right.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a98571a49543504375a174a154a19081a251a041403151a8519874539543904354a190a193814381a9419041a031403153a891a851a884a1a3814381a08184318031)) = box17503_5_gram588_run0 := by decide +kernel

private def box17503_5_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram588_run0.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a98571a49543504375a174a154a19081a251a041403151a8519874539543904354a190a193814381a9419041a031403153a8))).map Grid.toRows)
private def box17503_5_gram588_run8 : Option (Grid 11) := box17503_5_gram588_run8Rows.map Grid.ofRows
private theorem box17503_5_gram588_run8_eq : (box17503_5_gram588_run0.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a98571a49543504375a174a154a19081a251a041403151a8519874539543904354a190a193814381a9419041a031403153a8)) = box17503_5_gram588_run8 := by decide +kernel

private def box17503_5_gram588_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram588_run8.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a98571a49543504375a174a154a19081a251a041403151a8519874539543904354a1))).map Grid.toRows)
private def box17503_5_gram588_run16 : Option (Grid 11) := box17503_5_gram588_run16Rows.map Grid.ofRows
private theorem box17503_5_gram588_run16_eq : (box17503_5_gram588_run8.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a98571a49543504375a174a154a19081a251a041403151a8519874539543904354a1)) = box17503_5_gram588_run16 := by decide +kernel

private def box17503_5_gram588_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram588_run16.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a98571a49543504375a174a154a19081a251))).map Grid.toRows)
private def box17503_5_gram588_run24 : Option (Grid 11) := box17503_5_gram588_run24Rows.map Grid.ofRows
private theorem box17503_5_gram588_run24_eq : (box17503_5_gram588_run16.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a98571a49543504375a174a154a19081a251)) = box17503_5_gram588_run24 := by decide +kernel

private def box17503_5_gram588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram588_run24.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a985))).map Grid.toRows)
private def box17503_5_gram588_run32 : Option (Grid 11) := box17503_5_gram588_run32Rows.map Grid.ofRows
private theorem box17503_5_gram588_run32_eq : (box17503_5_gram588_run24.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a985)) = box17503_5_gram588_run32 := by decide +kernel

private def box17503_5_gram588_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram588_run32.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a49543))).map Grid.toRows)
private def box17503_5_gram588_run40 : Option (Grid 11) := box17503_5_gram588_run40Rows.map Grid.ofRows
private theorem box17503_5_gram588_run40_eq : (box17503_5_gram588_run32.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a49543)) = box17503_5_gram588_run40 := by decide +kernel

private def box17503_5_gram588_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram588_run40.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a251))).map Grid.toRows)
private def box17503_5_gram588_run48 : Option (Grid 11) := box17503_5_gram588_run48Rows.map Grid.ofRows
private theorem box17503_5_gram588_run48_eq : (box17503_5_gram588_run40.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a251)) = box17503_5_gram588_run48 := by decide +kernel

private def box17503_5_gram588_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram588_run48.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381))).map Grid.toRows)
private def box17503_5_gram588_run56 : Option (Grid 11) := box17503_5_gram588_run56Rows.map Grid.ofRows
private theorem box17503_5_gram588_run56_eq : (box17503_5_gram588_run48.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381)) = box17503_5_gram588_run56 := by decide +kernel

private def box17503_5_gram588_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram588_run56.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a0))).map Grid.toRows)
private def box17503_5_gram588_run64 : Option (Grid 11) := box17503_5_gram588_run64Rows.map Grid.ofRows
private theorem box17503_5_gram588_run64_eq : (box17503_5_gram588_run56.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a0)) = box17503_5_gram588_run64 := by decide +kernel

private def box17503_5_gram588_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram588_run64.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a9519842969276))).map Grid.toRows)
private def box17503_5_gram588_run72 : Option (Grid 11) := box17503_5_gram588_run72Rows.map Grid.ofRows
private theorem box17503_5_gram588_run72_eq : (box17503_5_gram588_run64.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251425191802130321021a9519842969276)) = box17503_5_gram588_run72 := by decide +kernel

private def box17503_5_gram588_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram588_run72.bind (run row17503Orientation.signs 6 0x42934253924342a19381a251))).map Grid.toRows)
private def box17503_5_gram588_run80 : Option (Grid 11) := box17503_5_gram588_run80Rows.map Grid.ofRows
private theorem box17503_5_gram588_run80_eq : (box17503_5_gram588_run72.bind (run row17503Orientation.signs 6 0x42934253924342a19381a251)) = box17503_5_gram588_run80 := by decide +kernel

private theorem box17503_5_gram588_run : box17503_5_gram586_right.bind (run row17503Orientation.signs 86 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a98571a49543504375a174a154a19081a251a041403151a8519874539543904354a190a193814381a9419041a031403153a891a851a884a1a3814381a08184318031) = box17503_5_gram588_run80 :=
  run_from_eq row17503Orientation.signs 8 78 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a98571a49543504375a174a154a19081a251a041403151a8519874539543904354a190a193814381a9419041a031403153a891a851a884a1a3814381a08184318031 box17503_5_gram588_run0_eq (run_from_eq row17503Orientation.signs 8 70 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a98571a49543504375a174a154a19081a251a041403151a8519874539543904354a190a193814381a9419041a031403153a8 box17503_5_gram588_run8_eq (run_from_eq row17503Orientation.signs 8 62 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a98571a49543504375a174a154a19081a251a041403151a8519874539543904354a1 box17503_5_gram588_run16_eq (run_from_eq row17503Orientation.signs 8 54 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a98571a49543504375a174a154a19081a251 box17503_5_gram588_run24_eq (run_from_eq row17503Orientation.signs 8 46 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a985 box17503_5_gram588_run32_eq (run_from_eq row17503Orientation.signs 8 38 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a49543 box17503_5_gram588_run40_eq (run_from_eq row17503Orientation.signs 8 30 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a251 box17503_5_gram588_run48_eq (run_from_eq row17503Orientation.signs 8 22 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381 box17503_5_gram588_run56_eq (run_from_eq row17503Orientation.signs 8 14 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a0 box17503_5_gram588_run64_eq (run_from_eq row17503Orientation.signs 8 6 0x42934253924342a19381a251425191802130321021a9519842969276 box17503_5_gram588_run72_eq (box17503_5_gram588_run80_eq))))))))))

def box17503_5_gram588 : Tree 11 := .close 86 0x42934253924342a19381a251425191802130321021a95198429692769543905292a19381a2517251a94121a09180519892769543905254a192a19381a251a94121a09180905297a192a1a2517251a94121a0519864a7927691a4954397a174a19381a251725121a091a8a98571a49543504375a174a154a19081a251a041403151a8519874539543904354a190a193814381a9419041a031403153a891a851a884a1a3814381a08184318031
private theorem box17503_5_gram588_checked : box17503_5_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram586_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram588_run (by decide +kernel)

def box17503_5_gram586 : Tree 11 := .split 1 0x91a8 1 8 (159705755286427) box17503_5_gram587 box17503_5_gram588
private theorem box17503_5_gram586_checked : box17503_5_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram582_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram586_run box17503_5_gram586_left_eq box17503_5_gram586_right_eq box17503_5_gram587_checked box17503_5_gram588_checked

def box17503_5_gram582 : Tree 11 := .split 2 0x75a184a1 8 10 (-132957403678016) box17503_5_gram583 box17503_5_gram586
private theorem box17503_5_gram582_checked : box17503_5_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram581_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram582_run box17503_5_gram582_left_eq box17503_5_gram582_right_eq box17503_5_gram583_checked box17503_5_gram586_checked

private def box17503_5_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram581_right.bind (run row17503Orientation.signs 8 0x4381903175a891a891a451a487a184a1a081))).map Grid.toRows)
private def box17503_5_gram589_run0 : Option (Grid 11) := box17503_5_gram589_run0Rows.map Grid.ofRows
private theorem box17503_5_gram589_run0_eq : (box17503_5_gram581_right.bind (run row17503Orientation.signs 8 0x4381903175a891a891a451a487a184a1a081)) = box17503_5_gram589_run0 := by decide +kernel

private def box17503_5_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram589_run0.bind (run row17503Orientation.signs 1 0x4381))).map Grid.toRows)
private def box17503_5_gram589_run8 : Option (Grid 11) := box17503_5_gram589_run8Rows.map Grid.ofRows
private theorem box17503_5_gram589_run8_eq : (box17503_5_gram589_run0.bind (run row17503Orientation.signs 1 0x4381)) = box17503_5_gram589_run8 := by decide +kernel

private theorem box17503_5_gram589_run : box17503_5_gram581_right.bind (run row17503Orientation.signs 9 0x4381903175a891a891a451a487a184a1a081) = box17503_5_gram589_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x4381903175a891a891a451a487a184a1a081 box17503_5_gram589_run0_eq (box17503_5_gram589_run8_eq)

private def box17503_5_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram589_run8 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram589_left : Option (Grid 11) := box17503_5_gram589_leftRows.map Grid.ofRows
private theorem box17503_5_gram589_left_eq : splitChild? row17503Orientation.signs box17503_5_gram589_run8 0 0 8 10 (-132957403678016) false = box17503_5_gram589_left := by decide +kernel

private def box17503_5_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram589_run8 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram589_right : Option (Grid 11) := box17503_5_gram589_rightRows.map Grid.ofRows
private theorem box17503_5_gram589_right_eq : splitChild? row17503Orientation.signs box17503_5_gram589_run8 0 0 8 10 (-132957403678016) true = box17503_5_gram589_right := by decide +kernel

private def box17503_5_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram589_left.bind (run row17503Orientation.signs 8 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a797a175a174a195a8519861947183954387a154a1403164a950a8519871a49543504374a154a193814381a941903153a891a851a8748387a184a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram590_run0 : Option (Grid 11) := box17503_5_gram590_run0Rows.map Grid.ofRows
private theorem box17503_5_gram590_run0_eq : (box17503_5_gram589_left.bind (run row17503Orientation.signs 8 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a797a175a174a195a8519861947183954387a154a1403164a950a8519871a49543504374a154a193814381a941903153a891a851a8748387a184a140a1a381a081)) = box17503_5_gram590_run0 := by decide +kernel

private def box17503_5_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram590_run0.bind (run row17503Orientation.signs 8 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a797a175a174a195a8519861947183954387a154a1403164a950a8519871a49543504374a154a193814381a941903153a8))).map Grid.toRows)
private def box17503_5_gram590_run8 : Option (Grid 11) := box17503_5_gram590_run8Rows.map Grid.ofRows
private theorem box17503_5_gram590_run8_eq : (box17503_5_gram590_run0.bind (run row17503Orientation.signs 8 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a797a175a174a195a8519861947183954387a154a1403164a950a8519871a49543504374a154a193814381a941903153a8)) = box17503_5_gram590_run8 := by decide +kernel

private def box17503_5_gram590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram590_run8.bind (run row17503Orientation.signs 8 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a797a175a174a195a8519861947183954387a154a1403164a950a8519871a49543))).map Grid.toRows)
private def box17503_5_gram590_run16 : Option (Grid 11) := box17503_5_gram590_run16Rows.map Grid.ofRows
private theorem box17503_5_gram590_run16_eq : (box17503_5_gram590_run8.bind (run row17503Orientation.signs 8 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a797a175a174a195a8519861947183954387a154a1403164a950a8519871a49543)) = box17503_5_gram590_run16 := by decide +kernel

private def box17503_5_gram590_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram590_run16.bind (run row17503Orientation.signs 8 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a797a175a174a195a85198619471839543))).map Grid.toRows)
private def box17503_5_gram590_run24 : Option (Grid 11) := box17503_5_gram590_run24Rows.map Grid.ofRows
private theorem box17503_5_gram590_run24_eq : (box17503_5_gram590_run16.bind (run row17503Orientation.signs 8 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a797a175a174a195a85198619471839543)) = box17503_5_gram590_run24 := by decide +kernel

private def box17503_5_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram590_run24.bind (run row17503Orientation.signs 8 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a7))).map Grid.toRows)
private def box17503_5_gram590_run32 : Option (Grid 11) := box17503_5_gram590_run32Rows.map Grid.ofRows
private theorem box17503_5_gram590_run32_eq : (box17503_5_gram590_run24.bind (run row17503Orientation.signs 8 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a7)) = box17503_5_gram590_run32 := by decide +kernel

private def box17503_5_gram590_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram590_run32.bind (run row17503Orientation.signs 8 0x6320631032102176619461526052657164805098619490626052657172516480612092766194))).map Grid.toRows)
private def box17503_5_gram590_run40 : Option (Grid 11) := box17503_5_gram590_run40Rows.map Grid.ofRows
private theorem box17503_5_gram590_run40_eq : (box17503_5_gram590_run32.bind (run row17503Orientation.signs 8 0x6320631032102176619461526052657164805098619490626052657172516480612092766194)) = box17503_5_gram590_run40 := by decide +kernel

private def box17503_5_gram590_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram590_run40.bind (run row17503Orientation.signs 8 0x63206310321021766194615260526571648050986194))).map Grid.toRows)
private def box17503_5_gram590_run48 : Option (Grid 11) := box17503_5_gram590_run48Rows.map Grid.ofRows
private theorem box17503_5_gram590_run48_eq : (box17503_5_gram590_run40.bind (run row17503Orientation.signs 8 0x63206310321021766194615260526571648050986194)) = box17503_5_gram590_run48 := by decide +kernel

private def box17503_5_gram590_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram590_run48.bind (run row17503Orientation.signs 3 0x632063103210))).map Grid.toRows)
private def box17503_5_gram590_run56 : Option (Grid 11) := box17503_5_gram590_run56Rows.map Grid.ofRows
private theorem box17503_5_gram590_run56_eq : (box17503_5_gram590_run48.bind (run row17503Orientation.signs 3 0x632063103210)) = box17503_5_gram590_run56 := by decide +kernel

private theorem box17503_5_gram590_run : box17503_5_gram589_left.bind (run row17503Orientation.signs 59 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a797a175a174a195a8519861947183954387a154a1403164a950a8519871a49543504374a154a193814381a941903153a891a851a8748387a184a140a1a381a081) = box17503_5_gram590_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a797a175a174a195a8519861947183954387a154a1403164a950a8519871a49543504374a154a193814381a941903153a891a851a8748387a184a140a1a381a081 box17503_5_gram590_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a797a175a174a195a8519861947183954387a154a1403164a950a8519871a49543504374a154a193814381a941903153a8 box17503_5_gram590_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a797a175a174a195a8519861947183954387a154a1403164a950a8519871a49543 box17503_5_gram590_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a797a175a174a195a85198619471839543 box17503_5_gram590_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a7 box17503_5_gram590_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x6320631032102176619461526052657164805098619490626052657172516480612092766194 box17503_5_gram590_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x63206310321021766194615260526571648050986194 box17503_5_gram590_run48_eq (box17503_5_gram590_run56_eq)))))))

def box17503_5_gram590 : Tree 11 := .close 59 0x63206310321021766194615260526571648050986194906260526571725164806120927661945043605275a154a165717251519864a797a175a174a195a8519861947183954387a154a1403164a950a8519871a49543504374a154a193814381a941903153a891a851a8748387a184a140a1a381a081
private theorem box17503_5_gram590_checked : box17503_5_gram590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram589_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram590_run (by decide +kernel)

private def box17503_5_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram589_right.bind (run row17503Orientation.signs 6 0x54a190a1a94153a851a8a381))).map Grid.toRows)
private def box17503_5_gram591_run0 : Option (Grid 11) := box17503_5_gram591_run0Rows.map Grid.ofRows
private theorem box17503_5_gram591_run0_eq : (box17503_5_gram589_right.bind (run row17503Orientation.signs 6 0x54a190a1a94153a851a8a381)) = box17503_5_gram591_run0 := by decide +kernel

private theorem box17503_5_gram591_run : box17503_5_gram589_right.bind (run row17503Orientation.signs 6 0x54a190a1a94153a851a8a381) = box17503_5_gram591_run0 :=
  box17503_5_gram591_run0_eq

private def box17503_5_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram591_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram591_left : Option (Grid 11) := box17503_5_gram591_leftRows.map Grid.ofRows
private theorem box17503_5_gram591_left_eq : splitChild? row17503Orientation.signs box17503_5_gram591_run0 0 0 1 8 (159705755286427) false = box17503_5_gram591_left := by decide +kernel

private def box17503_5_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram591_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram591_right : Option (Grid 11) := box17503_5_gram591_rightRows.map Grid.ofRows
private theorem box17503_5_gram591_right_eq : splitChild? row17503Orientation.signs box17503_5_gram591_run0 0 0 1 8 (159705755286427) true = box17503_5_gram591_right := by decide +kernel

private def box17503_5_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram591_left.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a190817251a9413210927691a4718397a187a175a172514251215091a8a98571a49543504375a174a154a1438140817451a25153a851a85198954384a1a38193818031))).map Grid.toRows)
private def box17503_5_gram592_run0 : Option (Grid 11) := box17503_5_gram592_run0Rows.map Grid.ofRows
private theorem box17503_5_gram592_run0_eq : (box17503_5_gram591_left.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a190817251a9413210927691a4718397a187a175a172514251215091a8a98571a49543504375a174a154a1438140817451a25153a851a85198954384a1a38193818031)) = box17503_5_gram592_run0 := by decide +kernel

private def box17503_5_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram592_run0.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a190817251a9413210927691a4718397a187a175a172514251215091a8a98571a49543504375a174a154a1438140817451a251))).map Grid.toRows)
private def box17503_5_gram592_run8 : Option (Grid 11) := box17503_5_gram592_run8Rows.map Grid.ofRows
private theorem box17503_5_gram592_run8_eq : (box17503_5_gram592_run0.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a190817251a9413210927691a4718397a187a175a172514251215091a8a98571a49543504375a174a154a1438140817451a251)) = box17503_5_gram592_run8 := by decide +kernel

private def box17503_5_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram592_run8.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a190817251a9413210927691a4718397a187a175a172514251215091a8a98571a49543))).map Grid.toRows)
private def box17503_5_gram592_run16 : Option (Grid 11) := box17503_5_gram592_run16Rows.map Grid.ofRows
private theorem box17503_5_gram592_run16_eq : (box17503_5_gram592_run8.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a190817251a9413210927691a4718397a187a175a172514251215091a8a98571a49543)) = box17503_5_gram592_run16 := by decide +kernel

private def box17503_5_gram592_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram592_run16.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a190817251a9413210927691a4718397a187a1))).map Grid.toRows)
private def box17503_5_gram592_run24 : Option (Grid 11) := box17503_5_gram592_run24Rows.map Grid.ofRows
private theorem box17503_5_gram592_run24_eq : (box17503_5_gram592_run16.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a190817251a9413210927691a4718397a187a1)) = box17503_5_gram592_run24 := by decide +kernel

private def box17503_5_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram592_run24.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a19081))).map Grid.toRows)
private def box17503_5_gram592_run32 : Option (Grid 11) := box17503_5_gram592_run32Rows.map Grid.ofRows
private theorem box17503_5_gram592_run32_eq : (box17503_5_gram592_run24.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a19081)) = box17503_5_gram592_run32 := by decide +kernel

private def box17503_5_gram592_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram592_run32.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a79276))).map Grid.toRows)
private def box17503_5_gram592_run40 : Option (Grid 11) := box17503_5_gram592_run40Rows.map Grid.ofRows
private theorem box17503_5_gram592_run40_eq : (box17503_5_gram592_run32.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a79276)) = box17503_5_gram592_run40 := by decide +kernel

private def box17503_5_gram592_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram592_run40.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a193817251a941918021405198429692767183))).map Grid.toRows)
private def box17503_5_gram592_run48 : Option (Grid 11) := box17503_5_gram592_run48Rows.map Grid.ofRows
private theorem box17503_5_gram592_run48_eq : (box17503_5_gram592_run40.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a193817251a941918021405198429692767183)) = box17503_5_gram592_run48 := by decide +kernel

private def box17503_5_gram592_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram592_run48.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a19381))).map Grid.toRows)
private def box17503_5_gram592_run56 : Option (Grid 11) := box17503_5_gram592_run56Rows.map Grid.ofRows
private theorem box17503_5_gram592_run56_eq : (box17503_5_gram592_run48.bind (run row17503Orientation.signs 8 0x321021a99276a28532949243824397a19381)) = box17503_5_gram592_run56 := by decide +kernel

private def box17503_5_gram592_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram592_run56.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_5_gram592_run64 : Option (Grid 11) := box17503_5_gram592_run64Rows.map Grid.ofRows
private theorem box17503_5_gram592_run64_eq : (box17503_5_gram592_run56.bind (run row17503Orientation.signs 1 0x3210)) = box17503_5_gram592_run64 := by decide +kernel

private theorem box17503_5_gram592_run : box17503_5_gram591_left.bind (run row17503Orientation.signs 65 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a190817251a9413210927691a4718397a187a175a172514251215091a8a98571a49543504375a174a154a1438140817451a25153a851a85198954384a1a38193818031) = box17503_5_gram592_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a190817251a9413210927691a4718397a187a175a172514251215091a8a98571a49543504375a174a154a1438140817451a25153a851a85198954384a1a38193818031 box17503_5_gram592_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a190817251a9413210927691a4718397a187a175a172514251215091a8a98571a49543504375a174a154a1438140817451a251 box17503_5_gram592_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a190817251a9413210927691a4718397a187a175a172514251215091a8a98571a49543 box17503_5_gram592_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a190817251a9413210927691a4718397a187a1 box17503_5_gram592_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a19081 box17503_5_gram592_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a79276 box17503_5_gram592_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a99276a28532949243824397a193817251a941918021405198429692767183 box17503_5_gram592_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a99276a28532949243824397a19381 box17503_5_gram592_run56_eq (box17503_5_gram592_run64_eq))))))))

def box17503_5_gram592 : Tree 11 := .close 65 0x321021a99276a28532949243824397a193817251a941918021405198429692767183905292a17251a9414280918064a7927687a54253905297a175a174a192a190817251a9413210927691a4718397a187a175a172514251215091a8a98571a49543504375a174a154a1438140817451a25153a851a85198954384a1a38193818031
private theorem box17503_5_gram592_checked : box17503_5_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram591_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram592_run (by decide +kernel)

private def box17503_5_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram591_right.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150519861947183504387a175a154a1403164a995a891a85198a98571a4954374a154a1938143817451a94153a891a851a8718387a184a140a1a381a08184318031))).map Grid.toRows)
private def box17503_5_gram593_run0 : Option (Grid 11) := box17503_5_gram593_run0Rows.map Grid.ofRows
private theorem box17503_5_gram593_run0_eq : (box17503_5_gram591_right.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150519861947183504387a175a154a1403164a995a891a85198a98571a4954374a154a1938143817451a94153a891a851a8718387a184a140a1a381a08184318031)) = box17503_5_gram593_run0 := by decide +kernel

private def box17503_5_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram593_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150519861947183504387a175a154a1403164a995a891a85198a98571a4954374a154a1938143817451a94153a891a851a8))).map Grid.toRows)
private def box17503_5_gram593_run8 : Option (Grid 11) := box17503_5_gram593_run8Rows.map Grid.ofRows
private theorem box17503_5_gram593_run8_eq : (box17503_5_gram593_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150519861947183504387a175a154a1403164a995a891a85198a98571a4954374a154a1938143817451a94153a891a851a8)) = box17503_5_gram593_run8 := by decide +kernel

private def box17503_5_gram593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram593_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150519861947183504387a175a154a1403164a995a891a85198a98571a4954374a1))).map Grid.toRows)
private def box17503_5_gram593_run16 : Option (Grid 11) := box17503_5_gram593_run16Rows.map Grid.ofRows
private theorem box17503_5_gram593_run16_eq : (box17503_5_gram593_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150519861947183504387a175a154a1403164a995a891a85198a98571a4954374a1)) = box17503_5_gram593_run16 := by decide +kernel

private def box17503_5_gram593_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram593_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150519861947183504387a175a154a14031))).map Grid.toRows)
private def box17503_5_gram593_run24 : Option (Grid 11) := box17503_5_gram593_run24Rows.map Grid.ofRows
private theorem box17503_5_gram593_run24_eq : (box17503_5_gram593_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150519861947183504387a175a154a14031)) = box17503_5_gram593_run24 := by decide +kernel

private def box17503_5_gram593_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram593_run24.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150))).map Grid.toRows)
private def box17503_5_gram593_run32 : Option (Grid 11) := box17503_5_gram593_run32Rows.map Grid.ofRows
private theorem box17503_5_gram593_run32_eq : (box17503_5_gram593_run24.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150)) = box17503_5_gram593_run32 := by decide +kernel

private def box17503_5_gram593_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram593_run32.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a992769076605297a1))).map Grid.toRows)
private def box17503_5_gram593_run40 : Option (Grid 11) := box17503_5_gram593_run40Rows.map Grid.ofRows
private theorem box17503_5_gram593_run40_eq : (box17503_5_gram593_run32.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a992769076605297a1)) = box17503_5_gram593_run40 := by decide +kernel

private def box17503_5_gram593_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram593_run40.bind (run row17503Orientation.signs 4 0xa941a92191802130))).map Grid.toRows)
private def box17503_5_gram593_run48 : Option (Grid 11) := box17503_5_gram593_run48Rows.map Grid.ofRows
private theorem box17503_5_gram593_run48_eq : (box17503_5_gram593_run40.bind (run row17503Orientation.signs 4 0xa941a92191802130)) = box17503_5_gram593_run48 := by decide +kernel

private theorem box17503_5_gram593_run : box17503_5_gram591_right.bind (run row17503Orientation.signs 52 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150519861947183504387a175a154a1403164a995a891a85198a98571a4954374a154a1938143817451a94153a891a851a8718387a184a140a1a381a08184318031) = box17503_5_gram593_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150519861947183504387a175a154a1403164a995a891a85198a98571a4954374a154a1938143817451a94153a891a851a8718387a184a140a1a381a08184318031 box17503_5_gram593_run0_eq (run_from_eq row17503Orientation.signs 8 36 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150519861947183504387a175a154a1403164a995a891a85198a98571a4954374a154a1938143817451a94153a891a851a8 box17503_5_gram593_run8_eq (run_from_eq row17503Orientation.signs 8 28 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150519861947183504387a175a154a1403164a995a891a85198a98571a4954374a1 box17503_5_gram593_run16_eq (run_from_eq row17503Orientation.signs 8 20 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150519861947183504387a175a154a14031 box17503_5_gram593_run24_eq (run_from_eq row17503Orientation.signs 8 12 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150 box17503_5_gram593_run32_eq (run_from_eq row17503Orientation.signs 8 4 0xa941a92191802130a210321032a921a992769076605297a1 box17503_5_gram593_run40_eq (box17503_5_gram593_run48_eq))))))

def box17503_5_gram593 : Tree 11 := .close 52 0xa941a92191802130a210321032a921a992769076605297a170a1978190816571a2517251a9412150519861947183504387a175a154a1403164a995a891a85198a98571a4954374a154a1938143817451a94153a891a851a8718387a184a140a1a381a08184318031
private theorem box17503_5_gram593_checked : box17503_5_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram591_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram593_run (by decide +kernel)

def box17503_5_gram591 : Tree 11 := .split 6 0x54a190a1a94153a851a8a381 1 8 (159705755286427) box17503_5_gram592 box17503_5_gram593
private theorem box17503_5_gram591_checked : box17503_5_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram589_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram591_run box17503_5_gram591_left_eq box17503_5_gram591_right_eq box17503_5_gram592_checked box17503_5_gram593_checked

def box17503_5_gram589 : Tree 11 := .split 9 0x4381903175a891a891a451a487a184a1a081 8 10 (-132957403678016) box17503_5_gram590 box17503_5_gram591
private theorem box17503_5_gram589_checked : box17503_5_gram589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram581_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram589_run box17503_5_gram589_left_eq box17503_5_gram589_right_eq box17503_5_gram590_checked box17503_5_gram591_checked

def box17503_5_gram581 : Tree 11 := .split 4 0x75a851a893818031 1 10 (107421595418691) box17503_5_gram582 box17503_5_gram589
private theorem box17503_5_gram581_checked : box17503_5_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram580_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram581_run box17503_5_gram581_left_eq box17503_5_gram581_right_eq box17503_5_gram582_checked box17503_5_gram589_checked

private def box17503_5_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram580_right.bind (run row17503Orientation.signs 5 0x75a851a8a08184318031))).map Grid.toRows)
private def box17503_5_gram594_run0 : Option (Grid 11) := box17503_5_gram594_run0Rows.map Grid.ofRows
private theorem box17503_5_gram594_run0_eq : (box17503_5_gram580_right.bind (run row17503Orientation.signs 5 0x75a851a8a08184318031)) = box17503_5_gram594_run0 := by decide +kernel

private theorem box17503_5_gram594_run : box17503_5_gram580_right.bind (run row17503Orientation.signs 5 0x75a851a8a08184318031) = box17503_5_gram594_run0 :=
  box17503_5_gram594_run0_eq

private def box17503_5_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram594_run0 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram594_left : Option (Grid 11) := box17503_5_gram594_leftRows.map Grid.ofRows
private theorem box17503_5_gram594_left_eq : splitChild? row17503Orientation.signs box17503_5_gram594_run0 0 0 1 10 (107421595418691) false = box17503_5_gram594_left := by decide +kernel

private def box17503_5_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram594_run0 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram594_right : Option (Grid 11) := box17503_5_gram594_rightRows.map Grid.ofRows
private theorem box17503_5_gram594_right_eq : splitChild? row17503Orientation.signs box17503_5_gram594_run0 0 0 1 10 (107421595418691) true = box17503_5_gram594_right := by decide +kernel

private def box17503_5_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram594_left.bind (run row17503Orientation.signs 8 0xa041403154a14381a31051a875a184a1))).map Grid.toRows)
private def box17503_5_gram595_run0 : Option (Grid 11) := box17503_5_gram595_run0Rows.map Grid.ofRows
private theorem box17503_5_gram595_run0_eq : (box17503_5_gram594_left.bind (run row17503Orientation.signs 8 0xa041403154a14381a31051a875a184a1)) = box17503_5_gram595_run0 := by decide +kernel

private theorem box17503_5_gram595_run : box17503_5_gram594_left.bind (run row17503Orientation.signs 8 0xa041403154a14381a31051a875a184a1) = box17503_5_gram595_run0 :=
  box17503_5_gram595_run0_eq

private def box17503_5_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram595_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram595_left : Option (Grid 11) := box17503_5_gram595_leftRows.map Grid.ofRows
private theorem box17503_5_gram595_left_eq : splitChild? row17503Orientation.signs box17503_5_gram595_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram595_left := by decide +kernel

private def box17503_5_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram595_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram595_right : Option (Grid 11) := box17503_5_gram595_rightRows.map Grid.ofRows
private theorem box17503_5_gram595_right_eq : splitChild? row17503Orientation.signs box17503_5_gram595_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram595_right := by decide +kernel

private def box17503_5_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram595_left.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a8519882a5954397a154a19381a94121a0a310a21053a891a851a8a285a081))).map Grid.toRows)
private def box17503_5_gram596_run0 : Option (Grid 11) := box17503_5_gram596_run0Rows.map Grid.ofRows
private theorem box17503_5_gram596_run0_eq : (box17503_5_gram595_left.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a8519882a5954397a154a19381a94121a0a310a21053a891a851a8a285a081)) = box17503_5_gram596_run0 := by decide +kernel

private def box17503_5_gram596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram596_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a8519882a5954397a154a19381a941))).map Grid.toRows)
private def box17503_5_gram596_run8 : Option (Grid 11) := box17503_5_gram596_run8Rows.map Grid.ofRows
private theorem box17503_5_gram596_run8_eq : (box17503_5_gram596_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a8519882a5954397a154a19381a941)) = box17503_5_gram596_run8 := by decide +kernel

private def box17503_5_gram596_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram596_run8.bind (run row17503Orientation.signs 6 0x927692a172a1a25121303210))).map Grid.toRows)
private def box17503_5_gram596_run16 : Option (Grid 11) := box17503_5_gram596_run16Rows.map Grid.ofRows
private theorem box17503_5_gram596_run16_eq : (box17503_5_gram596_run8.bind (run row17503Orientation.signs 6 0x927692a172a1a25121303210)) = box17503_5_gram596_run16 := by decide +kernel

private theorem box17503_5_gram596_run : box17503_5_gram595_left.bind (run row17503Orientation.signs 22 0x927692a172a1a2512130321032a8519882a5954397a154a19381a94121a0a310a21053a891a851a8a285a081) = box17503_5_gram596_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x927692a172a1a2512130321032a8519882a5954397a154a19381a94121a0a310a21053a891a851a8a285a081 box17503_5_gram596_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x927692a172a1a2512130321032a8519882a5954397a154a19381a941 box17503_5_gram596_run8_eq (box17503_5_gram596_run16_eq))

def box17503_5_gram596 : Tree 11 := .close 22 0x927692a172a1a2512130321032a8519882a5954397a154a19381a94121a0a310a21053a891a851a8a285a081
private theorem box17503_5_gram596_checked : box17503_5_gram596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram595_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram596_run (by decide +kernel)

private def box17503_5_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram595_right.bind (run row17503Orientation.signs 8 0x91a497a1a94191a8a98595a871a4954374a154a193817451a94153a891a851a8))).map Grid.toRows)
private def box17503_5_gram597_run0 : Option (Grid 11) := box17503_5_gram597_run0Rows.map Grid.ofRows
private theorem box17503_5_gram597_run0_eq : (box17503_5_gram595_right.bind (run row17503Orientation.signs 8 0x91a497a1a94191a8a98595a871a4954374a154a193817451a94153a891a851a8)) = box17503_5_gram597_run0 := by decide +kernel

private def box17503_5_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram597_run0.bind (run row17503Orientation.signs 8 0x91a497a1a94191a8a98595a871a49543))).map Grid.toRows)
private def box17503_5_gram597_run8 : Option (Grid 11) := box17503_5_gram597_run8Rows.map Grid.ofRows
private theorem box17503_5_gram597_run8_eq : (box17503_5_gram597_run0.bind (run row17503Orientation.signs 8 0x91a497a1a94191a8a98595a871a49543)) = box17503_5_gram597_run8 := by decide +kernel

private theorem box17503_5_gram597_run : box17503_5_gram595_right.bind (run row17503Orientation.signs 16 0x91a497a1a94191a8a98595a871a4954374a154a193817451a94153a891a851a8) = box17503_5_gram597_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x91a497a1a94191a8a98595a871a4954374a154a193817451a94153a891a851a8 box17503_5_gram597_run0_eq (box17503_5_gram597_run8_eq)

private def box17503_5_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram597_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram597_left : Option (Grid 11) := box17503_5_gram597_leftRows.map Grid.ofRows
private theorem box17503_5_gram597_left_eq : splitChild? row17503Orientation.signs box17503_5_gram597_run8 0 0 1 8 (184433201313025) false = box17503_5_gram597_left := by decide +kernel

private def box17503_5_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram597_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram597_right : Option (Grid 11) := box17503_5_gram597_rightRows.map Grid.ofRows
private theorem box17503_5_gram597_right_eq : splitChild? row17503Orientation.signs box17503_5_gram597_run8 0 0 1 8 (184433201313025) true = box17503_5_gram597_right := by decide +kernel

private def box17503_5_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram597_left.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276a2517251a34121a0504375a154a14381a251a0414031215053a850a85198504384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram598_run0 : Option (Grid 11) := box17503_5_gram598_run0Rows.map Grid.ofRows
private theorem box17503_5_gram598_run0_eq : (box17503_5_gram597_left.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276a2517251a34121a0504375a154a14381a251a0414031215053a850a85198504384a1a38193814381a0818031)) = box17503_5_gram598_run0 := by decide +kernel

private def box17503_5_gram598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram598_run0.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276a2517251a34121a0504375a154a14381a251a0414031215053a850a8))).map Grid.toRows)
private def box17503_5_gram598_run8 : Option (Grid 11) := box17503_5_gram598_run8Rows.map Grid.ofRows
private theorem box17503_5_gram598_run8_eq : (box17503_5_gram598_run0.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276a2517251a34121a0504375a154a14381a251a0414031215053a850a8)) = box17503_5_gram598_run8 := by decide +kernel

private def box17503_5_gram598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram598_run8.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276a2517251a34121a0504375a1))).map Grid.toRows)
private def box17503_5_gram598_run16 : Option (Grid 11) := box17503_5_gram598_run16Rows.map Grid.ofRows
private theorem box17503_5_gram598_run16_eq : (box17503_5_gram598_run8.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a953a89276a2517251a34121a0504375a1)) = box17503_5_gram598_run16 := by decide +kernel

private def box17503_5_gram598_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram598_run16.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a9))).map Grid.toRows)
private def box17503_5_gram598_run24 : Option (Grid 11) := box17503_5_gram598_run24Rows.map Grid.ofRows
private theorem box17503_5_gram598_run24_eq : (box17503_5_gram598_run16.bind (run row17503Orientation.signs 8 0x9352953292a1a2513251532121305120a210321032a921a9)) = box17503_5_gram598_run24 := by decide +kernel

private def box17503_5_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram598_run24.bind (run row17503Orientation.signs 4 0x9352953292a1a251))).map Grid.toRows)
private def box17503_5_gram598_run32 : Option (Grid 11) := box17503_5_gram598_run32Rows.map Grid.ofRows
private theorem box17503_5_gram598_run32_eq : (box17503_5_gram598_run24.bind (run row17503Orientation.signs 4 0x9352953292a1a251)) = box17503_5_gram598_run32 := by decide +kernel

private theorem box17503_5_gram598_run : box17503_5_gram597_left.bind (run row17503Orientation.signs 36 0x9352953292a1a2513251532121305120a210321032a921a953a89276a2517251a34121a0504375a154a14381a251a0414031215053a850a85198504384a1a38193814381a0818031) = box17503_5_gram598_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9352953292a1a2513251532121305120a210321032a921a953a89276a2517251a34121a0504375a154a14381a251a0414031215053a850a85198504384a1a38193814381a0818031 box17503_5_gram598_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9352953292a1a2513251532121305120a210321032a921a953a89276a2517251a34121a0504375a154a14381a251a0414031215053a850a8 box17503_5_gram598_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9352953292a1a2513251532121305120a210321032a921a953a89276a2517251a34121a0504375a1 box17503_5_gram598_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9352953292a1a2513251532121305120a210321032a921a9 box17503_5_gram598_run24_eq (box17503_5_gram598_run32_eq))))

def box17503_5_gram598 : Tree 11 := .close 36 0x9352953292a1a2513251532121305120a210321032a921a953a89276a2517251a34121a0504375a154a14381a251a0414031215053a850a85198504384a1a38193814381a0818031
private theorem box17503_5_gram598_checked : box17503_5_gram598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram597_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram598_run (by decide +kernel)

private def box17503_5_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram597_right.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285824392a142a14381a25172514251a94121a0a210421091a851a8519887a184a140a1a0818431))).map Grid.toRows)
private def box17503_5_gram599_run0 : Option (Grid 11) := box17503_5_gram599_run0Rows.map Grid.ofRows
private theorem box17503_5_gram599_run0_eq : (box17503_5_gram597_right.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285824392a142a14381a25172514251a94121a0a210421091a851a8519887a184a140a1a0818431)) = box17503_5_gram599_run0 := by decide +kernel

private def box17503_5_gram599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram599_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285824392a142a14381a25172514251a94121a0a2104210))).map Grid.toRows)
private def box17503_5_gram599_run8 : Option (Grid 11) := box17503_5_gram599_run8Rows.map Grid.ofRows
private theorem box17503_5_gram599_run8_eq : (box17503_5_gram599_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285824392a142a14381a25172514251a94121a0a2104210)) = box17503_5_gram599_run8 := by decide +kernel

private def box17503_5_gram599_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram599_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285824392a142a1))).map Grid.toRows)
private def box17503_5_gram599_run16 : Option (Grid 11) := box17503_5_gram599_run16Rows.map Grid.ofRows
private theorem box17503_5_gram599_run16_eq : (box17503_5_gram599_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285824392a142a1)) = box17503_5_gram599_run16 := by decide +kernel

private def box17503_5_gram599_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram599_run16.bind (run row17503Orientation.signs 2 0x219882a7))).map Grid.toRows)
private def box17503_5_gram599_run24 : Option (Grid 11) := box17503_5_gram599_run24Rows.map Grid.ofRows
private theorem box17503_5_gram599_run24_eq : (box17503_5_gram599_run16.bind (run row17503Orientation.signs 2 0x219882a7)) = box17503_5_gram599_run24 := by decide +kernel

private theorem box17503_5_gram599_run : box17503_5_gram597_right.bind (run row17503Orientation.signs 26 0x219882a721a77296927682a5a285824392a142a14381a25172514251a94121a0a210421091a851a8519887a184a140a1a0818431) = box17503_5_gram599_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x219882a721a77296927682a5a285824392a142a14381a25172514251a94121a0a210421091a851a8519887a184a140a1a0818431 box17503_5_gram599_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x219882a721a77296927682a5a285824392a142a14381a25172514251a94121a0a2104210 box17503_5_gram599_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x219882a721a77296927682a5a285824392a142a1 box17503_5_gram599_run16_eq (box17503_5_gram599_run24_eq)))

def box17503_5_gram599 : Tree 11 := .close 26 0x219882a721a77296927682a5a285824392a142a14381a25172514251a94121a0a210421091a851a8519887a184a140a1a0818431
private theorem box17503_5_gram599_checked : box17503_5_gram599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram597_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram599_run (by decide +kernel)

def box17503_5_gram597 : Tree 11 := .split 16 0x91a497a1a94191a8a98595a871a4954374a154a193817451a94153a891a851a8 1 8 (184433201313025) box17503_5_gram598 box17503_5_gram599
private theorem box17503_5_gram597_checked : box17503_5_gram597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram595_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram597_run box17503_5_gram597_left_eq box17503_5_gram597_right_eq box17503_5_gram598_checked box17503_5_gram599_checked

def box17503_5_gram595 : Tree 11 := .split 8 0xa041403154a14381a31051a875a184a1 8 10 (-132957403678016) box17503_5_gram596 box17503_5_gram597
private theorem box17503_5_gram595_checked : box17503_5_gram595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram594_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram595_run box17503_5_gram595_left_eq box17503_5_gram595_right_eq box17503_5_gram596_checked box17503_5_gram597_checked

private def box17503_5_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram594_right.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766052867165716194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041a31053a891a891a484a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram600_run0 : Option (Grid 11) := box17503_5_gram600_run0Rows.map Grid.ofRows
private theorem box17503_5_gram600_run0_eq : (box17503_5_gram594_right.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766052867165716194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041a31053a891a891a484a140a1a381a081)) = box17503_5_gram600_run0 := by decide +kernel

private def box17503_5_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram600_run0.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766052867165716194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041))).map Grid.toRows)
private def box17503_5_gram600_run8 : Option (Grid 11) := box17503_5_gram600_run8Rows.map Grid.ofRows
private theorem box17503_5_gram600_run8_eq : (box17503_5_gram600_run0.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766052867165716194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041)) = box17503_5_gram600_run8 := by decide +kernel

private def box17503_5_gram600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram600_run8.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766052867165716194504397a187a175a154a170a1403164a961a995a8))).map Grid.toRows)
private def box17503_5_gram600_run16 : Option (Grid 11) := box17503_5_gram600_run16Rows.map Grid.ofRows
private theorem box17503_5_gram600_run16_eq : (box17503_5_gram600_run8.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766052867165716194504397a187a175a154a170a1403164a961a995a8)) = box17503_5_gram600_run16 := by decide +kernel

private def box17503_5_gram600_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram600_run16.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766052867165716194504397a1))).map Grid.toRows)
private def box17503_5_gram600_run24 : Option (Grid 11) := box17503_5_gram600_run24Rows.map Grid.ofRows
private theorem box17503_5_gram600_run24_eq : (box17503_5_gram600_run16.bind (run row17503Orientation.signs 8 0x806460526571869064806120509890766052867165716194504397a1)) = box17503_5_gram600_run24 := by decide +kernel

private def box17503_5_gram600_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram600_run24.bind (run row17503Orientation.signs 6 0x806460526571869064806120))).map Grid.toRows)
private def box17503_5_gram600_run32 : Option (Grid 11) := box17503_5_gram600_run32Rows.map Grid.ofRows
private theorem box17503_5_gram600_run32_eq : (box17503_5_gram600_run24.bind (run row17503Orientation.signs 6 0x806460526571869064806120)) = box17503_5_gram600_run32 := by decide +kernel

private theorem box17503_5_gram600_run : box17503_5_gram594_right.bind (run row17503Orientation.signs 38 0x806460526571869064806120509890766052867165716194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041a31053a891a891a484a140a1a381a081) = box17503_5_gram600_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x806460526571869064806120509890766052867165716194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041a31053a891a891a484a140a1a381a081 box17503_5_gram600_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x806460526571869064806120509890766052867165716194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041 box17503_5_gram600_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x806460526571869064806120509890766052867165716194504397a187a175a154a170a1403164a961a995a8 box17503_5_gram600_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x806460526571869064806120509890766052867165716194504397a1 box17503_5_gram600_run24_eq (box17503_5_gram600_run32_eq))))

def box17503_5_gram600 : Tree 11 := .close 38 0x806460526571869064806120509890766052867165716194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041a31053a891a891a484a140a1a381a081
private theorem box17503_5_gram600_checked : box17503_5_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram594_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram600_run (by decide +kernel)

def box17503_5_gram594 : Tree 11 := .split 5 0x75a851a8a08184318031 1 10 (107421595418691) box17503_5_gram595 box17503_5_gram600
private theorem box17503_5_gram594_checked : box17503_5_gram594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram580_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram594_run box17503_5_gram594_left_eq box17503_5_gram594_right_eq box17503_5_gram595_checked box17503_5_gram600_checked

def box17503_5_gram580 : Tree 11 := .split 2 0x82a5a285 1 8 (172069478299726) box17503_5_gram581 box17503_5_gram594
theorem box17503_5_gram580_checked : box17503_5_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram579_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram580_run box17503_5_gram580_left_eq box17503_5_gram580_right_eq box17503_5_gram581_checked box17503_5_gram594_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
