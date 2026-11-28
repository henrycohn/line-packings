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
private def box17503_10_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram968_right.bind (run row17503Orientation.signs 8 0x54a164a9519895a39381a941a31053a891a8a08184318031))).map Grid.toRows)
private def box17503_10_gram992_run0 : Option (Grid 11) := box17503_10_gram992_run0Rows.map Grid.ofRows
private theorem box17503_10_gram992_run0_eq : (box17503_10_gram968_right.bind (run row17503Orientation.signs 8 0x54a164a9519895a39381a941a31053a891a8a08184318031)) = box17503_10_gram992_run0 := by decide +kernel

private def box17503_10_gram992_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram992_run0.bind (run row17503Orientation.signs 4 0x54a164a9519895a3))).map Grid.toRows)
private def box17503_10_gram992_run8 : Option (Grid 11) := box17503_10_gram992_run8Rows.map Grid.ofRows
private theorem box17503_10_gram992_run8_eq : (box17503_10_gram992_run0.bind (run row17503Orientation.signs 4 0x54a164a9519895a3)) = box17503_10_gram992_run8 := by decide +kernel

private theorem box17503_10_gram992_run : box17503_10_gram968_right.bind (run row17503Orientation.signs 12 0x54a164a9519895a39381a941a31053a891a8a08184318031) = box17503_10_gram992_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x54a164a9519895a39381a941a31053a891a8a08184318031 box17503_10_gram992_run0_eq (box17503_10_gram992_run8_eq)

private def box17503_10_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram992_run8 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram992_left : Option (Grid 11) := box17503_10_gram992_leftRows.map Grid.ofRows
private theorem box17503_10_gram992_left_eq : splitChild? row17503Orientation.signs box17503_10_gram992_run8 0 0 8 10 (-111268983051704) false = box17503_10_gram992_left := by decide +kernel

private def box17503_10_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram992_run8 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram992_right : Option (Grid 11) := box17503_10_gram992_rightRows.map Grid.ofRows
private theorem box17503_10_gram992_right_eq : splitChild? row17503Orientation.signs box17503_10_gram992_run8 0 0 8 10 (-111268983051704) true = box17503_10_gram992_right := by decide +kernel

private def box17503_10_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram992_left.bind (run row17503Orientation.signs 8 0x8064865454a3409364826082865290529231823190315031403165215021428042302130321081a961a995a853a832a8519882a5619440a1938143514251a94121a0a310a21095a853a891a851a8a198a28584a1a381a081))).map Grid.toRows)
private def box17503_10_gram993_run0 : Option (Grid 11) := box17503_10_gram993_run0Rows.map Grid.ofRows
private theorem box17503_10_gram993_run0_eq : (box17503_10_gram992_left.bind (run row17503Orientation.signs 8 0x8064865454a3409364826082865290529231823190315031403165215021428042302130321081a961a995a853a832a8519882a5619440a1938143514251a94121a0a310a21095a853a891a851a8a198a28584a1a381a081)) = box17503_10_gram993_run0 := by decide +kernel

private def box17503_10_gram993_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram993_run0.bind (run row17503Orientation.signs 8 0x8064865454a3409364826082865290529231823190315031403165215021428042302130321081a961a995a853a832a8519882a5619440a1938143514251a94121a0a310a21095a8))).map Grid.toRows)
private def box17503_10_gram993_run8 : Option (Grid 11) := box17503_10_gram993_run8Rows.map Grid.ofRows
private theorem box17503_10_gram993_run8_eq : (box17503_10_gram993_run0.bind (run row17503Orientation.signs 8 0x8064865454a3409364826082865290529231823190315031403165215021428042302130321081a961a995a853a832a8519882a5619440a1938143514251a94121a0a310a21095a8)) = box17503_10_gram993_run8 := by decide +kernel

private def box17503_10_gram993_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram993_run8.bind (run row17503Orientation.signs 8 0x8064865454a3409364826082865290529231823190315031403165215021428042302130321081a961a995a853a832a8519882a5619440a1))).map Grid.toRows)
private def box17503_10_gram993_run16 : Option (Grid 11) := box17503_10_gram993_run16Rows.map Grid.ofRows
private theorem box17503_10_gram993_run16_eq : (box17503_10_gram993_run8.bind (run row17503Orientation.signs 8 0x8064865454a3409364826082865290529231823190315031403165215021428042302130321081a961a995a853a832a8519882a5619440a1)) = box17503_10_gram993_run16 := by decide +kernel

private def box17503_10_gram993_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram993_run16.bind (run row17503Orientation.signs 8 0x8064865454a3409364826082865290529231823190315031403165215021428042302130321081a9))).map Grid.toRows)
private def box17503_10_gram993_run24 : Option (Grid 11) := box17503_10_gram993_run24Rows.map Grid.ofRows
private theorem box17503_10_gram993_run24_eq : (box17503_10_gram993_run16.bind (run row17503Orientation.signs 8 0x8064865454a3409364826082865290529231823190315031403165215021428042302130321081a9)) = box17503_10_gram993_run24 := by decide +kernel

private def box17503_10_gram993_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram993_run24.bind (run row17503Orientation.signs 8 0x8064865454a3409364826082865290529231823190315031))).map Grid.toRows)
private def box17503_10_gram993_run32 : Option (Grid 11) := box17503_10_gram993_run32Rows.map Grid.ofRows
private theorem box17503_10_gram993_run32_eq : (box17503_10_gram993_run24.bind (run row17503Orientation.signs 8 0x8064865454a3409364826082865290529231823190315031)) = box17503_10_gram993_run32 := by decide +kernel

private def box17503_10_gram993_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram993_run32.bind (run row17503Orientation.signs 4 0x8064865454a34093))).map Grid.toRows)
private def box17503_10_gram993_run40 : Option (Grid 11) := box17503_10_gram993_run40Rows.map Grid.ofRows
private theorem box17503_10_gram993_run40_eq : (box17503_10_gram993_run32.bind (run row17503Orientation.signs 4 0x8064865454a34093)) = box17503_10_gram993_run40 := by decide +kernel

private theorem box17503_10_gram993_run : box17503_10_gram992_left.bind (run row17503Orientation.signs 44 0x8064865454a3409364826082865290529231823190315031403165215021428042302130321081a961a995a853a832a8519882a5619440a1938143514251a94121a0a310a21095a853a891a851a8a198a28584a1a381a081) = box17503_10_gram993_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x8064865454a3409364826082865290529231823190315031403165215021428042302130321081a961a995a853a832a8519882a5619440a1938143514251a94121a0a310a21095a853a891a851a8a198a28584a1a381a081 box17503_10_gram993_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x8064865454a3409364826082865290529231823190315031403165215021428042302130321081a961a995a853a832a8519882a5619440a1938143514251a94121a0a310a21095a8 box17503_10_gram993_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x8064865454a3409364826082865290529231823190315031403165215021428042302130321081a961a995a853a832a8519882a5619440a1 box17503_10_gram993_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x8064865454a3409364826082865290529231823190315031403165215021428042302130321081a9 box17503_10_gram993_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x8064865454a3409364826082865290529231823190315031 box17503_10_gram993_run32_eq (box17503_10_gram993_run40_eq)))))

def box17503_10_gram993 : Tree 11 := .close 44 0x8064865454a3409364826082865290529231823190315031403165215021428042302130321081a961a995a853a832a8519882a5619440a1938143514251a94121a0a310a21095a853a891a851a8a198a28584a1a381a081
private theorem box17503_10_gram993_checked : box17503_10_gram993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram992_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram993_run (by decide +kernel)

private def box17503_10_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram992_right.bind (run row17503Orientation.signs 4 0x519895a853a891a8))).map Grid.toRows)
private def box17503_10_gram994_run0 : Option (Grid 11) := box17503_10_gram994_run0Rows.map Grid.ofRows
private theorem box17503_10_gram994_run0_eq : (box17503_10_gram992_right.bind (run row17503Orientation.signs 4 0x519895a853a891a8)) = box17503_10_gram994_run0 := by decide +kernel

private theorem box17503_10_gram994_run : box17503_10_gram992_right.bind (run row17503Orientation.signs 4 0x519895a853a891a8) = box17503_10_gram994_run0 :=
  box17503_10_gram994_run0_eq

private def box17503_10_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram994_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram994_left : Option (Grid 11) := box17503_10_gram994_leftRows.map Grid.ofRows
private theorem box17503_10_gram994_left_eq : splitChild? row17503Orientation.signs box17503_10_gram994_run0 0 0 1 10 (136319630653016) false = box17503_10_gram994_left := by decide +kernel

private def box17503_10_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram994_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram994_right : Option (Grid 11) := box17503_10_gram994_rightRows.map Grid.ofRows
private theorem box17503_10_gram994_right_eq : splitChild? row17503Orientation.signs box17503_10_gram994_run0 0 0 1 10 (136319630653016) true = box17503_10_gram994_right := by decide +kernel

private def box17503_10_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram994_left.bind (run row17503Orientation.signs 8 0x6598429692436480429692436052867164806598429661946084924386716480429661946052867164806120659861946084867164806194605286716480612032106598867161945043425140316480215060528671435161206598504354a186714351403121505198928561945043435164a995a887a184a154a140a1a941))).map Grid.toRows)
private def box17503_10_gram995_run0 : Option (Grid 11) := box17503_10_gram995_run0Rows.map Grid.ofRows
private theorem box17503_10_gram995_run0_eq : (box17503_10_gram994_left.bind (run row17503Orientation.signs 8 0x6598429692436480429692436052867164806598429661946084924386716480429661946052867164806120659861946084867164806194605286716480612032106598867161945043425140316480215060528671435161206598504354a186714351403121505198928561945043435164a995a887a184a154a140a1a941)) = box17503_10_gram995_run0 := by decide +kernel

private def box17503_10_gram995_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram995_run0.bind (run row17503Orientation.signs 8 0x6598429692436480429692436052867164806598429661946084924386716480429661946052867164806120659861946084867164806194605286716480612032106598867161945043425140316480215060528671435161206598504354a186714351403121505198928561945043))).map Grid.toRows)
private def box17503_10_gram995_run8 : Option (Grid 11) := box17503_10_gram995_run8Rows.map Grid.ofRows
private theorem box17503_10_gram995_run8_eq : (box17503_10_gram995_run0.bind (run row17503Orientation.signs 8 0x6598429692436480429692436052867164806598429661946084924386716480429661946052867164806120659861946084867164806194605286716480612032106598867161945043425140316480215060528671435161206598504354a186714351403121505198928561945043)) = box17503_10_gram995_run8 := by decide +kernel

private def box17503_10_gram995_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram995_run8.bind (run row17503Orientation.signs 8 0x6598429692436480429692436052867164806598429661946084924386716480429661946052867164806120659861946084867164806194605286716480612032106598867161945043425140316480215060528671435161206598504354a1))).map Grid.toRows)
private def box17503_10_gram995_run16 : Option (Grid 11) := box17503_10_gram995_run16Rows.map Grid.ofRows
private theorem box17503_10_gram995_run16_eq : (box17503_10_gram995_run8.bind (run row17503Orientation.signs 8 0x6598429692436480429692436052867164806598429661946084924386716480429661946052867164806120659861946084867164806194605286716480612032106598867161945043425140316480215060528671435161206598504354a1)) = box17503_10_gram995_run16 := by decide +kernel

private def box17503_10_gram995_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram995_run16.bind (run row17503Orientation.signs 8 0x6598429692436480429692436052867164806598429661946084924386716480429661946052867164806120659861946084867164806194605286716480612032106598867161945043425140316480))).map Grid.toRows)
private def box17503_10_gram995_run24 : Option (Grid 11) := box17503_10_gram995_run24Rows.map Grid.ofRows
private theorem box17503_10_gram995_run24_eq : (box17503_10_gram995_run16.bind (run row17503Orientation.signs 8 0x6598429692436480429692436052867164806598429661946084924386716480429661946052867164806120659861946084867164806194605286716480612032106598867161945043425140316480)) = box17503_10_gram995_run24 := by decide +kernel

private def box17503_10_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram995_run24.bind (run row17503Orientation.signs 8 0x65984296924364804296924360528671648065984296619460849243867164804296619460528671648061206598619460848671648061946052867164806120))).map Grid.toRows)
private def box17503_10_gram995_run32 : Option (Grid 11) := box17503_10_gram995_run32Rows.map Grid.ofRows
private theorem box17503_10_gram995_run32_eq : (box17503_10_gram995_run24.bind (run row17503Orientation.signs 8 0x65984296924364804296924360528671648065984296619460849243867164804296619460528671648061206598619460848671648061946052867164806120)) = box17503_10_gram995_run32 := by decide +kernel

private def box17503_10_gram995_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram995_run32.bind (run row17503Orientation.signs 8 0x659842969243648042969243605286716480659842966194608492438671648042966194605286716480612065986194))).map Grid.toRows)
private def box17503_10_gram995_run40 : Option (Grid 11) := box17503_10_gram995_run40Rows.map Grid.ofRows
private theorem box17503_10_gram995_run40_eq : (box17503_10_gram995_run32.bind (run row17503Orientation.signs 8 0x659842969243648042969243605286716480659842966194608492438671648042966194605286716480612065986194)) = box17503_10_gram995_run40 := by decide +kernel

private def box17503_10_gram995_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram995_run40.bind (run row17503Orientation.signs 8 0x6598429692436480429692436052867164806598429661946084924386716480))).map Grid.toRows)
private def box17503_10_gram995_run48 : Option (Grid 11) := box17503_10_gram995_run48Rows.map Grid.ofRows
private theorem box17503_10_gram995_run48_eq : (box17503_10_gram995_run40.bind (run row17503Orientation.signs 8 0x6598429692436480429692436052867164806598429661946084924386716480)) = box17503_10_gram995_run48 := by decide +kernel

private def box17503_10_gram995_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram995_run48.bind (run row17503Orientation.signs 8 0x65984296924364804296924360528671))).map Grid.toRows)
private def box17503_10_gram995_run56 : Option (Grid 11) := box17503_10_gram995_run56Rows.map Grid.ofRows
private theorem box17503_10_gram995_run56_eq : (box17503_10_gram995_run48.bind (run row17503Orientation.signs 8 0x65984296924364804296924360528671)) = box17503_10_gram995_run56 := by decide +kernel

private theorem box17503_10_gram995_run : box17503_10_gram994_left.bind (run row17503Orientation.signs 64 0x6598429692436480429692436052867164806598429661946084924386716480429661946052867164806120659861946084867164806194605286716480612032106598867161945043425140316480215060528671435161206598504354a186714351403121505198928561945043435164a995a887a184a154a140a1a941) = box17503_10_gram995_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x6598429692436480429692436052867164806598429661946084924386716480429661946052867164806120659861946084867164806194605286716480612032106598867161945043425140316480215060528671435161206598504354a186714351403121505198928561945043435164a995a887a184a154a140a1a941 box17503_10_gram995_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x6598429692436480429692436052867164806598429661946084924386716480429661946052867164806120659861946084867164806194605286716480612032106598867161945043425140316480215060528671435161206598504354a186714351403121505198928561945043 box17503_10_gram995_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x6598429692436480429692436052867164806598429661946084924386716480429661946052867164806120659861946084867164806194605286716480612032106598867161945043425140316480215060528671435161206598504354a1 box17503_10_gram995_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x6598429692436480429692436052867164806598429661946084924386716480429661946052867164806120659861946084867164806194605286716480612032106598867161945043425140316480 box17503_10_gram995_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x65984296924364804296924360528671648065984296619460849243867164804296619460528671648061206598619460848671648061946052867164806120 box17503_10_gram995_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x659842969243648042969243605286716480659842966194608492438671648042966194605286716480612065986194 box17503_10_gram995_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x6598429692436480429692436052867164806598429661946084924386716480 box17503_10_gram995_run48_eq (box17503_10_gram995_run56_eq)))))))

private def box17503_10_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram995_run56 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram995_left : Option (Grid 11) := box17503_10_gram995_leftRows.map Grid.ofRows
private theorem box17503_10_gram995_left_eq : splitChild? row17503Orientation.signs box17503_10_gram995_run56 0 0 1 8 (186794272551659) false = box17503_10_gram995_left := by decide +kernel

private def box17503_10_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram995_run56 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram995_right : Option (Grid 11) := box17503_10_gram995_rightRows.map Grid.ofRows
private theorem box17503_10_gram995_right_eq : splitChild? row17503Orientation.signs box17503_10_gram995_run56 0 0 1 8 (186794272551659) true = box17503_10_gram995_right := by decide +kernel

private def box17503_10_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram995_left.bind (run row17503Orientation.signs 8 0x7261725121306120321061943254605275a154a1435150316480213053a86598519842963295608471839243605284a1a3819381438186718031))).map Grid.toRows)
private def box17503_10_gram996_run0 : Option (Grid 11) := box17503_10_gram996_run0Rows.map Grid.ofRows
private theorem box17503_10_gram996_run0_eq : (box17503_10_gram995_left.bind (run row17503Orientation.signs 8 0x7261725121306120321061943254605275a154a1435150316480213053a86598519842963295608471839243605284a1a3819381438186718031)) = box17503_10_gram996_run0 := by decide +kernel

private def box17503_10_gram996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram996_run0.bind (run row17503Orientation.signs 8 0x7261725121306120321061943254605275a154a1435150316480213053a8659851984296329560847183))).map Grid.toRows)
private def box17503_10_gram996_run8 : Option (Grid 11) := box17503_10_gram996_run8Rows.map Grid.ofRows
private theorem box17503_10_gram996_run8_eq : (box17503_10_gram996_run0.bind (run row17503Orientation.signs 8 0x7261725121306120321061943254605275a154a1435150316480213053a8659851984296329560847183)) = box17503_10_gram996_run8 := by decide +kernel

private def box17503_10_gram996_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram996_run8.bind (run row17503Orientation.signs 8 0x7261725121306120321061943254605275a154a1435150316480))).map Grid.toRows)
private def box17503_10_gram996_run16 : Option (Grid 11) := box17503_10_gram996_run16Rows.map Grid.ofRows
private theorem box17503_10_gram996_run16_eq : (box17503_10_gram996_run8.bind (run row17503Orientation.signs 8 0x7261725121306120321061943254605275a154a1435150316480)) = box17503_10_gram996_run16 := by decide +kernel

private def box17503_10_gram996_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram996_run16.bind (run row17503Orientation.signs 5 0x72617251213061203210))).map Grid.toRows)
private def box17503_10_gram996_run24 : Option (Grid 11) := box17503_10_gram996_run24Rows.map Grid.ofRows
private theorem box17503_10_gram996_run24_eq : (box17503_10_gram996_run16.bind (run row17503Orientation.signs 5 0x72617251213061203210)) = box17503_10_gram996_run24 := by decide +kernel

private theorem box17503_10_gram996_run : box17503_10_gram995_left.bind (run row17503Orientation.signs 29 0x7261725121306120321061943254605275a154a1435150316480213053a86598519842963295608471839243605284a1a3819381438186718031) = box17503_10_gram996_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x7261725121306120321061943254605275a154a1435150316480213053a86598519842963295608471839243605284a1a3819381438186718031 box17503_10_gram996_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x7261725121306120321061943254605275a154a1435150316480213053a8659851984296329560847183 box17503_10_gram996_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x7261725121306120321061943254605275a154a1435150316480 box17503_10_gram996_run16_eq (box17503_10_gram996_run24_eq)))

def box17503_10_gram996 : Tree 11 := .close 29 0x7261725121306120321061943254605275a154a1435150316480213053a86598519842963295608471839243605284a1a3819381438186718031
private theorem box17503_10_gram996_checked : box17503_10_gram996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram995_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram996_run (by decide +kernel)

private def box17503_10_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram995_right.bind (run row17503Orientation.signs 8 0x605265716071503150216170213061a975a853a891a851a86084325454a3708387a186a170a1a3818031))).map Grid.toRows)
private def box17503_10_gram997_run0 : Option (Grid 11) := box17503_10_gram997_run0Rows.map Grid.ofRows
private theorem box17503_10_gram997_run0_eq : (box17503_10_gram995_right.bind (run row17503Orientation.signs 8 0x605265716071503150216170213061a975a853a891a851a86084325454a3708387a186a170a1a3818031)) = box17503_10_gram997_run0 := by decide +kernel

private def box17503_10_gram997_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram997_run0.bind (run row17503Orientation.signs 8 0x605265716071503150216170213061a975a853a891a851a86084))).map Grid.toRows)
private def box17503_10_gram997_run8 : Option (Grid 11) := box17503_10_gram997_run8Rows.map Grid.ofRows
private theorem box17503_10_gram997_run8_eq : (box17503_10_gram997_run0.bind (run row17503Orientation.signs 8 0x605265716071503150216170213061a975a853a891a851a86084)) = box17503_10_gram997_run8 := by decide +kernel

private def box17503_10_gram997_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram997_run8.bind (run row17503Orientation.signs 5 0x60526571607150315021))).map Grid.toRows)
private def box17503_10_gram997_run16 : Option (Grid 11) := box17503_10_gram997_run16Rows.map Grid.ofRows
private theorem box17503_10_gram997_run16_eq : (box17503_10_gram997_run8.bind (run row17503Orientation.signs 5 0x60526571607150315021)) = box17503_10_gram997_run16 := by decide +kernel

private theorem box17503_10_gram997_run : box17503_10_gram995_right.bind (run row17503Orientation.signs 21 0x605265716071503150216170213061a975a853a891a851a86084325454a3708387a186a170a1a3818031) = box17503_10_gram997_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x605265716071503150216170213061a975a853a891a851a86084325454a3708387a186a170a1a3818031 box17503_10_gram997_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x605265716071503150216170213061a975a853a891a851a86084 box17503_10_gram997_run8_eq (box17503_10_gram997_run16_eq))

def box17503_10_gram997 : Tree 11 := .close 21 0x605265716071503150216170213061a975a853a891a851a86084325454a3708387a186a170a1a3818031
private theorem box17503_10_gram997_checked : box17503_10_gram997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram995_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram997_run (by decide +kernel)

def box17503_10_gram995 : Tree 11 := .split 64 0x6598429692436480429692436052867164806598429661946084924386716480429661946052867164806120659861946084867164806194605286716480612032106598867161945043425140316480215060528671435161206598504354a186714351403121505198928561945043435164a995a887a184a154a140a1a941 1 8 (186794272551659) box17503_10_gram996 box17503_10_gram997
private theorem box17503_10_gram995_checked : box17503_10_gram995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram994_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram995_run box17503_10_gram995_left_eq box17503_10_gram995_right_eq box17503_10_gram996_checked box17503_10_gram997_checked

private def box17503_10_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram994_right.bind (run row17503Orientation.signs 8 0x312021a932a8a19882a5a251a94121a0a310a21091a891a451a4a081))).map Grid.toRows)
private def box17503_10_gram998_run0 : Option (Grid 11) := box17503_10_gram998_run0Rows.map Grid.ofRows
private theorem box17503_10_gram998_run0_eq : (box17503_10_gram994_right.bind (run row17503Orientation.signs 8 0x312021a932a8a19882a5a251a94121a0a310a21091a891a451a4a081)) = box17503_10_gram998_run0 := by decide +kernel

private def box17503_10_gram998_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram998_run0.bind (run row17503Orientation.signs 6 0x312021a932a8a19882a5a251))).map Grid.toRows)
private def box17503_10_gram998_run8 : Option (Grid 11) := box17503_10_gram998_run8Rows.map Grid.ofRows
private theorem box17503_10_gram998_run8_eq : (box17503_10_gram998_run0.bind (run row17503Orientation.signs 6 0x312021a932a8a19882a5a251)) = box17503_10_gram998_run8 := by decide +kernel

private theorem box17503_10_gram998_run : box17503_10_gram994_right.bind (run row17503Orientation.signs 14 0x312021a932a8a19882a5a251a94121a0a310a21091a891a451a4a081) = box17503_10_gram998_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x312021a932a8a19882a5a251a94121a0a310a21091a891a451a4a081 box17503_10_gram998_run0_eq (box17503_10_gram998_run8_eq)

def box17503_10_gram998 : Tree 11 := .close 14 0x312021a932a8a19882a5a251a94121a0a310a21091a891a451a4a081
private theorem box17503_10_gram998_checked : box17503_10_gram998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram994_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram998_run (by decide +kernel)

def box17503_10_gram994 : Tree 11 := .split 4 0x519895a853a891a8 1 10 (136319630653016) box17503_10_gram995 box17503_10_gram998
private theorem box17503_10_gram994_checked : box17503_10_gram994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram992_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram994_run box17503_10_gram994_left_eq box17503_10_gram994_right_eq box17503_10_gram995_checked box17503_10_gram998_checked

def box17503_10_gram992 : Tree 11 := .split 12 0x54a164a9519895a39381a941a31053a891a8a08184318031 8 10 (-111268983051704) box17503_10_gram993 box17503_10_gram994
theorem box17503_10_gram992_checked : box17503_10_gram992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram968_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram992_run box17503_10_gram992_left_eq box17503_10_gram992_right_eq box17503_10_gram993_checked box17503_10_gram994_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
