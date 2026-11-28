module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1053_right.bind (run row17503Orientation.signs 8 0x95a39381a94153a891a4a941a31091a8a081))).map Grid.toRows)
private def box17503_11_gram1101_run0 : Option (Grid 11) := box17503_11_gram1101_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1101_run0_eq : (box17503_11_gram1053_right.bind (run row17503Orientation.signs 8 0x95a39381a94153a891a4a941a31091a8a081)) = box17503_11_gram1101_run0 := by decide +kernel

private def box17503_11_gram1101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1101_run0.bind (run row17503Orientation.signs 1 0x95a3))).map Grid.toRows)
private def box17503_11_gram1101_run8 : Option (Grid 11) := box17503_11_gram1101_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1101_run8_eq : (box17503_11_gram1101_run0.bind (run row17503Orientation.signs 1 0x95a3)) = box17503_11_gram1101_run8 := by decide +kernel

private theorem box17503_11_gram1101_run : box17503_11_gram1053_right.bind (run row17503Orientation.signs 9 0x95a39381a94153a891a4a941a31091a8a081) = box17503_11_gram1101_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x95a39381a94153a891a4a941a31091a8a081 box17503_11_gram1101_run0_eq (box17503_11_gram1101_run8_eq)

private def box17503_11_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1101_run8 0 0 8 10 (-124518222493662) false).map Grid.toRows)
private def box17503_11_gram1101_left : Option (Grid 11) := box17503_11_gram1101_leftRows.map Grid.ofRows
private theorem box17503_11_gram1101_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1101_run8 0 0 8 10 (-124518222493662) false = box17503_11_gram1101_left := by decide +kernel

private def box17503_11_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1101_run8 0 0 8 10 (-124518222493662) true).map Grid.toRows)
private def box17503_11_gram1101_right : Option (Grid 11) := box17503_11_gram1101_rightRows.map Grid.ofRows
private theorem box17503_11_gram1101_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1101_run8 0 0 8 10 (-124518222493662) true = box17503_11_gram1101_right := by decide +kernel

private def box17503_11_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1101_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_11_gram1102_run0 : Option (Grid 11) := box17503_11_gram1102_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1102_run0_eq : (box17503_11_gram1101_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_11_gram1102_run0 := by decide +kernel

private theorem box17503_11_gram1102_run : box17503_11_gram1101_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_11_gram1102_run0 :=
  box17503_11_gram1102_run0_eq

def box17503_11_gram1102 : Tree 11 := .close 1 0xa081
private theorem box17503_11_gram1102_checked : box17503_11_gram1102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1101_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1102_run (by decide +kernel)

private def box17503_11_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1101_right.bind (run row17503Orientation.signs 8 0x64a995a8a19891a454a1a941a198519891a491a8))).map Grid.toRows)
private def box17503_11_gram1103_run0 : Option (Grid 11) := box17503_11_gram1103_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1103_run0_eq : (box17503_11_gram1101_right.bind (run row17503Orientation.signs 8 0x64a995a8a19891a454a1a941a198519891a491a8)) = box17503_11_gram1103_run0 := by decide +kernel

private def box17503_11_gram1103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1103_run0.bind (run row17503Orientation.signs 2 0x64a995a8))).map Grid.toRows)
private def box17503_11_gram1103_run8 : Option (Grid 11) := box17503_11_gram1103_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1103_run8_eq : (box17503_11_gram1103_run0.bind (run row17503Orientation.signs 2 0x64a995a8)) = box17503_11_gram1103_run8 := by decide +kernel

private theorem box17503_11_gram1103_run : box17503_11_gram1101_right.bind (run row17503Orientation.signs 10 0x64a995a8a19891a454a1a941a198519891a491a8) = box17503_11_gram1103_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x64a995a8a19891a454a1a941a198519891a491a8 box17503_11_gram1103_run0_eq (box17503_11_gram1103_run8_eq)

private def box17503_11_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1103_run8 0 0 1 8 (171803173508674) false).map Grid.toRows)
private def box17503_11_gram1103_left : Option (Grid 11) := box17503_11_gram1103_leftRows.map Grid.ofRows
private theorem box17503_11_gram1103_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1103_run8 0 0 1 8 (171803173508674) false = box17503_11_gram1103_left := by decide +kernel

private def box17503_11_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1103_run8 0 0 1 8 (171803173508674) true).map Grid.toRows)
private def box17503_11_gram1103_right : Option (Grid 11) := box17503_11_gram1103_rightRows.map Grid.ofRows
private theorem box17503_11_gram1103_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1103_run8 0 0 1 8 (171803173508674) true = box17503_11_gram1103_right := by decide +kernel

private def box17503_11_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1103_left.bind (run row17503Orientation.signs 8 0x6194648060848671619440316480867143514031619454a36052435150316480321051a4608454a360528671435161946480215086715031403151a4619454a360524351503151a454a353a8a31061a85198718387a184a1849143919381a0818031))).map Grid.toRows)
private def box17503_11_gram1104_run0 : Option (Grid 11) := box17503_11_gram1104_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1104_run0_eq : (box17503_11_gram1103_left.bind (run row17503Orientation.signs 8 0x6194648060848671619440316480867143514031619454a36052435150316480321051a4608454a360528671435161946480215086715031403151a4619454a360524351503151a454a353a8a31061a85198718387a184a1849143919381a0818031)) = box17503_11_gram1104_run0 := by decide +kernel

private def box17503_11_gram1104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1104_run0.bind (run row17503Orientation.signs 8 0x6194648060848671619440316480867143514031619454a36052435150316480321051a4608454a360528671435161946480215086715031403151a4619454a360524351503151a454a353a8a31061a85198))).map Grid.toRows)
private def box17503_11_gram1104_run8 : Option (Grid 11) := box17503_11_gram1104_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1104_run8_eq : (box17503_11_gram1104_run0.bind (run row17503Orientation.signs 8 0x6194648060848671619440316480867143514031619454a36052435150316480321051a4608454a360528671435161946480215086715031403151a4619454a360524351503151a454a353a8a31061a85198)) = box17503_11_gram1104_run8 := by decide +kernel

private def box17503_11_gram1104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1104_run8.bind (run row17503Orientation.signs 8 0x6194648060848671619440316480867143514031619454a36052435150316480321051a4608454a360528671435161946480215086715031403151a4619454a36052))).map Grid.toRows)
private def box17503_11_gram1104_run16 : Option (Grid 11) := box17503_11_gram1104_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1104_run16_eq : (box17503_11_gram1104_run8.bind (run row17503Orientation.signs 8 0x6194648060848671619440316480867143514031619454a36052435150316480321051a4608454a360528671435161946480215086715031403151a4619454a36052)) = box17503_11_gram1104_run16 := by decide +kernel

private def box17503_11_gram1104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1104_run16.bind (run row17503Orientation.signs 8 0x6194648060848671619440316480867143514031619454a36052435150316480321051a4608454a360528671435161946480))).map Grid.toRows)
private def box17503_11_gram1104_run24 : Option (Grid 11) := box17503_11_gram1104_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1104_run24_eq : (box17503_11_gram1104_run16.bind (run row17503Orientation.signs 8 0x6194648060848671619440316480867143514031619454a36052435150316480321051a4608454a360528671435161946480)) = box17503_11_gram1104_run24 := by decide +kernel

private def box17503_11_gram1104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1104_run24.bind (run row17503Orientation.signs 8 0x6194648060848671619440316480867143514031619454a360524351503164803210))).map Grid.toRows)
private def box17503_11_gram1104_run32 : Option (Grid 11) := box17503_11_gram1104_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1104_run32_eq : (box17503_11_gram1104_run24.bind (run row17503Orientation.signs 8 0x6194648060848671619440316480867143514031619454a360524351503164803210)) = box17503_11_gram1104_run32 := by decide +kernel

private def box17503_11_gram1104_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1104_run32.bind (run row17503Orientation.signs 8 0x619464806084867161944031648086714351))).map Grid.toRows)
private def box17503_11_gram1104_run40 : Option (Grid 11) := box17503_11_gram1104_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1104_run40_eq : (box17503_11_gram1104_run32.bind (run row17503Orientation.signs 8 0x619464806084867161944031648086714351)) = box17503_11_gram1104_run40 := by decide +kernel

private def box17503_11_gram1104_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1104_run40.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_11_gram1104_run48 : Option (Grid 11) := box17503_11_gram1104_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1104_run48_eq : (box17503_11_gram1104_run40.bind (run row17503Orientation.signs 1 0x6194)) = box17503_11_gram1104_run48 := by decide +kernel

private theorem box17503_11_gram1104_run : box17503_11_gram1103_left.bind (run row17503Orientation.signs 49 0x6194648060848671619440316480867143514031619454a36052435150316480321051a4608454a360528671435161946480215086715031403151a4619454a360524351503151a454a353a8a31061a85198718387a184a1849143919381a0818031) = box17503_11_gram1104_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x6194648060848671619440316480867143514031619454a36052435150316480321051a4608454a360528671435161946480215086715031403151a4619454a360524351503151a454a353a8a31061a85198718387a184a1849143919381a0818031 box17503_11_gram1104_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x6194648060848671619440316480867143514031619454a36052435150316480321051a4608454a360528671435161946480215086715031403151a4619454a360524351503151a454a353a8a31061a85198 box17503_11_gram1104_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x6194648060848671619440316480867143514031619454a36052435150316480321051a4608454a360528671435161946480215086715031403151a4619454a36052 box17503_11_gram1104_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x6194648060848671619440316480867143514031619454a36052435150316480321051a4608454a360528671435161946480 box17503_11_gram1104_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x6194648060848671619440316480867143514031619454a360524351503164803210 box17503_11_gram1104_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x619464806084867161944031648086714351 box17503_11_gram1104_run40_eq (box17503_11_gram1104_run48_eq))))))

private def box17503_11_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1104_run48 0 0 1 10 (165096173082233) false).map Grid.toRows)
private def box17503_11_gram1104_left : Option (Grid 11) := box17503_11_gram1104_leftRows.map Grid.ofRows
private theorem box17503_11_gram1104_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1104_run48 0 0 1 10 (165096173082233) false = box17503_11_gram1104_left := by decide +kernel

private def box17503_11_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1104_run48 0 0 1 10 (165096173082233) true).map Grid.toRows)
private def box17503_11_gram1104_right : Option (Grid 11) := box17503_11_gram1104_rightRows.map Grid.ofRows
private theorem box17503_11_gram1104_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1104_run48 0 0 1 10 (165096173082233) true = box17503_11_gram1104_right := by decide +kernel

private def box17503_11_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1104_left.bind (run row17503Orientation.signs 8 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251a94150312150321061a995a853a86598429691a4619492a354a184919381a251a941503164802150a31095a891a451a4608487a184a154a140a18671a941a031))).map Grid.toRows)
private def box17503_11_gram1105_run0 : Option (Grid 11) := box17503_11_gram1105_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1105_run0_eq : (box17503_11_gram1104_left.bind (run row17503Orientation.signs 8 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251a94150312150321061a995a853a86598429691a4619492a354a184919381a251a941503164802150a31095a891a451a4608487a184a154a140a18671a941a031)) = box17503_11_gram1105_run0 := by decide +kernel

private def box17503_11_gram1105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1105_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251a94150312150321061a995a853a86598429691a4619492a354a184919381a251a941503164802150a31095a891a451a4))).map Grid.toRows)
private def box17503_11_gram1105_run8 : Option (Grid 11) := box17503_11_gram1105_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1105_run8_eq : (box17503_11_gram1105_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251a94150312150321061a995a853a86598429691a4619492a354a184919381a251a941503164802150a31095a891a451a4)) = box17503_11_gram1105_run8 := by decide +kernel

private def box17503_11_gram1105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1105_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251a94150312150321061a995a853a86598429691a4619492a354a184919381a251))).map Grid.toRows)
private def box17503_11_gram1105_run16 : Option (Grid 11) := box17503_11_gram1105_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1105_run16_eq : (box17503_11_gram1105_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251a94150312150321061a995a853a86598429691a4619492a354a184919381a251)) = box17503_11_gram1105_run16 := by decide +kernel

private def box17503_11_gram1105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1105_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251a94150312150321061a995a853a86598))).map Grid.toRows)
private def box17503_11_gram1105_run24 : Option (Grid 11) := box17503_11_gram1105_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1105_run24_eq : (box17503_11_gram1105_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251a94150312150321061a995a853a86598)) = box17503_11_gram1105_run24 := by decide +kernel

private def box17503_11_gram1105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1105_run24.bind (run row17503Orientation.signs 8 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251))).map Grid.toRows)
private def box17503_11_gram1105_run32 : Option (Grid 11) := box17503_11_gram1105_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1105_run32_eq : (box17503_11_gram1105_run24.bind (run row17503Orientation.signs 8 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251)) = box17503_11_gram1105_run32 := by decide +kernel

private def box17503_11_gram1105_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1105_run32.bind (run row17503Orientation.signs 8 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4))).map Grid.toRows)
private def box17503_11_gram1105_run40 : Option (Grid 11) := box17503_11_gram1105_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1105_run40_eq : (box17503_11_gram1105_run32.bind (run row17503Orientation.signs 8 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4)) = box17503_11_gram1105_run40 := by decide +kernel

private def box17503_11_gram1105_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1105_run40.bind (run row17503Orientation.signs 8 0x321032a921a9a28582402130321042968295329592434251))).map Grid.toRows)
private def box17503_11_gram1105_run48 : Option (Grid 11) := box17503_11_gram1105_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1105_run48_eq : (box17503_11_gram1105_run40.bind (run row17503Orientation.signs 8 0x321032a921a9a28582402130321042968295329592434251)) = box17503_11_gram1105_run48 := by decide +kernel

private def box17503_11_gram1105_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1105_run48.bind (run row17503Orientation.signs 4 0x321032a921a9a285))).map Grid.toRows)
private def box17503_11_gram1105_run56 : Option (Grid 11) := box17503_11_gram1105_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1105_run56_eq : (box17503_11_gram1105_run48.bind (run row17503Orientation.signs 4 0x321032a921a9a285)) = box17503_11_gram1105_run56 := by decide +kernel

private theorem box17503_11_gram1105_run : box17503_11_gram1104_left.bind (run row17503Orientation.signs 60 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251a94150312150321061a995a853a86598429691a4619492a354a184919381a251a941503164802150a31095a891a451a4608487a184a154a140a18671a941a031) = box17503_11_gram1105_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251a94150312150321061a995a853a86598429691a4619492a354a184919381a251a941503164802150a31095a891a451a4608487a184a154a140a18671a941a031 box17503_11_gram1105_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251a94150312150321061a995a853a86598429691a4619492a354a184919381a251a941503164802150a31095a891a451a4 box17503_11_gram1105_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251a94150312150321061a995a853a86598429691a4619492a354a184919381a251 box17503_11_gram1105_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251a94150312150321061a995a853a86598 box17503_11_gram1105_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251 box17503_11_gram1105_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4 box17503_11_gram1105_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9a28582402130321042968295329592434251 box17503_11_gram1105_run48_eq (box17503_11_gram1105_run56_eq)))))))

def box17503_11_gram1105 : Tree 11 := .close 60 0x321032a921a9a2858240213032104296829532959243425164802130321086a995a84296329551a4608492436052a6819381438186714251a94150312150321061a995a853a86598429691a4619492a354a184919381a251a941503164802150a31095a891a451a4608487a184a154a140a18671a941a031
private theorem box17503_11_gram1105_checked : box17503_11_gram1105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1104_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1105_run (by decide +kernel)

private def box17503_11_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1104_right.bind (run row17503Orientation.signs 1 0x83a1))).map Grid.toRows)
private def box17503_11_gram1106_run0 : Option (Grid 11) := box17503_11_gram1106_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1106_run0_eq : (box17503_11_gram1104_right.bind (run row17503Orientation.signs 1 0x83a1)) = box17503_11_gram1106_run0 := by decide +kernel

private theorem box17503_11_gram1106_run : box17503_11_gram1104_right.bind (run row17503Orientation.signs 1 0x83a1) = box17503_11_gram1106_run0 :=
  box17503_11_gram1106_run0_eq

def box17503_11_gram1106 : Tree 11 := .close 1 0x83a1
private theorem box17503_11_gram1106_checked : box17503_11_gram1106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1104_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1106_run (by decide +kernel)

def box17503_11_gram1104 : Tree 11 := .split 49 0x6194648060848671619440316480867143514031619454a36052435150316480321051a4608454a360528671435161946480215086715031403151a4619454a360524351503151a454a353a8a31061a85198718387a184a1849143919381a0818031 1 10 (165096173082233) box17503_11_gram1105 box17503_11_gram1106
private theorem box17503_11_gram1104_checked : box17503_11_gram1104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1103_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1104_run box17503_11_gram1104_left_eq box17503_11_gram1104_right_eq box17503_11_gram1105_checked box17503_11_gram1106_checked

private def box17503_11_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1103_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_11_gram1107_run0 : Option (Grid 11) := box17503_11_gram1107_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1107_run0_eq : (box17503_11_gram1103_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_11_gram1107_run0 := by decide +kernel

private theorem box17503_11_gram1107_run : box17503_11_gram1103_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_11_gram1107_run0 :=
  box17503_11_gram1107_run0_eq

def box17503_11_gram1107 : Tree 11 := .close 1 0xa081
private theorem box17503_11_gram1107_checked : box17503_11_gram1107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1103_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1107_run (by decide +kernel)

def box17503_11_gram1103 : Tree 11 := .split 10 0x64a995a8a19891a454a1a941a198519891a491a8 1 8 (171803173508674) box17503_11_gram1104 box17503_11_gram1107
private theorem box17503_11_gram1103_checked : box17503_11_gram1103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1101_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1103_run box17503_11_gram1103_left_eq box17503_11_gram1103_right_eq box17503_11_gram1104_checked box17503_11_gram1107_checked

def box17503_11_gram1101 : Tree 11 := .split 9 0x95a39381a94153a891a4a941a31091a8a081 8 10 (-124518222493662) box17503_11_gram1102 box17503_11_gram1103
theorem box17503_11_gram1101_checked : box17503_11_gram1101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1053_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1101_run box17503_11_gram1101_left_eq box17503_11_gram1101_right_eq box17503_11_gram1102_checked box17503_11_gram1103_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
