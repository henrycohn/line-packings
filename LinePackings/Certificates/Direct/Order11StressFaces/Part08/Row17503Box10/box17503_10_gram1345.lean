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
private def box17503_10_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1323_right.bind (run row17503Orientation.signs 8 0x503153a85198954393814381a31053a891a451a484a154a1a381a081))).map Grid.toRows)
private def box17503_10_gram1345_run0 : Option (Grid 11) := box17503_10_gram1345_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1345_run0_eq : (box17503_10_gram1323_right.bind (run row17503Orientation.signs 8 0x503153a85198954393814381a31053a891a451a484a154a1a381a081)) = box17503_10_gram1345_run0 := by decide +kernel

private def box17503_10_gram1345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1345_run0.bind (run row17503Orientation.signs 6 0x503153a85198954393814381))).map Grid.toRows)
private def box17503_10_gram1345_run8 : Option (Grid 11) := box17503_10_gram1345_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1345_run8_eq : (box17503_10_gram1345_run0.bind (run row17503Orientation.signs 6 0x503153a85198954393814381)) = box17503_10_gram1345_run8 := by decide +kernel

private theorem box17503_10_gram1345_run : box17503_10_gram1323_right.bind (run row17503Orientation.signs 14 0x503153a85198954393814381a31053a891a451a484a154a1a381a081) = box17503_10_gram1345_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x503153a85198954393814381a31053a891a451a484a154a1a381a081 box17503_10_gram1345_run0_eq (box17503_10_gram1345_run8_eq)

private def box17503_10_gram1345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1345_run8 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1345_left : Option (Grid 11) := box17503_10_gram1345_leftRows.map Grid.ofRows
private theorem box17503_10_gram1345_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1345_run8 0 0 8 10 (-86218335450391) false = box17503_10_gram1345_left := by decide +kernel

private def box17503_10_gram1345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1345_run8 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1345_right : Option (Grid 11) := box17503_10_gram1345_rightRows.map Grid.ofRows
private theorem box17503_10_gram1345_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1345_run8 0 0 8 10 (-86218335450391) true = box17503_10_gram1345_right := by decide +kernel

private def box17503_10_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1345_left.bind (run row17503Orientation.signs 8 0x107661946094409370636092607261529052605292a1a2717261645163514351a25140316521502121306120321032a882a58295605254a192a14351a2512130321032a865985198829592856194a25190315031215064a995a893a853a85198a941a31091a850a886a787a1a081))).map Grid.toRows)
private def box17503_10_gram1346_run0 : Option (Grid 11) := box17503_10_gram1346_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1346_run0_eq : (box17503_10_gram1345_left.bind (run row17503Orientation.signs 8 0x107661946094409370636092607261529052605292a1a2717261645163514351a25140316521502121306120321032a882a58295605254a192a14351a2512130321032a865985198829592856194a25190315031215064a995a893a853a85198a941a31091a850a886a787a1a081)) = box17503_10_gram1346_run0 := by decide +kernel

private def box17503_10_gram1346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1346_run0.bind (run row17503Orientation.signs 8 0x107661946094409370636092607261529052605292a1a2717261645163514351a25140316521502121306120321032a882a58295605254a192a14351a2512130321032a865985198829592856194a25190315031215064a995a893a853a8))).map Grid.toRows)
private def box17503_10_gram1346_run8 : Option (Grid 11) := box17503_10_gram1346_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1346_run8_eq : (box17503_10_gram1346_run0.bind (run row17503Orientation.signs 8 0x107661946094409370636092607261529052605292a1a2717261645163514351a25140316521502121306120321032a882a58295605254a192a14351a2512130321032a865985198829592856194a25190315031215064a995a893a853a8)) = box17503_10_gram1346_run8 := by decide +kernel

private def box17503_10_gram1346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1346_run8.bind (run row17503Orientation.signs 8 0x107661946094409370636092607261529052605292a1a2717261645163514351a25140316521502121306120321032a882a58295605254a192a14351a2512130321032a865985198829592856194))).map Grid.toRows)
private def box17503_10_gram1346_run16 : Option (Grid 11) := box17503_10_gram1346_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1346_run16_eq : (box17503_10_gram1346_run8.bind (run row17503Orientation.signs 8 0x107661946094409370636092607261529052605292a1a2717261645163514351a25140316521502121306120321032a882a58295605254a192a14351a2512130321032a865985198829592856194)) = box17503_10_gram1346_run16 := by decide +kernel

private def box17503_10_gram1346_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1346_run16.bind (run row17503Orientation.signs 8 0x107661946094409370636092607261529052605292a1a2717261645163514351a25140316521502121306120321032a882a58295605254a192a14351a251))).map Grid.toRows)
private def box17503_10_gram1346_run24 : Option (Grid 11) := box17503_10_gram1346_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1346_run24_eq : (box17503_10_gram1346_run16.bind (run row17503Orientation.signs 8 0x107661946094409370636092607261529052605292a1a2717261645163514351a25140316521502121306120321032a882a58295605254a192a14351a251)) = box17503_10_gram1346_run24 := by decide +kernel

private def box17503_10_gram1346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1346_run24.bind (run row17503Orientation.signs 8 0x107661946094409370636092607261529052605292a1a2717261645163514351a251403165215021213061203210))).map Grid.toRows)
private def box17503_10_gram1346_run32 : Option (Grid 11) := box17503_10_gram1346_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1346_run32_eq : (box17503_10_gram1346_run24.bind (run row17503Orientation.signs 8 0x107661946094409370636092607261529052605292a1a2717261645163514351a251403165215021213061203210)) = box17503_10_gram1346_run32 := by decide +kernel

private def box17503_10_gram1346_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1346_run32.bind (run row17503Orientation.signs 8 0x107661946094409370636092607261529052605292a1a271726164516351))).map Grid.toRows)
private def box17503_10_gram1346_run40 : Option (Grid 11) := box17503_10_gram1346_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1346_run40_eq : (box17503_10_gram1346_run32.bind (run row17503Orientation.signs 8 0x107661946094409370636092607261529052605292a1a271726164516351)) = box17503_10_gram1346_run40 := by decide +kernel

private def box17503_10_gram1346_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1346_run40.bind (run row17503Orientation.signs 7 0x1076619460944093706360926072))).map Grid.toRows)
private def box17503_10_gram1346_run48 : Option (Grid 11) := box17503_10_gram1346_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1346_run48_eq : (box17503_10_gram1346_run40.bind (run row17503Orientation.signs 7 0x1076619460944093706360926072)) = box17503_10_gram1346_run48 := by decide +kernel

private theorem box17503_10_gram1346_run : box17503_10_gram1345_left.bind (run row17503Orientation.signs 55 0x107661946094409370636092607261529052605292a1a2717261645163514351a25140316521502121306120321032a882a58295605254a192a14351a2512130321032a865985198829592856194a25190315031215064a995a893a853a85198a941a31091a850a886a787a1a081) = box17503_10_gram1346_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x107661946094409370636092607261529052605292a1a2717261645163514351a25140316521502121306120321032a882a58295605254a192a14351a2512130321032a865985198829592856194a25190315031215064a995a893a853a85198a941a31091a850a886a787a1a081 box17503_10_gram1346_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x107661946094409370636092607261529052605292a1a2717261645163514351a25140316521502121306120321032a882a58295605254a192a14351a2512130321032a865985198829592856194a25190315031215064a995a893a853a8 box17503_10_gram1346_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x107661946094409370636092607261529052605292a1a2717261645163514351a25140316521502121306120321032a882a58295605254a192a14351a2512130321032a865985198829592856194 box17503_10_gram1346_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x107661946094409370636092607261529052605292a1a2717261645163514351a25140316521502121306120321032a882a58295605254a192a14351a251 box17503_10_gram1346_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x107661946094409370636092607261529052605292a1a2717261645163514351a251403165215021213061203210 box17503_10_gram1346_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x107661946094409370636092607261529052605292a1a271726164516351 box17503_10_gram1346_run40_eq (box17503_10_gram1346_run48_eq))))))

def box17503_10_gram1346 : Tree 11 := .close 55 0x107661946094409370636092607261529052605292a1a2717261645163514351a25140316521502121306120321032a882a58295605254a192a14351a2512130321032a865985198829592856194a25190315031215064a995a893a853a85198a941a31091a850a886a787a1a081
private theorem box17503_10_gram1346_checked : box17503_10_gram1346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1345_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1346_run (by decide +kernel)

private def box17503_10_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1345_right.bind (run row17503Orientation.signs 4 0x95a8a941903191a8))).map Grid.toRows)
private def box17503_10_gram1347_run0 : Option (Grid 11) := box17503_10_gram1347_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1347_run0_eq : (box17503_10_gram1345_right.bind (run row17503Orientation.signs 4 0x95a8a941903191a8)) = box17503_10_gram1347_run0 := by decide +kernel

private theorem box17503_10_gram1347_run : box17503_10_gram1345_right.bind (run row17503Orientation.signs 4 0x95a8a941903191a8) = box17503_10_gram1347_run0 :=
  box17503_10_gram1347_run0_eq

private def box17503_10_gram1347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1347_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1347_left : Option (Grid 11) := box17503_10_gram1347_leftRows.map Grid.ofRows
private theorem box17503_10_gram1347_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1347_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1347_left := by decide +kernel

private def box17503_10_gram1347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1347_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1347_right : Option (Grid 11) := box17503_10_gram1347_rightRows.map Grid.ofRows
private theorem box17503_10_gram1347_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1347_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1347_right := by decide +kernel

private def box17503_10_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1347_left.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a285829592a1a251215051a850a8a0818031))).map Grid.toRows)
private def box17503_10_gram1348_run0 : Option (Grid 11) := box17503_10_gram1348_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1348_run0_eq : (box17503_10_gram1347_left.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a285829592a1a251215051a850a8a0818031)) = box17503_10_gram1348_run0 := by decide +kernel

private def box17503_10_gram1348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1348_run0.bind (run row17503Orientation.signs 6 0x829592a1a285829592a1a285))).map Grid.toRows)
private def box17503_10_gram1348_run8 : Option (Grid 11) := box17503_10_gram1348_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1348_run8_eq : (box17503_10_gram1348_run0.bind (run row17503Orientation.signs 6 0x829592a1a285829592a1a285)) = box17503_10_gram1348_run8 := by decide +kernel

private theorem box17503_10_gram1348_run : box17503_10_gram1347_left.bind (run row17503Orientation.signs 14 0x829592a1a285829592a1a285829592a1a251215051a850a8a0818031) = box17503_10_gram1348_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x829592a1a285829592a1a285829592a1a251215051a850a8a0818031 box17503_10_gram1348_run0_eq (box17503_10_gram1348_run8_eq)

private def box17503_10_gram1348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1348_run8 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram1348_left : Option (Grid 11) := box17503_10_gram1348_leftRows.map Grid.ofRows
private theorem box17503_10_gram1348_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1348_run8 0 0 1 10 (142582292553344) false = box17503_10_gram1348_left := by decide +kernel

private def box17503_10_gram1348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1348_run8 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram1348_right : Option (Grid 11) := box17503_10_gram1348_rightRows.map Grid.ofRows
private theorem box17503_10_gram1348_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1348_run8 0 0 1 10 (142582292553344) true = box17503_10_gram1348_right := by decide +kernel

private def box17503_10_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1348_left.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a8659882a58295a28592a1a2512130321032a882a58295a285619492a1a251215064a995a851a850a88295a285718387a192a1a381a251a941a031))).map Grid.toRows)
private def box17503_10_gram1349_run0 : Option (Grid 11) := box17503_10_gram1349_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1349_run0_eq : (box17503_10_gram1348_left.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a8659882a58295a28592a1a2512130321032a882a58295a285619492a1a251215064a995a851a850a88295a285718387a192a1a381a251a941a031)) = box17503_10_gram1349_run0 := by decide +kernel

private def box17503_10_gram1349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1349_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a8659882a58295a28592a1a2512130321032a882a58295a285619492a1a251215064a995a851a850a88295))).map Grid.toRows)
private def box17503_10_gram1349_run8 : Option (Grid 11) := box17503_10_gram1349_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1349_run8_eq : (box17503_10_gram1349_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a8659882a58295a28592a1a2512130321032a882a58295a285619492a1a251215064a995a851a850a88295)) = box17503_10_gram1349_run8 := by decide +kernel

private def box17503_10_gram1349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1349_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a8659882a58295a28592a1a2512130321032a882a58295a2856194))).map Grid.toRows)
private def box17503_10_gram1349_run16 : Option (Grid 11) := box17503_10_gram1349_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1349_run16_eq : (box17503_10_gram1349_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a8659882a58295a28592a1a2512130321032a882a58295a2856194)) = box17503_10_gram1349_run16 := by decide +kernel

private def box17503_10_gram1349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1349_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a8659882a58295a28592a1))).map Grid.toRows)
private def box17503_10_gram1349_run24 : Option (Grid 11) := box17503_10_gram1349_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1349_run24_eq : (box17503_10_gram1349_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a8659882a58295a28592a1)) = box17503_10_gram1349_run24 := by decide +kernel

private def box17503_10_gram1349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1349_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a2515021))).map Grid.toRows)
private def box17503_10_gram1349_run32 : Option (Grid 11) := box17503_10_gram1349_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1349_run32_eq : (box17503_10_gram1349_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a2515021)) = box17503_10_gram1349_run32 := by decide +kernel

private def box17503_10_gram1349_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1349_run32.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120))).map Grid.toRows)
private def box17503_10_gram1349_run40 : Option (Grid 11) := box17503_10_gram1349_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1349_run40_eq : (box17503_10_gram1349_run32.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120)) = box17503_10_gram1349_run40 := by decide +kernel

private theorem box17503_10_gram1349_run : box17503_10_gram1348_left.bind (run row17503Orientation.signs 48 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a8659882a58295a28592a1a2512130321032a882a58295a285619492a1a251215064a995a851a850a88295a285718387a192a1a381a251a941a031) = box17503_10_gram1349_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a8659882a58295a28592a1a2512130321032a882a58295a285619492a1a251215064a995a851a850a88295a285718387a192a1a381a251a941a031 box17503_10_gram1349_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a8659882a58295a28592a1a2512130321032a882a58295a285619492a1a251215064a995a851a850a88295 box17503_10_gram1349_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a8659882a58295a28592a1a2512130321032a882a58295a2856194 box17503_10_gram1349_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a8659882a58295a28592a1 box17503_10_gram1349_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a2515021 box17503_10_gram1349_run32_eq (box17503_10_gram1349_run40_eq)))))

def box17503_10_gram1349 : Tree 11 := .close 48 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a8659882a58295a28592a1a2512130321032a882a58295a285619492a1a251215064a995a851a850a88295a285718387a192a1a381a251a941a031
private theorem box17503_10_gram1349_checked : box17503_10_gram1349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1348_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1349_run (by decide +kernel)

private def box17503_10_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1348_right.bind (run row17503Orientation.signs 8 0x321032a993a8217661946152a25172512130321064a932a8659882a5829575a192a1a251a941215095a891a851a850a891a451a4718387a1a381a081a941a031))).map Grid.toRows)
private def box17503_10_gram1350_run0 : Option (Grid 11) := box17503_10_gram1350_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1350_run0_eq : (box17503_10_gram1348_right.bind (run row17503Orientation.signs 8 0x321032a993a8217661946152a25172512130321064a932a8659882a5829575a192a1a251a941215095a891a851a850a891a451a4718387a1a381a081a941a031)) = box17503_10_gram1350_run0 := by decide +kernel

private def box17503_10_gram1350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1350_run0.bind (run row17503Orientation.signs 8 0x321032a993a8217661946152a25172512130321064a932a8659882a5829575a192a1a251a941215095a891a851a850a8))).map Grid.toRows)
private def box17503_10_gram1350_run8 : Option (Grid 11) := box17503_10_gram1350_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1350_run8_eq : (box17503_10_gram1350_run0.bind (run row17503Orientation.signs 8 0x321032a993a8217661946152a25172512130321064a932a8659882a5829575a192a1a251a941215095a891a851a850a8)) = box17503_10_gram1350_run8 := by decide +kernel

private def box17503_10_gram1350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1350_run8.bind (run row17503Orientation.signs 8 0x321032a993a8217661946152a25172512130321064a932a8659882a5829575a1))).map Grid.toRows)
private def box17503_10_gram1350_run16 : Option (Grid 11) := box17503_10_gram1350_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1350_run16_eq : (box17503_10_gram1350_run8.bind (run row17503Orientation.signs 8 0x321032a993a8217661946152a25172512130321064a932a8659882a5829575a1)) = box17503_10_gram1350_run16 := by decide +kernel

private def box17503_10_gram1350_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1350_run16.bind (run row17503Orientation.signs 8 0x321032a993a8217661946152a2517251))).map Grid.toRows)
private def box17503_10_gram1350_run24 : Option (Grid 11) := box17503_10_gram1350_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1350_run24_eq : (box17503_10_gram1350_run16.bind (run row17503Orientation.signs 8 0x321032a993a8217661946152a2517251)) = box17503_10_gram1350_run24 := by decide +kernel

private theorem box17503_10_gram1350_run : box17503_10_gram1348_right.bind (run row17503Orientation.signs 32 0x321032a993a8217661946152a25172512130321064a932a8659882a5829575a192a1a251a941215095a891a851a850a891a451a4718387a1a381a081a941a031) = box17503_10_gram1350_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321032a993a8217661946152a25172512130321064a932a8659882a5829575a192a1a251a941215095a891a851a850a891a451a4718387a1a381a081a941a031 box17503_10_gram1350_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a993a8217661946152a25172512130321064a932a8659882a5829575a192a1a251a941215095a891a851a850a8 box17503_10_gram1350_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a993a8217661946152a25172512130321064a932a8659882a5829575a1 box17503_10_gram1350_run16_eq (box17503_10_gram1350_run24_eq)))

def box17503_10_gram1350 : Tree 11 := .close 32 0x321032a993a8217661946152a25172512130321064a932a8659882a5829575a192a1a251a941215095a891a851a850a891a451a4718387a1a381a081a941a031
private theorem box17503_10_gram1350_checked : box17503_10_gram1350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1348_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1350_run (by decide +kernel)

def box17503_10_gram1348 : Tree 11 := .split 14 0x829592a1a285829592a1a285829592a1a251215051a850a8a0818031 1 10 (142582292553344) box17503_10_gram1349 box17503_10_gram1350
private theorem box17503_10_gram1348_checked : box17503_10_gram1348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1347_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1348_run box17503_10_gram1348_left_eq box17503_10_gram1348_right_eq box17503_10_gram1349_checked box17503_10_gram1350_checked

private def box17503_10_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1347_right.bind (run row17503Orientation.signs 8 0x321021943254429392a14351a2514251213032104296329592a354a19381a251a9412150a21064a995a853a891a851a850a8a943a38193814381a08184318031))).map Grid.toRows)
private def box17503_10_gram1351_run0 : Option (Grid 11) := box17503_10_gram1351_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1351_run0_eq : (box17503_10_gram1347_right.bind (run row17503Orientation.signs 8 0x321021943254429392a14351a2514251213032104296329592a354a19381a251a9412150a21064a995a853a891a851a850a8a943a38193814381a08184318031)) = box17503_10_gram1351_run0 := by decide +kernel

private def box17503_10_gram1351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1351_run0.bind (run row17503Orientation.signs 8 0x321021943254429392a14351a2514251213032104296329592a354a19381a251a9412150a21064a995a853a891a851a8))).map Grid.toRows)
private def box17503_10_gram1351_run8 : Option (Grid 11) := box17503_10_gram1351_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1351_run8_eq : (box17503_10_gram1351_run0.bind (run row17503Orientation.signs 8 0x321021943254429392a14351a2514251213032104296329592a354a19381a251a9412150a21064a995a853a891a851a8)) = box17503_10_gram1351_run8 := by decide +kernel

private def box17503_10_gram1351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1351_run8.bind (run row17503Orientation.signs 8 0x321021943254429392a14351a2514251213032104296329592a354a19381a251))).map Grid.toRows)
private def box17503_10_gram1351_run16 : Option (Grid 11) := box17503_10_gram1351_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1351_run16_eq : (box17503_10_gram1351_run8.bind (run row17503Orientation.signs 8 0x321021943254429392a14351a2514251213032104296329592a354a19381a251)) = box17503_10_gram1351_run16 := by decide +kernel

private def box17503_10_gram1351_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1351_run16.bind (run row17503Orientation.signs 8 0x321021943254429392a14351a2514251))).map Grid.toRows)
private def box17503_10_gram1351_run24 : Option (Grid 11) := box17503_10_gram1351_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1351_run24_eq : (box17503_10_gram1351_run16.bind (run row17503Orientation.signs 8 0x321021943254429392a14351a2514251)) = box17503_10_gram1351_run24 := by decide +kernel

private theorem box17503_10_gram1351_run : box17503_10_gram1347_right.bind (run row17503Orientation.signs 32 0x321021943254429392a14351a2514251213032104296329592a354a19381a251a9412150a21064a995a853a891a851a850a8a943a38193814381a08184318031) = box17503_10_gram1351_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321021943254429392a14351a2514251213032104296329592a354a19381a251a9412150a21064a995a853a891a851a850a8a943a38193814381a08184318031 box17503_10_gram1351_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321021943254429392a14351a2514251213032104296329592a354a19381a251a9412150a21064a995a853a891a851a8 box17503_10_gram1351_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321021943254429392a14351a2514251213032104296329592a354a19381a251 box17503_10_gram1351_run16_eq (box17503_10_gram1351_run24_eq)))

def box17503_10_gram1351 : Tree 11 := .close 32 0x321021943254429392a14351a2514251213032104296329592a354a19381a251a9412150a21064a995a853a891a851a850a8a943a38193814381a08184318031
private theorem box17503_10_gram1351_checked : box17503_10_gram1351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1347_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1351_run (by decide +kernel)

def box17503_10_gram1347 : Tree 11 := .split 4 0x95a8a941903191a8 1 8 (186794272551659) box17503_10_gram1348 box17503_10_gram1351
private theorem box17503_10_gram1347_checked : box17503_10_gram1347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1345_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1347_run box17503_10_gram1347_left_eq box17503_10_gram1347_right_eq box17503_10_gram1348_checked box17503_10_gram1351_checked

def box17503_10_gram1345 : Tree 11 := .split 14 0x503153a85198954393814381a31053a891a451a484a154a1a381a081 8 10 (-86218335450391) box17503_10_gram1346 box17503_10_gram1347
theorem box17503_10_gram1345_checked : box17503_10_gram1345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1323_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1345_run box17503_10_gram1345_left_eq box17503_10_gram1345_right_eq box17503_10_gram1346_checked box17503_10_gram1347_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
