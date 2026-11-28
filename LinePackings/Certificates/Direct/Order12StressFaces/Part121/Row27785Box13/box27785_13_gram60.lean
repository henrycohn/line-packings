module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.Bounds

/-! # Gram checks for row 27785 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram52_right.bind (run row27785Orientation.signs 3 0xa28775a4a184))).map Grid.toRows)
private def box27785_13_gram60_run0 : Option (Grid 12) := box27785_13_gram60_run0Rows.map Grid.ofRows
private theorem box27785_13_gram60_run0_eq : (box27785_13_gram52_right.bind (run row27785Orientation.signs 3 0xa28775a4a184)) = box27785_13_gram60_run0 := by decide +kernel

private theorem box27785_13_gram60_run : box27785_13_gram52_right.bind (run row27785Orientation.signs 3 0xa28775a4a184) = box27785_13_gram60_run0 :=
  box27785_13_gram60_run0_eq

private def box27785_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram60_run0 0 0 3 4 (115942314118781) false).map Grid.toRows)
private def box27785_13_gram60_left : Option (Grid 12) := box27785_13_gram60_leftRows.map Grid.ofRows
private theorem box27785_13_gram60_left_eq : splitChild? row27785Orientation.signs box27785_13_gram60_run0 0 0 3 4 (115942314118781) false = box27785_13_gram60_left := by decide +kernel

private def box27785_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram60_run0 0 0 3 4 (115942314118781) true).map Grid.toRows)
private def box27785_13_gram60_right : Option (Grid 12) := box27785_13_gram60_rightRows.map Grid.ofRows
private theorem box27785_13_gram60_right_eq : splitChild? row27785Orientation.signs box27785_13_gram60_run0 0 0 3 4 (115942314118781) true = box27785_13_gram60_right := by decide +kernel

private def box27785_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram60_left.bind (run row27785Orientation.signs 25 0x954164b754a1a3b8b7a8ba84a184a193819398438671ba90b490a9409840b084a084b193b0839143a04390438043a0414031))).map Grid.toRows)
private def box27785_13_gram61_run0 : Option (Grid 12) := box27785_13_gram61_run0Rows.map Grid.ofRows
private theorem box27785_13_gram61_run0_eq : (box27785_13_gram60_left.bind (run row27785Orientation.signs 25 0x954164b754a1a3b8b7a8ba84a184a193819398438671ba90b490a9409840b084a084b193b0839143a04390438043a0414031)) = box27785_13_gram61_run0 := by decide +kernel

private theorem box27785_13_gram61_run : box27785_13_gram60_left.bind (run row27785Orientation.signs 25 0x954164b754a1a3b8b7a8ba84a184a193819398438671ba90b490a9409840b084a084b193b0839143a04390438043a0414031) = box27785_13_gram61_run0 :=
  box27785_13_gram61_run0_eq

private def box27785_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram61_run0 0 0 4 8 (-73518183863606) false).map Grid.toRows)
private def box27785_13_gram61_left : Option (Grid 12) := box27785_13_gram61_leftRows.map Grid.ofRows
private theorem box27785_13_gram61_left_eq : splitChild? row27785Orientation.signs box27785_13_gram61_run0 0 0 4 8 (-73518183863606) false = box27785_13_gram61_left := by decide +kernel

private def box27785_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram61_run0 0 0 4 8 (-73518183863606) true).map Grid.toRows)
private def box27785_13_gram61_right : Option (Grid 12) := box27785_13_gram61_rightRows.map Grid.ofRows
private theorem box27785_13_gram61_right_eq : splitChild? row27785Orientation.signs box27785_13_gram61_run0 0 0 4 8 (-73518183863606) true = box27785_13_gram61_right := by decide +kernel

private def box27785_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram61_left.bind (run row27785Orientation.signs 32 0xb46064b76072763276b132a0b7a863b761a5b084b193a273635232a0b490ba40a6207620b7a852b663b460b4ba84b384b08452a3b273a273b57132a0b490ba4064b7648586b4b384b084b193a27332a0b490762085a9b7a864b7648586b460b485a4ba84b384b08475a354a3a2739541534132a0b490ba407620631085a9b7a8648586b460b485a4ba847384b08495a390a3a273607254a132a0b490ba40a94085a973a471a470a4a784a3847384a184b084a084b083984380436481))).map Grid.toRows)
private def box27785_13_gram62_run0 : Option (Grid 12) := box27785_13_gram62_run0Rows.map Grid.ofRows
private theorem box27785_13_gram62_run0_eq : (box27785_13_gram61_left.bind (run row27785Orientation.signs 32 0xb46064b76072763276b132a0b7a863b761a5b084b193a273635232a0b490ba40a6207620b7a852b663b460b4ba84b384b08452a3b273a273b57132a0b490ba4064b7648586b4b384b084b193a27332a0b490762085a9b7a864b7648586b460b485a4ba84b384b08475a354a3a2739541534132a0b490ba407620631085a9b7a8648586b460b485a4ba847384b08495a390a3a273607254a132a0b490ba40a94085a973a471a470a4a784a3847384a184b084a084b083984380436481)) = box27785_13_gram62_run0 := by decide +kernel

private def box27785_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram62_run0.bind (run row27785Orientation.signs 32 0xb46064b76072763276b132a0b7a863b761a5b084b193a273635232a0b490ba40a6207620b7a852b663b460b4ba84b384b08452a3b273a273b57132a0b490ba4064b7648586b4b384b084b193a27332a0b490762085a9b7a864b7648586b460b485a4ba84b384b08475a354a3a2739541534132a0b490ba4076206310))).map Grid.toRows)
private def box27785_13_gram62_run32 : Option (Grid 12) := box27785_13_gram62_run32Rows.map Grid.ofRows
private theorem box27785_13_gram62_run32_eq : (box27785_13_gram62_run0.bind (run row27785Orientation.signs 32 0xb46064b76072763276b132a0b7a863b761a5b084b193a273635232a0b490ba40a6207620b7a852b663b460b4ba84b384b08452a3b273a273b57132a0b490ba4064b7648586b4b384b084b193a27332a0b490762085a9b7a864b7648586b460b485a4ba84b384b08475a354a3a2739541534132a0b490ba4076206310)) = box27785_13_gram62_run32 := by decide +kernel

private def box27785_13_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram62_run32.bind (run row27785Orientation.signs 30 0xb46064b76072763276b132a0b7a863b761a5b084b193a273635232a0b490ba40a6207620b7a852b663b460b4ba84b384b08452a3b273a273b57132a0))).map Grid.toRows)
private def box27785_13_gram62_run64 : Option (Grid 12) := box27785_13_gram62_run64Rows.map Grid.ofRows
private theorem box27785_13_gram62_run64_eq : (box27785_13_gram62_run32.bind (run row27785Orientation.signs 30 0xb46064b76072763276b132a0b7a863b761a5b084b193a273635232a0b490ba40a6207620b7a852b663b460b4ba84b384b08452a3b273a273b57132a0)) = box27785_13_gram62_run64 := by decide +kernel

private theorem box27785_13_gram62_run : box27785_13_gram61_left.bind (run row27785Orientation.signs 94 0xb46064b76072763276b132a0b7a863b761a5b084b193a273635232a0b490ba40a6207620b7a852b663b460b4ba84b384b08452a3b273a273b57132a0b490ba4064b7648586b4b384b084b193a27332a0b490762085a9b7a864b7648586b460b485a4ba84b384b08475a354a3a2739541534132a0b490ba407620631085a9b7a8648586b460b485a4ba847384b08495a390a3a273607254a132a0b490ba40a94085a973a471a470a4a784a3847384a184b084a084b083984380436481) = box27785_13_gram62_run64 :=
  run_from_eq row27785Orientation.signs 32 62 0xb46064b76072763276b132a0b7a863b761a5b084b193a273635232a0b490ba40a6207620b7a852b663b460b4ba84b384b08452a3b273a273b57132a0b490ba4064b7648586b4b384b084b193a27332a0b490762085a9b7a864b7648586b460b485a4ba84b384b08475a354a3a2739541534132a0b490ba407620631085a9b7a8648586b460b485a4ba847384b08495a390a3a273607254a132a0b490ba40a94085a973a471a470a4a784a3847384a184b084a084b083984380436481 box27785_13_gram62_run0_eq (run_from_eq row27785Orientation.signs 32 30 0xb46064b76072763276b132a0b7a863b761a5b084b193a273635232a0b490ba40a6207620b7a852b663b460b4ba84b384b08452a3b273a273b57132a0b490ba4064b7648586b4b384b084b193a27332a0b490762085a9b7a864b7648586b460b485a4ba84b384b08475a354a3a2739541534132a0b490ba4076206310 box27785_13_gram62_run32_eq (box27785_13_gram62_run64_eq))

def box27785_13_gram62 : Tree 12 := .close 94 0xb46064b76072763276b132a0b7a863b761a5b084b193a273635232a0b490ba40a6207620b7a852b663b460b4ba84b384b08452a3b273a273b57132a0b490ba4064b7648586b4b384b084b193a27332a0b490762085a9b7a864b7648586b460b485a4ba84b384b08475a354a3a2739541534132a0b490ba407620631085a9b7a8648586b460b485a4ba847384b08495a390a3a273607254a132a0b490ba40a94085a973a471a470a4a784a3847384a184b084a084b083984380436481
private theorem box27785_13_gram62_checked : box27785_13_gram62.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram62_run (by decide +kernel)

private def box27785_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram61_right.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a27353a2b5627532b571b271752132a02180b7a852b671a4ba84a3847384a18475a352a3b193a2738043b571b2718271b49021808270327075a9b7a8b398b19884a773a471a470a4ba84a7849784b384a3847384a184b084a084819398438043))).map Grid.toRows)
private def box27785_13_gram63_run0 : Option (Grid 12) := box27785_13_gram63_run0Rows.map Grid.ofRows
private theorem box27785_13_gram63_run0_eq : (box27785_13_gram61_right.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a27353a2b5627532b571b271752132a02180b7a852b671a4ba84a3847384a18475a352a3b193a2738043b571b2718271b49021808270327075a9b7a8b398b19884a773a471a470a4ba84a7849784b384a3847384a184b084a084819398438043)) = box27785_13_gram63_run0 := by decide +kernel

private def box27785_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram63_run0.bind (run row27785Orientation.signs 20 0xb275b26575a352a3a27353a2b5627532b571b271752132a02180b7a852b671a4ba84a3847384a184))).map Grid.toRows)
private def box27785_13_gram63_run32 : Option (Grid 12) := box27785_13_gram63_run32Rows.map Grid.ofRows
private theorem box27785_13_gram63_run32_eq : (box27785_13_gram63_run0.bind (run row27785Orientation.signs 20 0xb275b26575a352a3a27353a2b5627532b571b271752132a02180b7a852b671a4ba84a3847384a184)) = box27785_13_gram63_run32 := by decide +kernel

private theorem box27785_13_gram63_run : box27785_13_gram61_right.bind (run row27785Orientation.signs 52 0xb275b26575a352a3a27353a2b5627532b571b271752132a02180b7a852b671a4ba84a3847384a18475a352a3b193a2738043b571b2718271b49021808270327075a9b7a8b398b19884a773a471a470a4ba84a7849784b384a3847384a184b084a084819398438043) = box27785_13_gram63_run32 :=
  run_from_eq row27785Orientation.signs 32 20 0xb275b26575a352a3a27353a2b5627532b571b271752132a02180b7a852b671a4ba84a3847384a18475a352a3b193a2738043b571b2718271b49021808270327075a9b7a8b398b19884a773a471a470a4ba84a7849784b384a3847384a184b084a084819398438043 box27785_13_gram63_run0_eq (box27785_13_gram63_run32_eq)

def box27785_13_gram63 : Tree 12 := .close 52 0xb275b26575a352a3a27353a2b5627532b571b271752132a02180b7a852b671a4ba84a3847384a18475a352a3b193a2738043b571b2718271b49021808270327075a9b7a8b398b19884a773a471a470a4ba84a7849784b384a3847384a184b084a084819398438043
private theorem box27785_13_gram63_checked : box27785_13_gram63.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box27785_13_gram63_run (by decide +kernel)

def box27785_13_gram61 : Tree 12 := .split 25 0x954164b754a1a3b8b7a8ba84a184a193819398438671ba90b490a9409840b084a084b193b0839143a04390438043a0414031 4 8 (-73518183863606) box27785_13_gram62 box27785_13_gram63
private theorem box27785_13_gram61_checked : box27785_13_gram61.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram60_left = true :=
  Tree.checkToFrom_split_eq box27785_13_gram61_run box27785_13_gram61_left_eq box27785_13_gram61_right_eq box27785_13_gram62_checked box27785_13_gram63_checked

private def box27785_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram60_right.bind (run row27785Orientation.signs 29 0xa3b8b394a27332a0b490a3b8ba84a273b04332a0b490b083a27353419031ba90327070a4b3847384b084a08454a3b0839143a0438043a0414031))).map Grid.toRows)
private def box27785_13_gram64_run0 : Option (Grid 12) := box27785_13_gram64_run0Rows.map Grid.ofRows
private theorem box27785_13_gram64_run0_eq : (box27785_13_gram60_right.bind (run row27785Orientation.signs 29 0xa3b8b394a27332a0b490a3b8ba84a273b04332a0b490b083a27353419031ba90327070a4b3847384b084a08454a3b0839143a0438043a0414031)) = box27785_13_gram64_run0 := by decide +kernel

private theorem box27785_13_gram64_run : box27785_13_gram60_right.bind (run row27785Orientation.signs 29 0xa3b8b394a27332a0b490a3b8ba84a273b04332a0b490b083a27353419031ba90327070a4b3847384b084a08454a3b0839143a0438043a0414031) = box27785_13_gram64_run0 :=
  box27785_13_gram64_run0_eq

private def box27785_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram64_run0 0 0 4 8 (-73518183863606) false).map Grid.toRows)
private def box27785_13_gram64_left : Option (Grid 12) := box27785_13_gram64_leftRows.map Grid.ofRows
private theorem box27785_13_gram64_left_eq : splitChild? row27785Orientation.signs box27785_13_gram64_run0 0 0 4 8 (-73518183863606) false = box27785_13_gram64_left := by decide +kernel

private def box27785_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram64_run0 0 0 4 8 (-73518183863606) true).map Grid.toRows)
private def box27785_13_gram64_right : Option (Grid 12) := box27785_13_gram64_rightRows.map Grid.ofRows
private theorem box27785_13_gram64_right_eq : splitChild? row27785Orientation.signs box27785_13_gram64_run0 0 0 4 8 (-73518183863606) true = box27785_13_gram64_right := by decide +kernel

private def box27785_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram64_left.bind (run row27785Orientation.signs 32 0x52b652a3a273a25353a2b562b57132a0b24073a842b752b6b26552a3b193b273a273a253b043b5627532b57142a032a0b490a3b8b7a873a852b6b265b394ba8452a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a873a852b671a4b394ba8475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a871a4b394ba8475a3b193a193b083a273a04332a0b490a940a3b8ba84a784b3847384a184b084a084a273b043804332a0))).map Grid.toRows)
private def box27785_13_gram65_run0 : Option (Grid 12) := box27785_13_gram65_run0Rows.map Grid.ofRows
private theorem box27785_13_gram65_run0_eq : (box27785_13_gram64_left.bind (run row27785Orientation.signs 32 0x52b652a3a273a25353a2b562b57132a0b24073a842b752b6b26552a3b193b273a273a253b043b5627532b57142a032a0b490a3b8b7a873a852b6b265b394ba8452a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a873a852b671a4b394ba8475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a871a4b394ba8475a3b193a193b083a273a04332a0b490a940a3b8ba84a784b3847384a184b084a084a273b043804332a0)) = box27785_13_gram65_run0 := by decide +kernel

private def box27785_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram65_run0.bind (run row27785Orientation.signs 32 0x52b652a3a273a25353a2b562b57132a0b24073a842b752b6b26552a3b193b273a273a253b043b5627532b57142a032a0b490a3b8b7a873a852b6b265b394ba8452a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a873a852b671a4b394ba8475a352a3b193a193b273a273))).map Grid.toRows)
private def box27785_13_gram65_run32 : Option (Grid 12) := box27785_13_gram65_run32Rows.map Grid.ofRows
private theorem box27785_13_gram65_run32_eq : (box27785_13_gram65_run0.bind (run row27785Orientation.signs 32 0x52b652a3a273a25353a2b562b57132a0b24073a842b752b6b26552a3b193b273a273a253b043b5627532b57142a032a0b490a3b8b7a873a852b6b265b394ba8452a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a873a852b671a4b394ba8475a352a3b193a193b273a273)) = box27785_13_gram65_run32 := by decide +kernel

private def box27785_13_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram65_run32.bind (run row27785Orientation.signs 24 0x52b652a3a273a25353a2b562b57132a0b24073a842b752b6b26552a3b193b273a273a253b043b5627532b57142a032a0))).map Grid.toRows)
private def box27785_13_gram65_run64 : Option (Grid 12) := box27785_13_gram65_run64Rows.map Grid.ofRows
private theorem box27785_13_gram65_run64_eq : (box27785_13_gram65_run32.bind (run row27785Orientation.signs 24 0x52b652a3a273a25353a2b562b57132a0b24073a842b752b6b26552a3b193b273a273a253b043b5627532b57142a032a0)) = box27785_13_gram65_run64 := by decide +kernel

private theorem box27785_13_gram65_run : box27785_13_gram64_left.bind (run row27785Orientation.signs 88 0x52b652a3a273a25353a2b562b57132a0b24073a842b752b6b26552a3b193b273a273a253b043b5627532b57142a032a0b490a3b8b7a873a852b6b265b394ba8452a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a873a852b671a4b394ba8475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a871a4b394ba8475a3b193a193b083a273a04332a0b490a940a3b8ba84a784b3847384a184b084a084a273b043804332a0) = box27785_13_gram65_run64 :=
  run_from_eq row27785Orientation.signs 32 56 0x52b652a3a273a25353a2b562b57132a0b24073a842b752b6b26552a3b193b273a273a253b043b5627532b57142a032a0b490a3b8b7a873a852b6b265b394ba8452a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a873a852b671a4b394ba8475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a871a4b394ba8475a3b193a193b083a273a04332a0b490a940a3b8ba84a784b3847384a184b084a084a273b043804332a0 box27785_13_gram65_run0_eq (run_from_eq row27785Orientation.signs 32 24 0x52b652a3a273a25353a2b562b57132a0b24073a842b752b6b26552a3b193b273a273a253b043b5627532b57142a032a0b490a3b8b7a873a852b6b265b394ba8452a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a873a852b671a4b394ba8475a352a3b193a193b273a273 box27785_13_gram65_run32_eq (box27785_13_gram65_run64_eq))

def box27785_13_gram65 : Tree 12 := .close 88 0x52b652a3a273a25353a2b562b57132a0b24073a842b752b6b26552a3b193b273a273a253b043b5627532b57142a032a0b490a3b8b7a873a852b6b265b394ba8452a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a873a852b671a4b394ba8475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a871a4b394ba8475a3b193a193b083a273a04332a0b490a940a3b8ba84a784b3847384a184b084a084a273b043804332a0
private theorem box27785_13_gram65_checked : box27785_13_gram65.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram65_run (by decide +kernel)

private def box27785_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram64_right.bind (run row27785Orientation.signs 32 0x21b721a5b265a18452a3b193a273814353a2b562b57132a084a752b6b265a784b273a2737532b57132a02130b7a884a752b673a471a4b394ba84a784b384a3847384a18475a352a3b193a193b273a2738143a043b57132a0b490a940b7a884a773a471a4ba84a784b384a3847384a184b08475a3b193a2738143b043a043804332a0a3b884a7ba84a7847384))).map Grid.toRows)
private def box27785_13_gram66_run0 : Option (Grid 12) := box27785_13_gram66_run0Rows.map Grid.ofRows
private theorem box27785_13_gram66_run0_eq : (box27785_13_gram64_right.bind (run row27785Orientation.signs 32 0x21b721a5b265a18452a3b193a273814353a2b562b57132a084a752b6b265a784b273a2737532b57132a02130b7a884a752b673a471a4b394ba84a784b384a3847384a18475a352a3b193a193b273a2738143a043b57132a0b490a940b7a884a773a471a4ba84a784b384a3847384a184b08475a3b193a2738143b043a043804332a0a3b884a7ba84a7847384)) = box27785_13_gram66_run0 := by decide +kernel

private def box27785_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram66_run0.bind (run row27785Orientation.signs 32 0x21b721a5b265a18452a3b193a273814353a2b562b57132a084a752b6b265a784b273a2737532b57132a02130b7a884a752b673a471a4b394ba84a784b384a3847384a18475a352a3b193a193))).map Grid.toRows)
private def box27785_13_gram66_run32 : Option (Grid 12) := box27785_13_gram66_run32Rows.map Grid.ofRows
private theorem box27785_13_gram66_run32_eq : (box27785_13_gram66_run0.bind (run row27785Orientation.signs 32 0x21b721a5b265a18452a3b193a273814353a2b562b57132a084a752b6b265a784b273a2737532b57132a02130b7a884a752b673a471a4b394ba84a784b384a3847384a18475a352a3b193a193)) = box27785_13_gram66_run32 := by decide +kernel

private def box27785_13_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram66_run32.bind (run row27785Orientation.signs 6 0x21b721a5b265a18452a3b193))).map Grid.toRows)
private def box27785_13_gram66_run64 : Option (Grid 12) := box27785_13_gram66_run64Rows.map Grid.ofRows
private theorem box27785_13_gram66_run64_eq : (box27785_13_gram66_run32.bind (run row27785Orientation.signs 6 0x21b721a5b265a18452a3b193)) = box27785_13_gram66_run64 := by decide +kernel

private theorem box27785_13_gram66_run : box27785_13_gram64_right.bind (run row27785Orientation.signs 70 0x21b721a5b265a18452a3b193a273814353a2b562b57132a084a752b6b265a784b273a2737532b57132a02130b7a884a752b673a471a4b394ba84a784b384a3847384a18475a352a3b193a193b273a2738143a043b57132a0b490a940b7a884a773a471a4ba84a784b384a3847384a184b08475a3b193a2738143b043a043804332a0a3b884a7ba84a7847384) = box27785_13_gram66_run64 :=
  run_from_eq row27785Orientation.signs 32 38 0x21b721a5b265a18452a3b193a273814353a2b562b57132a084a752b6b265a784b273a2737532b57132a02130b7a884a752b673a471a4b394ba84a784b384a3847384a18475a352a3b193a193b273a2738143a043b57132a0b490a940b7a884a773a471a4ba84a784b384a3847384a184b08475a3b193a2738143b043a043804332a0a3b884a7ba84a7847384 box27785_13_gram66_run0_eq (run_from_eq row27785Orientation.signs 32 6 0x21b721a5b265a18452a3b193a273814353a2b562b57132a084a752b6b265a784b273a2737532b57132a02130b7a884a752b673a471a4b394ba84a784b384a3847384a18475a352a3b193a193 box27785_13_gram66_run32_eq (box27785_13_gram66_run64_eq))

def box27785_13_gram66 : Tree 12 := .close 70 0x21b721a5b265a18452a3b193a273814353a2b562b57132a084a752b6b265a784b273a2737532b57132a02130b7a884a752b673a471a4b394ba84a784b384a3847384a18475a352a3b193a193b273a2738143a043b57132a0b490a940b7a884a773a471a4ba84a784b384a3847384a184b08475a3b193a2738143b043a043804332a0a3b884a7ba84a7847384
private theorem box27785_13_gram66_checked : box27785_13_gram66.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box27785_13_gram66_run (by decide +kernel)

def box27785_13_gram64 : Tree 12 := .split 29 0xa3b8b394a27332a0b490a3b8ba84a273b04332a0b490b083a27353419031ba90327070a4b3847384b084a08454a3b0839143a0438043a0414031 4 8 (-73518183863606) box27785_13_gram65 box27785_13_gram66
private theorem box27785_13_gram64_checked : box27785_13_gram64.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram60_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram64_run box27785_13_gram64_left_eq box27785_13_gram64_right_eq box27785_13_gram65_checked box27785_13_gram66_checked

def box27785_13_gram60 : Tree 12 := .split 3 0xa28775a4a184 3 4 (115942314118781) box27785_13_gram61 box27785_13_gram64
theorem box27785_13_gram60_checked : box27785_13_gram60.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram60_run box27785_13_gram60_left_eq box27785_13_gram60_right_eq box27785_13_gram61_checked box27785_13_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
